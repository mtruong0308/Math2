---
title: "Permissible spaces and open questions for quantum computing"
subtitle: "Krein spaces, lattice realisations of signature mod 8, and what remains open"
date: "17 December 2026"
---

# Scope

This note collects what the project has established about **which spaces model quantum
computation** and about the **questions that remain open**. It draws on three accepted
sources: the Krein-space quantum-computation paper (`results/tex/krein-qc.tex`,
`results/krein-qc.pdf`), the connections section of `results/tex/reality.tex`
(§11, `results/reality-quantum-connections.md`), and the Open Problem 7 synthesis
(`results/reality-open-problem-7-synthesis.md`, §§1–27).

# 1. Bottom line

1. **Permissible spaces.** Ordinary quantum computation lives in a positive-definite
   Hilbert space. The indefinite alternative is a **Krein space** $V=\mathbb C^N$ with a
   Hermitian involution $\eta$ (at least one positive and one negative eigenvalue),
   $\eta$-unitary gates $U^*\eta U=\eta$, and measurements
   $\sum_a M_a^*\eta M_a=\eta$ with signed weights
   $w_a(\psi)=\langle M_a\psi|M_a\psi\rangle_\eta\in\mathbb R$ summing to
   $\langle\psi|\psi\rangle_\eta=1$.
2. **The class of languages is robust:** with the weak sector reading,
   $$\mathrm{KreinBQP}=\mathrm{PostBQP}=\mathrm{PP},$$
   proved independently in both directions several times over. The indefinite metric
   adds no computational power to the class.
3. **The definitions are not robust.** A *strongly* graded Krein machine (every branch,
   including discarded ones, lies in a positive-definite sector preserved by the
   gates) is an ordinary quantum computer. The strong and weak readings agree at
   post-selection bound $2^{-\mathrm{poly}}$ and provably differ at $1/\mathrm{poly}$
   (a controlled boost amplifies the post-selection weight by $c_k^2\ge9^k/4$ while
   leaving the conditional answer unchanged).
4. **The indefinite metric is not inert and cannot be gauged away.** Negative weights
   are forced ($\sum_a w_a=\langle\psi|\psi\rangle_\eta$, Prop. `prop:forced`), the boost
   $B=\frac14\bigl(\begin{smallmatrix}5&3\\3&5\end{smallmatrix}\bigr)$ is not similar to a
   unitary (eigenvalues $2,\frac12$), and the signed-weight $1$-norm of $B^m$ grows like
   $4^m$ though the post-selected sampling cost stays bounded ($\kappa<2$).
5. **Signatures of realisations.** Every finite metric group $(A,q)$ is the discriminant
   form $(L^*/L,q_L)$ of an even lattice $L$, positive definite if desired, and every such
   lattice satisfies
   $$\sigma(L)=t_+-t_-\equiv c(A,q)\pmod 8,\qquad
     t_++t_-\ge s_{\min}(A,q),$$
   with $s_{\min}(A,q)$ and the boundary bit deciding the exact minimal rank and signature
   spectrum. $c(A,q)\in\mathbb Z/8$ is the only signature-like invariant (Gauss-sum phase);
   it has no integer lift, is non-injective, and obeys a parity law.
6. **Stable functoriality.** After localising at $E_8$, a canonical monoidal functor
   $F:\mathbf{Met}\to\mathbf{Herm}_{\mathbb C}[E_8^{-1}]$ exists with
   $\operatorname{sig}(F(A,q))=c(A,q)\in\mathbb Z/8$; integer signature representatives are
   a non-canonical $E_8$-torsor choice. Condensation is exactly passing to an even
   overlattice and preserves $\sigma$ exactly.
7. **Open questions** are listed in §4: they are of two kinds — complexity-theoretic
   (post-selection bounds, $\mathrm{PP}^{\mathrm{PP}}$, $C_=P$ vs $\mathrm{PP}$, gate encodings, admissibility
   tests) and mathematical (splitting of the Aut-lift, exact counts, definite genus
   classifications, 2-primary criteria, non-pointed and categorical questions).

# 2. Permissible spaces for quantum computation

## 2.1 Hilbert spaces: ordinary quantum computation

A gate is unitary, a measurement is a POVM $\sum_a M_a^*M_a=\mathbb 1$, weights
$w_a=\|M_a\psi\|^2\ge0$ sum to $1$. With post-selection (post-selected quantum
polynomial time) the accepted language class is $\mathrm{PostBQP}=\mathrm{PP}$
(Aaronson; [Aaronson]). Ordinary quantum computation is the $q=0$ case of the Krein
framework below.

## 2.2 Krein spaces: definitions

**Definition (Krein space).** $V=\mathbb C^N$ with a Hermitian involution $\eta$
($\eta^*=\eta$, $\eta^2=\mathbb 1$) having at least one positive and one negative
eigenvalue. Write $(u,v)_\eta=u^*\eta v$, $P_\pm=\frac12(\mathbb 1\pm\eta)$,
$V=V_+\oplus V_-$. A state has $\|\psi\|_\eta^2=+1$; a gate is $\eta$-unitary
($U^*\eta U=\eta$), lying in the non-compact group $U(p,q)$; a measurement is a family
$(M_a)$ with $\sum_a M_a^*\eta M_a=\eta$, and the weight of outcome $a$ is
$w_a(\psi)=\psi^*M_a^*\eta M_a\psi\in\mathbb R$.

Three elementary facts govern the model:

- **Real weights:** $M^*\eta M$ is Hermitian for any $M$, so $w_a\in\mathbb R$; negative
  weights and weights exceeding $1$ occur.
- **Sum rule:** $\sum_a w_a(\psi)=\langle\psi|\psi\rangle_\eta=1$ on a state; on a vector
  of $\eta$-norm $-1$ some weight is negative. No measurement family has all
  $M_a^*\eta M_a\succeq0$ unless $\eta\succeq0$.
- **Dilation:** every such measurement dilates to a projective one with a
  positive-definite environment (finite-dimensional Witt extension,
  Lemma `lem:witt`).

The definition used in `krein-qc.tex` (Definition `def:class`) carries six clauses; the
six defects $(D1)$–$(D6)$ of the naive formulation and their repairs are collected in
Remark `rem:defects`. They concern uniformity, exact arithmetic encoding, the quantifier
in "accepted only when its probability is at least inverse polynomial", the ratio versus
linear threshold when $W_{\mathrm{post}}<0$, the sector condition, and heredity of the
measurement axiom under composition.

## 2.3 Sector conditions: strong versus weak

A Krein machine needs a **sector condition**. Two readings:

- **Strong reading:** every branch — including branches a post-selection discards —
  lies in a positive-definite sector of a graded decomposition preserved by every gate
  and measurement operator. Then the machine never leaves $V_{s_0}$; every weight is an
  ordinary Born probability and the machine is an ordinary post-selected quantum
  computer (Proposition `prop:strong`). The indefinite metric is inert.
- **Weak reading:** only the surviving branches need lie in positive sectors. This is
  the full class.

**Theorem (boost).** With $B=\frac13\bigl(\begin{smallmatrix}5&4\\4&5\end{smallmatrix}\bigr)$
($\eta$-unitary for $\eta=\operatorname{diag}(1,-1)$, eigenvalues $3$ and $\frac13$), a
circuit with post-selection probability $p\ge2^{-q(n)}$ and conditional acceptance
$\alpha$, tensored with one Krein mode and subjected to $k=\lceil(q+2)/3\rceil$
controlled boosts, has $W_{\mathrm{post}}\ge c_k^2p\ge1$ with $\alpha$ unchanged
($c_k=\frac12(3^k+3^{-k})$). Hence:

- weak reading: $\mathrm{KBQP}^{\mathrm{weak}}_{1/p}=\mathrm{PP}$ unconditionally;
- strong reading: $\mathrm{KBQP}^{\mathrm{strong}}_{1/p}=\mathrm{PP}$ if and only if every
  language in $\mathrm{PP}$ has post-selected ordinary circuits with post-selection probability
  at least $1/\mathrm{poly}$ (open).

The sector convention therefore decides whether the equality is unconditional or
conditional at inverse-polynomial post-selection bound; at $2^{-\mathrm{poly}}$ the two
readings coincide.

## 2.4 Permissible signatures for a finite metric group

A finite metric group $(A,q)$ (a non-degenerate quadratic form on a finite abelian
group) is realised by an even lattice $L$ with $A_L\cong(A,q)$, $q_L(x)=x^2/2\bmod1$.
Every finite metric group has such a realisation, positive definite if desired (Wall,
Nikulin, Zhu). The real/complex space $V(L)=L\otimes_{\mathbb Z}\mathbb C$ with
$h(x,y)=B_{\mathbb C}(x,\bar y)$ is a Hermitian/Krein space whose signature is the
signature of $L$. Its permissibility is governed by:

- **Milgram's congruence.** For every even lattice $L$ with discriminant form $(A,q)$,
  $$\sigma(L)=t_+-t_-\equiv c(A,q)\pmod 8,$$
  where $\tau(q)=|A|^{-1/2}\sum_{x\in A}e^{2\pi i q(x)}=\zeta_8^{c(A,q)}$. Equivalently
  $[\,\mathrm{Cl}_{p,q}\,]=p-q\pmod8$ in $\mathrm{BW}(\mathbb R)\cong\mathbb Z/8$.
- **Existence and minimal rank $s_{\min}$** (Nikulin's criterion; §13.1). With
  $\ell_p$ the length of the $p$-primary part, $L(A)=\max_p\ell_p(A_p)$,
  $$r_0(A)=\min\{r\ge L(A): r\equiv c(A,q)\pmod 8\},$$
  one has $s_{\min}(A,q)\in\{r_0,\ r_0+8\}$; more precisely
  $$s_{\min}=r_0 \quad\text{unless}\quad r_0=L(A)\ \text{and}\ \varepsilon^+_{L}(A)=0,$$
  in which case $s_{\min}=r_0+8$. Here $\varepsilon^+_L(A)\in\{0,1\}$ is the Nikulin
  boundary bit: the conjunction of the determinant conditions at the primes with
  $\ell_p(A_p)=L(A)$ (for $p=2$: no $C_1$ block and $|A_{2'}|\equiv\pm U_2(A)\pmod8$).
  Block values: $s_{\min}(C_r(1))=1$, $s_{\min}(C_r(7))=7$, $s_{\min}(C_r(3))=3$ ($r$
  even) or $7$ ($r$ odd), $s_{\min}(C_r(5))=5$ ($r$ even) or $9$ ($r$ odd $r\ge3$),
  $s_{\min}(E_r)=8$, $s_{\min}(F_r)=4$ or $8$, etc.
- **Signature spectrum (indefinite).** For every prime, let $\ell_p(A_p)$ be the length.
  Signatures $(t_+,t_-)$ with $t_++t_- > \ell(A)$ and
  $t_+-t_-\equiv c\pmod8$ are all realised; none with rank $<\ell(A)$; at rank
  $=\ell(A)$ realisation is governed by the boundary bit with sign $(-1)^{t_-}$.
  The gap $g(A)=s_{\min}(A)-s_{\mathrm{indef}}(A)\in\{-2,0,2,4,6\}$ takes all five
  values (over the 523 classes: $-2{:}144$, $0{:}59$, $2{:}79$, $4{:}105$, $6{:}136$).
- **Parity law.** $c(A,q)\equiv\operatorname{rank}_2(A)\pmod 2$ (number of cyclic
  summands of the 2-primary part). Hence no $\mathbb C[A]$-model of dimension $|A|$
  exists, and definite lattices with $A_L=\Delta_3^1$ have odd rank $\equiv1\pmod8$,
  with $\Delta_3^2$ odd rank $\equiv7\pmod8$.
- **No additive integer lift (O1).** There is no additive $s\equiv c\pmod8$ valued in
  $\mathbb Z$: $x=(\mathbb Z/3,x^2/3)$ and $y=(\mathbb Z/3,2x^2/3)$ satisfy
  $x\oplus x\cong y\oplus y$ with $c(x)=2\ne6=c(y)$. Block re-decompositions shift
  integer signatures by $8$ (an $E_8$ summand).
- **Anti-isometries force balance.** An anti-isometry $\sigma$ of $(A,q)$ satisfies
  $c(A,-q)=-c(A,q)$, so existence forces $2c=0$; and a Hermitian anti-isometry forces
  $p=q$. If $c=4$, every realising lattice has $\sigma(L)\equiv4\pmod8$, hence no
  anti-isometry of $V(L)$; if $c=0$, an anti-isometry lifts in the stable range
  $2p>\ell(A)+2$. Minimal $c=4$ examples: $F_1=D_4$ on $(\mathbb Z/2)^2$ and
  $(\mathbb Z_3^2,(x^2+y^2)/3)$.
- **Non-injectivity.** $c$ does not classify $(A,q)$ nor its Witt class: the order-12
  form $(\mathbb Z_2^2\times\mathbb Z_3,(1/4,1/4,2/3))$ has $\tau=1$, $c=0$, yet its
  Witt class has order $4$ (positive definite realisation $A_1^2\oplus E_6$, rank 8); all
  metabolic forms also lie in $\ker c$.
- **Stable functor.** Localising Hermitian spaces at $E_8,E_8(-1)$ (so signatures lie
  in $\mathbb Z/8$) yields a monoidal functor
  $F:\mathbf{Met}\to\mathbf{Herm}_{\mathbb C}[E_8^{-1}]$ with
  $\operatorname{sig}(F(A,q))=c(A,q)\in\mathbb Z/8$ and
  $F(A,-q)=\overline{F(A,q)}$, compatible with condensation. Wall (1972) makes the
  stable lattice class canonical; a chosen integer signature representative is a
  non-canonical torsor choice shifting by multiples of $8$.
- **Condensation = even overlattice.** For isotropic $K\le A=\operatorname{disc}(L)$,
  $M=\pi^{-1}(K)\subset L^*$ is even with $\sigma(M)=\sigma(L)$ exactly,
  $\operatorname{disc}(M)\cong K^\perp/K$; unnormalised Gauss sums satisfy
  $G(q_L)=[M:L]G(q_M)$, so the normalised phase $c$ is unchanged.

## 2.5 What is not permissible (failed shortcuts)

- **The metric cannot be gauged away.** $B=\frac14\bigl(\begin{smallmatrix}5&3\\3&5\end{smallmatrix}\bigr)$
  is $\eta$-unitary for $\eta=\operatorname{diag}(1,-1)$ but has eigenvalues $2$ and
  $\frac12$; there are no invertible $S$ and unitary $V$ with $SBS^{-1}=V$, and no
  positive-definite $W$ with $B^*WB=W$. So there is no isometric embedding of a Krein
  machine into an ordinary Hilbert-space machine; the upper bound must be proved at the
  level of amplitudes (GapP normal form).
- **Negative weights cannot be legislated away**, and the naive sign-times-probability
  sampler is not free: for $B^m$, the signed weights have $1$-norm
  $\frac12(4^m+4^{-m})$, but the cost of the sampling route is governed by the
  *conditional* negativity $\kappa=\frac1{W_{\mathrm{post}}}\sum_{a\in\mathrm{Acc}}|w_a|$,
  which stays $<2$ for the boosted machine ($36$ samples to relative accuracy $1/6$,
  uniformly in $m$). The exponential falls on discarded branches and on the per-gate
  sampler, not on a lower bound for classical algorithms.
- **Equality acceptance.** Replacing the threshold by an equality gives exactly
  $C_=P\subseteq\mathrm{PP}$, strictly weaker iff $\mathrm{PP}\subsetneq C_=P$ (open).

# 3. Summary of the accepted findings

## 3.1 Krein-space quantum computation (`krein-qc.tex`)

- $\mathrm{KBQP}=\mathrm{PostBQP}=\mathrm{PP}$, with three independent proofs of the lower bound
  (one unused Krein mode; even-parity encoding) and two of the upper bound (GapP normal
  form; direct post-selected circuits).
- The six-clause definition and the defect ledger $(D1)$–$(D6)$; the sum rule
  (negative weights forced); the dilation/Witt extension lemma.
- Sector dichotomy: strong reading = ordinary circuits (metric inert); weak reading =
  full class; boost amplification $c_k^2\ge9^k/4$; Corollary `cor:strongpoly` reduces
  the strong $1/\mathrm{poly}$ question to ordinary post-selected circuits.
- Grading: redundant for languages, essential for machines. Proposition `prop:badmachine`
  gives a machine whose correct grading is available in constant time but which no
  grading can make admissible (weights $25/9$ and $-16/9$).
- Composition and oracle properties; Theorem `thm:nosimilar` (metric cannot be gauged
  away); Theorem `thm:onenorm` (signed-weight $1$-norm $\sim4^m$); the conditional
  negativity bound.
- Equality acceptance rule $\to C_=P$.
- Machine-checked core: `results/lean/krein_qc_core.lean` (344 lines, no `sorry`, axioms
  `[propext, Classical.choice, Quot.sound]`) checks the finite algebra: $\eta$-form
  identities, sum rule, sign split, dimension-2 and dimension-4 boosts, non-similarity
  of the boost to a unitary. The counting and circuit constructions are not formalised.

## 3.2 Lattice realisations and signature mod 8 (synthesis §§1–27)

- Positive answers: every finite metric group is a discriminant form; Milgram gives
  $\sigma\equiv c\pmod8$; the stable functor $F$ exists after localising at $E_8$;
  condensation preserves signature; the block table and 114 explicit even Gram
  matrices; the $s_{\min}$ formula and boundary bit; the carry cocycle
  $d(A,B)=(s_{\min}(A\oplus B)-s_{\min}(A)-s_{\min}(B))/8\in\{-2,-1,0\}$ with
  $[d]=-c^*[\varepsilon]$ of order $8$ and non-coboundary by O1; the defect
  $\tau=(s_{\min}-\hat c(c))/8$ with a closed formula
  $\lfloor(\ell-\hat c(c))/8\rfloor+1-\mathbf 1_{\ell\equiv c}\varepsilon^+_\ell$ and
  census counts ($\tau=0{:}412$, $1{:}111$ of 523 classes; order 256: 281 classes,
  178/103; extended orders 36–486: 990 classes, 963/322).
- Obstructions: O1 (no integer signature lift), O2 (anti-isometry dichotomy:
  $c=4$ blocks, $c=0$ lifts in stable range), parity law, non-injectivity (order-12
  example), block re-decompositions shifting signature by $8$.
- Q2 (Kawauchi–Kojima graded realisation): the sequence $\sigma_k$ extends canonically as
  phases of higher Gauss sums $\tau_{2^k}$; quotient forms on $A/A[2^k]$; natural graded
  families compatible with condensation are obstructed; distinguishes the order-12 class.
- Q3 (2-adic Hermitian/Brown lift): answered negatively for all three readings; exact
  image described for the trace and even readings.
- Q4: $s_{\min}$ and carry results above; $\tau$ is a local/genus invariant and not
  determined by order, group type, $c$, $\ell$ or Witt class; unbounded
  ($C_1(1)^{\oplus n}$ gives $\lfloor(n-1)/8\rfloor$).
- Q5: anti-isometry extension criterion for non-degenerate $B\le A$: extends iff
  $B^\perp$ is real (independent of the anti-isometry); minimal failure order $128$;
  Lagrangian obstruction order $16$; Witt cancellation fails for 2-primary groups.
- Q1 (Aut-lift splitting): indefinite lattices split in all tested forms (stable range,
  Kneser–GHS); the only known surjective non-split family is $L_p=U\oplus\langle16p\rangle$,
  $p\equiv5\pmod8$ ($Q_p\cong V_4$, critical rank $3=\ell+2$); for $Q=C_2$ no
  surjective non-split example is known. Definite classifications: $A_1^2{}^+$ ranks 2,
  10 (1 and 2 classes) and $A_1^2{}^-$ ranks 6, 14 (1 and 4 classes), all split;
  $A_1^2{}^+$ rank 18, $A_1^2{}^-$ rank 22 (in progress, swarms running); $\Delta_3^1$/
  $\Delta_3^2$ definite ranks 7, 9, 15 (1, 2, and 9 classes; rank 15 has exactly one
  non-surjective class $R=D_8\oplus A_1\oplus D_6$); rank-17 determinant 32 gives 8
  full-root classes (3 non-surjective); rank-17 determinant $\le128$ gives 14 full-root
  $\Delta_3^1$ classes (3 non-surjective); non-surjective primitive families in every
  rank $15+8j$ ($D_{8+8j}\oplus A_1\oplus D_6$ and variants) and $17+8j$
  ($D_{10+8j}\oplus A_1\oplus D_6$, $E_7\oplus A_1^2\oplus D_{8+8j}$,
  $E_7\oplus D_m\oplus D_n$), plus $E_8$-propagation; the corrected order-4 search
  (65 rank-17 E8-free ADE root systems with $\det\le800$ and an order-4 element in
  $\mathrm{Out}(R)$) finds no surjective non-split full-root class.

# 4. Open questions

## 4.1 Quantum-computing and complexity questions (`krein-qc.tex` §open)

1. **Post-selection at inverse polynomial.** Does every language in $\mathrm{PP}$ have
   post-selected ordinary circuits with post-selection probability at least
   $1/\mathrm{poly}$? Equivalently (Corollary `cor:strongpoly`), is
   $\mathrm{KBQP}^{\mathrm{strong}}_{1/p}=\mathrm{PP}$? Aaronson's construction gives
   $2^{-O(n^3)}$; the weak reading is settled unconditionally.
2. **Adaptive oracle calls.** Is $\mathrm{PP}^{\mathrm{PP}}=\mathrm{PP}$? By Toda this would put $\mathrm{PH}$
   inside $\mathrm{PP}$.
3. **Equality versus threshold.** Is $\mathrm{PP}\subsetneq C_=P$? The equality acceptance rule
   decides exactly $C_=P\subseteq\mathrm{PP}$; the natural route from $\mathrm{PP}$ to $C_=P$ fails
   inside the $\mathrm{GapP}$ arithmetic (the product $\prod_{i=1}^N(f(x)+i)$ leaves the
   $2^{\mathrm{poly}}$ range).
4. **Gate encodings without a fixed algebraic number field.** The counting argument
   needs the entries in one number field of bounded degree; transcendental entries are
   not covered.
5. **Characterising admissible machines.** Is there a polynomial-time checkable
   characterisation of the machines all of whose branch vectors lie in
   positive-definite sectors? Proposition `prop:badmachine` shows no condition on the
   measurement operators alone can do it.

## 4.2 Realisation and signature questions (synthesis §§4, 13–27)

6. **Integer signature and functorial choice.** No additive integer lift
   $s\equiv c\pmod8$ exists (O1); a canonical functor exists only after localising at
   $E_8$; choosing an integer signature representative is a non-canonical $E_8$-torsor
   choice. Is there a natural (non-stable) Hermitian/Krein lattice construction whose
   signature mod $8$ is $c(A,q)$ and which respects anti-isometries and condensation?
7. **Carry class and defect.** The carry $[d]=-c^*[\varepsilon]$ has order $8$ and is
   non-coboundary; how does the Aut-lift obstruction (Q1) relate to $[d]$ and $\tau$?
   No identification is proved.
8. **Q1 general splitting criterion.** Beyond the Kneser–GHS range the perfect-kernel
   structure $P=N\cap SO\cap\ker\operatorname{sn}_{\mathbb R}=O'(L)$ does not apply;
   a general criterion for non-cyclic $Q$ (non-abelian $H^2$) is open.
9. **Surjective non-split for $Q=C_2$.** Known only for $Q=V_4$ ($U\oplus\langle16p\rangle$,
   $p\equiv5\pmod8$). For $Q=C_2$ no example is known; searches in ranks 15, 17, 23, 25
   and determinants $\le800$ found none, but there is no general obstruction theorem.
10. **Exact section counts for infinite groups.** The exact numbers of $O(L)$-conjugacy
    classes of sections for $L_3\oplus U$ ($\ge10$), $L_5\oplus U$ ($\ge3$),
    $A_2^2\oplus U$ ($\ge29$) and their $E_8$/$U^k$ stabilisations remain open
    (repeated swarms exhausted); $H^1(Q,N)$ is finite by Jordan–Zassenhaus.
11. **Definite genera beyond current classifications.** $A_1^2{}^+$ rank 18 and
    $A_1^2{}^-$ rank 22 (masses $692319119/15105094674429247488000$ and
    $50904295073459007001/1507367607750643465322496000000$), rank 23 $\Delta_3^2$
    (mass $90400907392342867835907019/57279969094524451682254848000$), ranks 17/23/25
    beyond bounded determinant searches, and the full rank-17/23 genera remain open
    (three swarms running at the time of writing).
12. **Rank-23 classification and the pattern.** Does every allowed definite rank
    $\ge15$ (resp. $\ge17$) contain non-surjective classes, and are all non-surjective
    classes of the trivial-stabilizer or trivial-action type? No surjective non-split
    class has been observed for $\Delta_3^1,\Delta_3^2$.

## 4.3 Categorical and 2-primary questions (`reality.tex` §open)

13. **Self-contained twist-spectrum criterion.** The implication (T)$\Rightarrow$(R) is
    quoted from Geiko–Moore; proved for odd order, arithmetic for 2-primary; a
    self-contained all-orders proof is not given.
14. **Anti-involutions for 2-groups.** The square-order condition is necessary but not
    sufficient; the exact 2-primary criterion beyond the torsor equation
    $\alpha(g)zg=1$ is open (two real classes without involutions at order 64).
15. **Higher 2-primary orders.** Classifications complete to order 256; order 512 and
    beyond open.
16. **Non-pointed criteria, twisted doubles, gapped boundaries.** Categorical criteria
    for $\mathbb Z_2^T$ structures on general UMTCs, twisted doubles beyond untwisted
    $D(G)$, and anti-involution-stable Lagrangians ($p\equiv3\pmod4$ and 2-primary).
17. **Bridge questions from `reality.tex` §11:** non-pointed anomaly as a natural
    signature (weighted $d_a^2$ or centre-based); the 2-primary anti-involution
    criterion and its complexity (in NP; only a Grover analogy); centre factor-swap
    signature $(M(M+1)/2,M(M-1)/2)$ — does it detect chirality, multiplicities or
    Frobenius–Schur indicators beyond $M$?; QSVD Schmidt spectra of braid-generated
    states (no theorem links a Schmidt-spectral property to reality/chirality).
18. **Q2 completeness.** Whether the sequence $(\sigma_k)$ (phases of $\tau_{2^k}$)
    distinguishes all finite metric groups, or realises every admissible sequence, is a
    conjecture.

# 5. Sources

- `results/tex/krein-qc.tex` / `results/krein-qc.pdf` — Krein spaces and quantum
  computation: the class is PostBQP, and where indefiniteness costs something.
- `results/tex/reality.tex` / `results/reality.pdf` — Reality and enantiomorphy of
  modular tensor categories (open problems §open, connections §11).
- `results/reality-quantum-connections.md` — connections between Krein dilation,
  QSVD/QSVT and `reality.tex`.
- `results/reality-open-problem-7-synthesis.md` / `results/reality-open-problem-7-synthesis.pdf`
  — Open Problem 7 synthesis §§1–27 (lattice realisation of $c(A,q)$, signature mod 8,
  Aut-lift splitting, definitive classifications and families).
- `results/lean/krein_qc_core.lean` — machine-checked finite core of `krein-qc.tex`.
