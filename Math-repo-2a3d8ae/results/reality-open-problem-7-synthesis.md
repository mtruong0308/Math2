---
header-includes:
  - \usepackage{tikz}
  - \usetikzlibrary{positioning,arrows.meta,decorations.pathreplacing,calc}
---

# Open Problem 7: signature mod 8 and lattice realisation of $c(A,q)$ — synthesis of swarm `smxplacod`

**Repository state (2026-12-16 04:24 UTC).** HEAD `772511a` on `main`; working tree clean
except four pre-existing untracked artifacts (`.skill/`, `results/figs/twisted-ladders.pdf`,
`results/twisted-open-cover-note.md`, `results/twisted-open-six-commits.zip`). The swarm was
read-only; no tracked file was modified and no edit to `reality.tex` was made.

**Swarm.** `smxplacod`, 6 members, model `deepseek/deepseek-v4.1-flash`, max reasoning,
120 steps/member, 360 min; closed 2026-12-16 05:26 UTC. Accepted by the judge: **4** — m2
(literature/prior art), m3 (Clifford/Brauer–Wall), m4 (computations/block tables), m6
(critical synthesis). Directions m1 and m5 produced no accepted report; nothing in this note
depends on them. Reports: `.ultramath/smxplacod/{m2,m3,m4,m6}/report.md`.

## 1. The question

> **Open Problem 7** (`results/tex/reality.tex`, §12 item 7, ll. 1769–1773). *Is there a
> natural Hermitian/Krein lattice construction whose signature modulo $8$ is the Gauss-sum
> phase $c(A,q)$ of \eqref{eq:gausssum} and which respects anti-isometries and condensation?
> Only the external Milgram/Kawauchi–Kojima statement is known, and it is non-injective.*

A finite metric group $(A,q)$ has $A$ finite abelian and $q:A\to\mathbb Q/\mathbb Z$
quadratic with non-degenerate polar form $b(x,y)=q(x+y)-q(x)-q(y)$; its Gauss sum is
$$\tau(q)=\frac{1}{\sqrt{|A|}}\sum_{a\in A}e^{2\pi i q(a)}=e^{2\pi i c(A,q)/8},\qquad c(A,q)\in\mathbb Z/8 .$$
$c$ is a homomorphism on the Witt group $W_{\mathrm{pt}}$ under $\oplus$:
$c(A\oplus B)=c(A)+c(B)$, $c(A,-q)=-c(A,q)$, $c(\text{metabolic})=0$. $W_{\mathrm{pt}}$ has
exponent $8$; $W_{\mathrm{pt}}(2)\cong\mathbb Z/8\oplus\mathbb Z/2$,
$W_{\mathrm{pt}}(p)\cong\mathbb Z/4$ ($p\equiv3\bmod4$) and $(\mathbb Z/2)^2$ ($p\equiv1\bmod4$).
On a non-degenerate complex Hermitian space an anti-isometry $J$ with $h(Jx,Jy)=-h(x,y)$
exists iff the signature is $0$ ($p=q$; `reality.tex` ll. 1544–1546). In particular a
complex Hermitian/Krein signature is an **integer** ($W(\mathrm{Herm}_{\mathbb C})\cong\mathbb Z$),
while $W_{\mathrm{pt}}$ is torsion of exponent $8$: there is no nonzero homomorphism
$W_{\mathrm{pt}}\to\mathbb Z$.

## 2. Bottom line

1. **Positive, modulo 8.** Every finite metric group is the discriminant form
   $(A,q)=(L^*/L,q_L)$ of an even lattice $L$, positive definite if desired (Wall 1963,
   Nikulin 1980, Zhu 2024), and Milgram's formula gives
   $\tau(q_L)=e^{2\pi i\sigma(L)/8}$, i.e. $\sigma(L)\equiv c(A,q)\pmod 8$ (Theorem C1).
   After stabilising by even unimodular lattices ($E_8$), the lattice class $[L]$ is
   canonical (Wall 1972) and there is a monoidal functor
   $F:\mathbf{Met}\to\mathbf{Herm}_{\mathbb C}[E_8^{-1}]$ with $\operatorname{sig}=c\in\mathbb Z/8$
   (Theorem C2). Equivalently (m3) the canonical target is the **Brauer–Wall class**
   $[\mathrm{Cl}(V(A,q))]\in \mathrm{BW}(\mathbb R)\cong\mathbb Z/8$ of a graded real
   Clifford algebra with its graded Hermitian/Krein spinor module.
2. **Condensation is strictly compatible at lattice level.** For isotropic $K\le A=\operatorname{disc}(L)$,
   $M=\pi^{-1}(K)\subset L^*$ is an even overlattice with $M\otimes\mathbb R=L\otimes\mathbb R$,
   $\sigma(M)=\sigma(L)$ exactly, and $\operatorname{disc}(M)\cong K^\perp/K$ (Theorem C3).
3. **Every strict integer-signature reading is obstructed.**
   - no additive integer lift $s\equiv c\pmod8$: $x=(\mathbb Z/3,x^2/3)$, $y=(\mathbb Z/3,2x^2/3)$
     satisfy $x\oplus x\cong y\oplus y$ with $c(x)=2\ne6=c(y)$ (Theorem O1);
   - no strict anti-isometry functor: an anti-isometry forces signature $0$, but real classes
     with $c=4$ exist, e.g. $F_1=D_4$ on $(\mathbb Z/2)^2$ and $(\mathbb Z_3^2,(x^2+y^2)/3)$
     (Theorem O2, Proposition A);
   - parity: $c(A,q)\equiv\operatorname{rank}_2(A)\pmod2$ forbids any $\mathbb C[A]$-model of
     dimension $|A|$; block re-decompositions shift integer signatures by $8$ (an $E_8$
     summand), so only the class in $\mathbb Z/8$ is intrinsic.
4. **Non-injectivity is intrinsic.** The order-12 class
   $(\mathbb Z_2^2\times\mathbb Z_3,(1/4,1/4,2/3))$ has $\tau=1$, $c=0$, yet Witt class of
   order $4$ (Proposition N); its positive definite realisation is $A_1^2\oplus E_6$ of
   rank $8$. So $c$ kills a non-metabolic class, and no $\mathbb Z/8$-valued signature can be
   injective ($|W_{\mathrm{pt}}|>8$).
5. **Open.** The genuinely open content is a **canonical/coherent functorial realisation**:
   an $\operatorname{Aut}(A,q)$-equivariant section (obstruction in a non-abelian
   $H^2(\operatorname{Aut}(A,q),O_\#(L))$), the full Kawauchi–Kojima graded realisation, a
   $2$-adic Hermitian/Brown lift, the $s_{\min}$ carry cocycle, and an anti-isometry lifting
   criterion (§4). The literature search (m2) found no Hermitian/Krein analogue producing
   $c(A,q)$; explicit block Gram matrices are prior art (Zhu 2024, arXiv:2110.06783).

## 3. Proved statements (accepted reports)

### 3.1 Block values and explicit block lattices

With the Wall–Durfee blocks $C_r(t)=(\mathbb Z/2^r,\,t x^2/2^{r+1})$, $t$ odd,
$E_r=((\mathbb Z/2^r)^2,xy/2^r)$, $F_r=((\mathbb Z/2^r)^2,(x^2+xy+y^2)/2^r)$ and odd blocks
$O(p,k,u)=(\mathbb Z/p^k,u x^2/p^k)$ (`reality.tex` Prop. `prop:blockcrit`, ll. 725–781):
$$c(C_r(t))\equiv t+4r\varepsilon(t),\quad c(E_r)=0,\quad c(F_r)\equiv4r,\quad
c(O(p,k,u))=\begin{cases}0,&k\ \text{even},\\ 2\,(u/p),&p\equiv3\ (4),\ k\ \text{odd},\\ 0\ \text{or}\ 4,&p\equiv1\ (4),\ k\ \text{odd},\end{cases}$$
$\pmod 8$, with $(-1)^{\varepsilon(t)}=(2/t)$. (All values rechecked by exact Gauss sums.)

- **m4** (`block_table.md`): 114 explicit even Gram matrices — 72 $U$ (all 36 pairs $(p,k)$
  with $p^k\le125$), 30 $C$ ($r\le8$), 6 $E$, 6 $F$ ($r\le6$); each verified exactly to have
  discriminant form equal to the block and signature congruent to $c$ mod 8 (and equal to
  the minimal representative of $c$). Reproduced by `block_table.py` (all assertions pass).
- **ADE realisations** (m6 §1.3): $A_1\leftrightarrow C_1(1)$ ($c=1$),
  $A_2\leftrightarrow O(3,1,1)$ ($2$), $A_3\leftrightarrow C_2(3)$ ($3$),
  $D_4\leftrightarrow F_1$ ($4$), $D_5\leftrightarrow C_2(5)$ ($5$),
  $E_6\leftrightarrow O(3,1,2)$ ($6$), $E_7\leftrightarrow C_1(3)$ ($7$), $E_8$ ($0$);
  $\langle 2^r\rangle$ gives $C_r(1)$; $\begin{pmatrix}0&2^r\\2^r&0\end{pmatrix}$ gives $E_r$.
- **m3** assigns every block a definite real quadratic space $V_{\text{block}}$ of minimal
  rank (0–4) with signature $s_{\text{block}}\equiv c\pmod8$; direct sum over any block
  decomposition gives a real quadratic space $V(A,q)$ (a Hermitian/Krein space after
  complexification) with $s(A,q)\equiv c(A,q)\pmod8$ and
  $[\mathrm{Cl}(V(A,q))]=c(A,q)\in\mathrm{BW}(\mathbb R)\cong\mathbb Z/8$.

### 3.2 Theorem C1 (Milgram–Nikulin–Wall–Zhu)

Every finite metric group $(A,q)$ is $\operatorname{disc}(L)$ of an even integral lattice
$L$ (positive definite if desired), and for every such $L$
$\sigma(L):=p_L-q_L\equiv c(A,q)\pmod8$. The Hermitian space
$V(L)=L\otimes_{\mathbb Z}\mathbb C$ with $h(x,y)=B_{\mathbb C}(x,\bar y)$ has signature
$(p_L,q_L)$. (Milgram 1974; Wall 1963, 1972; Nikulin 1980 Thm 1.10.1; Zhu 2024
arXiv:2110.06783 Thms 4.2, 4.5, 4.7, 5.6–5.10.)

### 3.3 Theorem C2 (stable functor) and Wall 1972

Localising complex Hermitian/Krein spaces at $E_8,E_8(-1)$ (and hyperbolic planes), so that
signatures lie in $\mathbb Z/8$, there is a monoidal functor
$F:\mathbf{Met}\to\mathbf{Herm}_{\mathbb C}[E_8^{-1}]$ with
$\operatorname{sig}(F(A,q))=c(A,q)\in\mathbb Z/8$, $F(A,-q)=\overline{F(A,q)}$, compatible
with condensation. Wall (1972, Theorem 2 and Corollaries 1–2) makes the stable lattice class
$[L(A,q)]$ modulo even unimodular summands canonical; choosing an integer signature
representative is a non-canonical $E_8$-torsor choice (signatures shift by multiples of 8).

### 3.4 Theorem C3 (condensation = even overlattice)

For even $L$ with discriminant form $(A,q)$ and isotropic $K\le A$, with
$\pi:L^*\to A=L^*/L$, the lattice $M=\pi^{-1}(K)\subset L^*$ is even integral,
$L\subset M\subset L^*$ is a full overlattice of index $|K|$,
$\operatorname{disc}(M)\cong K^\perp/K$, $M\otimes\mathbb R=L\otimes\mathbb R$ and
$\sigma(M)=\sigma(L)$ exactly. Conversely every even full overlattice $L\subset M\subset L^*$
corresponds to an isotropic subgroup $K=M/L\le A$. Unnormalised Gauss sums satisfy
$G(q_L)=[M:L]\,G(q_M)$ (Nikulin Prop. 1.4.1), so normalised $\tau$ and $c$ are unchanged.
The strict-functor caveat: if the lattice is forgotten and one demands a functor to
Hermitian spaces with $F(0)=0$ and $F(Q)\cong F(A)$ for every condensation, every metabolic
form must have signature $0$, which contradicts positive definite rank-8 realisations of
metabolic forms (e.g. $(\mathbb Z_9,x^2/9)$, $(\mathbb Z_{25},a^2/25)$); localisation at
$E_8$ is again necessary.

### 3.5 Obstructions

- **O1 (no additive integer signature lift).** $x=(\mathbb Z/3,x^2/3)$, $y=(\mathbb Z/3,2x^2/3)$,
  $M=\begin{pmatrix}1&1\\1&-1\end{pmatrix}$ with $M^{\mathsf T}M=2I\pmod3$ gives
  $x\oplus x\cong y\oplus y$, while $c(x)=2$, $c(y)=6$. An additive $s\equiv c\pmod8$
  would give $2s(x)=2s(y)$ but $s(x)-s(y)\equiv4\pmod8$. Lattice form: $A_2\oplus A_2$
  (rank 4) and $E_6\oplus E_6$ (rank 12) have isometric discriminant forms.
  (Also provable by metabolism/condensation: strict condensation + $F(0)=0$ forces
  $\sigma\circ F$ to factor through $W_{\mathrm{pt}}\to\mathbb Z$, hence $0$.)
- **O2 / Proposition A (anti-isometry lifting dichotomy).** If $(A,q)$ is real with $c=0$,
  then for all large $p$ there is an even lattice of signature $(p,p)$ realising $(A,q)$,
  it is isometric to its negative, and in the stable range $2p>\ell(A)+2$ an anti-isometry
  $J$ lifts to an anti-isometry of $L$ and $V(L)$ (Nikulin uniqueness/surjectivity). If
  $c=4$, every realising even lattice has $\sigma\equiv4\pmod8$, so $\sigma\ne0$,
  $L\not\cong-L$, and $V(L)$ admits no anti-isometry. If $c\notin\{0,4\}$, anti-isometries
  cannot exist since $c=c(A,-q)=-c(A,q)$ forces $2c=0$. Minimal examples with $c=4$:
  $F_1=D_4$ on $(\mathbb Z/2)^2$ ($q=-q$, $\sigma=\mathrm{id}$ is an anti-involution) and
  $(\mathbb Z_3^2,(x^2+y^2)/3)$ (anti-isometry orders $\{4,8\}$); also
  $(\mathbb Z/2)^4,\sum x_i^2/4$ with anti-involution $I+\mathbf 1\mathbf 1^{\mathsf T}$.
- **Parity law.** $c(A,q)\equiv\operatorname{rank}_2(A)\pmod2$ (the number of cyclic
  summands of the 2-primary part); any Hermitian form on $\mathbb C[A]$ has signature
  $\equiv|A|\pmod2$, so no $\mathbb C[A]$-model works uniformly (e.g. $|\mathbb Z_2|=2$ even
  with $c=1$; $|\mathbb Z_3|=3$ odd with $c=2$).
- **Block re-decompositions shift the integer signature by 8** (m3, verified by exhaustive
  automorphism search): $C_1(3)\oplus C_2(5)\cong C_1(1)\oplus C_2(3)$ (signatures $-4$ vs
  $4$, $c=4$); $F_1\oplus F_1\cong E_1\oplus E_1$ ($8$ vs $0$, $c=0$);
  $O(3,1,1)^2\cong O(3,1,2)^2$ ($4$ vs $-4$, $c=4$ — via $M^{\mathsf T}M=2I=-I\pmod3$).
- **Torsion/Bockstein.** $\operatorname{Hom}(W_{\mathrm{pt}},\mathbb Z)=0$; the exact
  sequence $0\to\mathbb Z\xrightarrow{\times8}\mathbb Z\to\mathbb Z/8\to0$ shows the class
  $c\in\operatorname{Hom}(W_{\mathrm{pt}},\mathbb Z/8)$ has nonzero Bockstein in
  $\operatorname{Ext}^1(W_{\mathrm{pt}},\mathbb Z)$, i.e. no integer signature lift.

### 3.6 Non-injectivity and the order-12 example (Proposition N)

$A=\mathbb Z_2^2\times\mathbb Z_3$, $q=(x^2+y^2)/4+2z^2/3$: $\tau=1$, $c=0$, but its Witt
class has order $4$ (as $C_1(1)\oplus C_1(1)\oplus O(3,1,2)$, with $c(C_1(1))=1$,
$c(O(3,1,2))=-2$). Its positive definite realisation is $A_1\oplus A_1\oplus E_6$, rank $8$.
The kernel of $c$ contains all metabolic forms and this non-metabolic class, so $c$ detects
neither the Witt class nor reality/anti-involution existence (e.g. $(\mathbb Z_9,x^2/9)$ is
metabolic and chiral with $c=0$; the order-64/256 anti-involution creation/loss examples all
have $c=0$).

### 3.7 Brauer–Wall / Clifford formulation (m3)

$\mathrm{BW}(\mathbb R)\cong\mathbb Z/8$, $[\mathrm{Cl}_{p,q}]=p-q\pmod8$, and the map
$\mathrm{GW}(\mathbb R)\to\mathrm{BW}(\mathbb R)$ is reduction of signature mod $8$ (kernel
$8\mathbb Z=E_8$). Blocks are assigned definite spaces of rank $\le4$; the graded tensor
product of their Clifford algebras has class $c(A,q)$. The irreducible graded module
$S(A,q)=\bigotimes S_{c(\text{block})}$ is a graded Hermitian/Krein spinor module of class
$c(A,q)$. $\Theta:W_{\mathrm{pt}}\to\mathrm{BW}(\mathbb R)\cong\mathbb Z/8$,
$[(A,q)]\mapsto[\mathrm{Cl}(V(A,q))]$, is the unique homomorphism agreeing with the
Gauss-sum phase on blocks and is surjective; it factors through $W_{\mathrm{pt}}/\ker c$ and
is necessarily non-injective. Anti-isometry $c(A,-q)=-c(A,q)$ is exact in $\mathbb Z/8$;
integer signatures $s(A,-q)$ and $-s(A,q)$ may differ by $8$. Condensation preserves the
Brauer–Wall class (Gauss-sum factorization $\sum_A=\sum_{K^\perp}=|K|\sum_Q$).

### 3.8 Computations (m4, exact arithmetic in $\mathbb Q(\zeta_N)$)

- Census reproducing `reality.tex`: $|A|\le32$: 260 classes, 40 real, 64 real Gauss sum,
  14 anti-involutions (c-distribution $0{:}37,1{:}37,2{:}33,3{:}28,4{:}27,5{:}28,6{:}33,7{:}37$);
  order 64: 99/17/29/15; 81: 14/4/14/2; 128: 150/14/34/0; 256: 281/37/79/30; 49, 121, 125 also.
- **New at order 256**: of the 37 real classes, **30 admit an anti-involution and 7 do not**
  (breakdown: $\mathbb Z_2^8$ 4/4; $\mathbb Z_4^2\times\mathbb Z_2^4$ 10/10;
  $\mathbb Z_4^4$ 6/6; $\mathbb Z_8^2\times\mathbb Z_2^2$ 8/11;
  $\mathbb Z_8\times\mathbb Z_4^2\times\mathbb Z_2$ 0/2; $\mathbb Z_{16}^2$ 2/4); all
  17/14/37 real classes at orders 64/128/256 have explicit anti-isometries. This fills the
  count that `reality.tex` ll. 941–942 leaves undetermined.
- Block-multiset census: 4987 multisets of total exponent $\le9$, 861 twist-real, 0
  mismatches with criterion \eqref{eq:blockcrit} (cyclic-only at exponent 10: 2328/308, as
  reported by m4); value distributions separate all classes at orders 8, 16, 64, 128, 256.
- Condensation: 5416 subgroups of all 260 classes $\le32$, 561 isotropic, 0 mismatches;
  anti-isometry sign $c(-q)=-c(q)$ for all 260; examples $(\mathbb Z_{25},a^2/25)$,
  order 12, $A_0,K_0,Q_0$, $A_1,K_1,Q_1$, order-128 $B\oplus C$ verified exactly.
- Negative Hermitian candidates: the anomaly signature $D_\eta$ of `prop:anomsig` matches
  $c$ in only 3 of 14 real classes; the diagonal cosine form
  $H_{x,y}=2\cos(2\pi q(x-y))$ matches in 2 of 40 and is degenerate in 15; the Fourier form
  $e^{2\pi i b(x,y)}/\sqrt{|A|}$ depends only on $b$ (so $E_1$ and $F_1$, same $b$,
  $c=0\ne4$, give the same signature 2).

## 4. Open subquestions (m6 §6; the remaining gap)

- **Q1 (Aut-equivariant section).** In the stable range $r>\ell(A)+2$,
  $O(L)\to\operatorname{Aut}(A,q)$ is surjective (Nikulin). Does it split for every
  $(A,q)$? If not, compute the obstruction in the non-abelian
  $H^2(\operatorname{Aut}(A,q),O_\#(L))$ (test on the order-12 example and on
  $x\oplus x\cong y\oplus y$). Concrete $H^0$/rank-2 mechanisms: for
  $H_p=((\mathbb Z/p)^2,xy/p)$ the two isotropic axes are the only Lagrangians and
  $\operatorname{Aut}(q)\cong\mathbb F_p^\times\rtimes C_2$ swaps them (no invariant
  Lagrangian); the rank-2 lattice $\begin{pmatrix}0&p\\p&0\end{pmatrix}$ has
  $O(L_p)=\{\pm I,\pm\text{swap}\}$, missing $\operatorname{diag}(a,a^{-1})$ for $p>3$.
  The corrected statement for Arf1: $\operatorname{Aut}(F_1)=S_3$ has trivial Schur
  multiplier ($H^2(S_3,U(1))=0$), so the obstruction here is *not* an $S_3$ Schur cocycle.
  *Answered for the two test forms $F_1$ and the order-12 group in §9: the extension splits in
  the stable range and for every indefinite lattice, but the splitting section is not unique
  up to conjugacy. Further test forms $H_3$, $H_5$ and the anisotropic $(\mathbb Z/3)^2$ form
  are treated in §10 (same conclusion: splits in the stable range, sections never unique).
  Further exact splitting/section classifications (rank-1 lattices, all irreducible ADE root
  lattices, $E_8^r$ stabilisation, the indefinite rank-2 pairs $L_2$ and $P_p=pU$) are in
  §15; the Kneser--Eichler structure of the discriminant kernel in the stable range is in
  §16; the first surjective non-split family is in §17; complementary $Q=C_2$/$Q=V_4$
  splitting results (the $H_2$ case and the involution criterion) are in §18; the complete
  classification of exponent-$2$ forms with $|\operatorname{Aut}|=2$ is in §19; the
  definite rank-$10$ and rank-$14$ genera of $A_1^2{}^\pm$ are classified in §20 (all
  classes split; independently confirmed in §22); the indefinite genera of
  $\Delta_3^1,\Delta_3^2$ are in §21 (each is a single class and all split); the definite
  $\Delta_3^1/\Delta_3^2$ genera in ranks $7,9,15$ are classified in §23 (ranks $7,9$
  split completely; rank $15$ has nine classes, one non-surjective; independently confirmed
  in §25); the non-surjective
  rank-$15$ class generalizes to infinite primitive families in ranks $15+8j$ (§24); the
  rank-$17$ full-root ADE search up to determinant $128$ is in §26 (three non-surjective
  classes); primitive rank-$17$ families, $E_8$ propagation and the corrected order-$4$
  bound are in §27; the general
  splitting criterion and the remaining infinite cases stay open.*
- **Q2 (full Kawauchi–Kojima graded realisation).** Can the sequence
  $(\sigma_k)\in(\mathbb Z/8\cup\{\infty\})^{\mathbb N}$ be realised as signature mod 8 of
  a natural graded family $V_k(A,q)$, distinguishing the order-12 class of order 4?
  *Answered in §12.2: the sequence extends canonically as the phases $\sigma_k$ of the
  higher Gauss sums $\tau_{2^k}$, the finite values are realised levelwise by the quotient
  forms on $A/A[2^k]$, natural graded families compatible with condensation/anti-isometries
  are obstructed, and the sequence distinguishes the order-12 class from trivial.*
- **Q3 (2-adic Hermitian/Brown lift).** Does every finite quadratic module lift to a
  Hermitian lattice over a ring with involution (e.g. $\mathbb Z_2[i]$ or $\mathbb Z/4$)
  with Brown invariant $c(A,q)$? *Answered negatively in §11 (no natural reading lifts every
  finite quadratic module; the exact image is described for the trace and even readings).*
- **Q4 (minimal positive rank carry cocycle).** Compute $s_{\min}(A,q)$; is
  $s_{\min}(A\oplus B)-s_{\min}(A)-s_{\min}(B)\in8\mathbb Z$ a canonical 2-cocycle?
  ($s_{\min}(x)=2$, $s_{\min}(y)=6$, $s_{\min}(x\oplus x)=4$.)
  *Answered in §13: $s_{\min}\in\{r_0,r_0+8\}$ by Nikulin's criterion (with the boundary
  bit); the carry is a symmetric 2-cocycle automatically, takes values in $\{-2,-1,0\}$,
  and has canonical class $[d]=-c^*[\varepsilon]$ of order $8$, non-coboundary by O1.*
  *The defect $\tau=(s_{\min}-\hat c(c))/8$ has a closed formula and is a local/genus
  invariant, §14.*
- **Q5 (anti-isometry extension in lattice terms).** Does extension of an anti-isometry of
  $B\le A$ correspond to lifting to an even overlattice, and is the obstruction the
  $c=0$ vs $c=4$ dichotomy of Proposition A?
  *Answered in §12.1: for non-degenerate $B\le A$ the criterion is $B^\perp$ real
  (independent of the anti-isometry); the $c=0$/$c=4$ dichotomy does not detect the
  obstruction, the minimal failure is order $128$, and Witt cancellation fails for
  $2$-primary groups (`reality.tex` `prop:wittmetric` and `rem:wittmetric2`).*


\begin{center}
\begin{tikzpicture}[font=\scriptsize,
  box/.style={draw, rounded corners=2pt, align=center, inner sep=3pt, text width=2.78cm, minimum height=1.75cm},
  root/.style={draw, rounded corners=3pt, align=center, inner sep=4pt, fill=blue!8, font=\small\bfseries}]
\node[root] (root) at (0,2.35) {Open Problem 7: lattice realisation of $c(A,q)\in\mathbb Z/8$};
\node[box] (q1) at (-6.15,0) {\textbf{Q1: Aut-lift}\\[1pt] splitting of\\ $1\to O_\#(L)\to O(L)\to Q\to1$\\ §9--10, §15--17\\ \textit{general criterion open}};
\node[box] (q2) at (-3.08,0) {\textbf{Q2: KK graded}\\[1pt] phases $\sigma_k$ of $\tau_{2^k}$;\\ quotient forms on $A/A[2^k]$;\\ obstructions;\\ \textit{completeness open}};
\node[box] (q3) at (0,0) {\textbf{Q3: 2-adic lift}\\[1pt] no natural Hermitian/Brown\\ reading lifts all forms;\\ trace/even exact image\\ §11};
\node[box] (q4) at (3.08,0) {\textbf{Q4: $s_{\min}$, carry, $\tau$}\\[1pt] $s_{\min}=\ell$ or $\ell+8$ by\\ boundary bit; $d\in\{-2,-1,0\}$;\\ $[d]=-c^*[\varepsilon]$; closed $\tau$\\ §13--14};
\node[box] (q5) at (6.15,0) {\textbf{Q5: anti-isometry}\\[1pt] $B^\perp$ real criterion;\\ minimal order $128$;\\ Lagrangian cocycle;\\ Witt cancellation fails\\ §12.1};
\coordinate (bus) at (0,1.55);
\draw[-{Latex[length=2mm]}] (root.south) -- (bus);
\foreach \q in {q1,q2,q3,q4,q5} \draw[-{Latex[length=2mm]}] (bus) -| (\q.north);
\end{tikzpicture}
\end{center}

**Figure 1.** Status of the five subquestions Q1--Q5 of Open Problem 7 after the follow-up swarms; section numbers refer to this synthesis.

## 5. Literature status (m2)

- Milgram, *Surgery with coefficients*, Ann. of Math. 100 (1974) 194–248,
  DOI `10.2307/1971072`; Wall, *Quadratic forms on finite groups* (1963) and *II*, Bull.
  London Math. Soc. 4 (1972) 156–160, DOI `10.1112/blms/4.2.156`; Nikulin, Izv. 43 (1979) /
  Math. USSR-Izv. 14 (1980) 103–167, DOI `10.1070/IM1980v014n01ABEH001060`; Zhu,
  *Finite quadratic modules and lattices*, Comm. Algebra 52 (2024) 604–629,
  arXiv:2110.06783 (explicit least-rank block Gram matrices: prior art); Taylor,
  arXiv:2208.06319; Geiko–Moore, arXiv:2209.04519; Kawauchi–Kojima, Math. Ann. 253 (1980)
  29–42.
- Kawauchi–Kojima "signature invariants" are a **sequence**
  $\sigma_k\in\mathbb Z/8\cup\{\infty\}$ of Gauss-sum phases of 2-primary bilinear
  linkings, not a single lattice signature; the single $c$ is one component.
- No Hermitian/Krein analogue producing $c(A,q)$ for all finite metric groups was found
  (only Wall 1972's remark about replacing $\mathbb Z$ by an order with involution).
- What is genuinely open in the literature: a canonical/coherent functorial realisation
  (compatible lifts of isometries/anti-isometries/condensation), not the existence of
  block lattices.

## 6. Gap flag (unaccepted directions)

Two directions produced no accepted report and are not used anywhere in this note:

- **m5 (d3, obstruction theory)** never submitted its revised text (a draft is on disk; no
  verdict was issued). Its subject matter — $H_p$/polarisation obstructions, the rank-2
  $L_p$ lift failure, the unitary Fourier operator $U_q$ with
  $\operatorname{Tr}U_q=e^{-2\pi i c/8}$, and the parity obstruction — is represented above
  only where the accepted m6 report restates and checks it (§3.5, §3.8) and in the accepted
  m3 report's obstruction list (§3.5, §3.7).
- **m1 (d1, explicit block lattices)** ended without submitting; its `report.md` and two
  scripts are on disk, unverified. Block realisations are prior art (Zhu 2024).

No change to `reality.tex` (including Open Problem 7 wording) was made; any edit requires
the user's go-ahead, a rebuild and a `cmp` of the canonical PDFs.

## 7. Files

- `.ultramath/smxplacod/m2/report.md` — literature and prior art (accepted).
- `.ultramath/smxplacod/m3/report.md`, `scripts/report_checks.py` — Clifford/Brauer–Wall
  construction and obstructions (accepted).
- `.ultramath/smxplacod/m4/report.md`, `block_table.md`, `collisions.md`,
  `summary_stats.txt` — exact census, 114 block Gram matrices, collisions, checks (accepted).
- `.ultramath/smxplacod/m6/report.md` — critical synthesis, proof blueprint, open
  subquestions (accepted).
- `.ultramath/smxplacod/m1/report.md`, `m5/report.md` — not accepted; not used (see §6).

## 8. Reproduce

```
# m4 (exact census and block tables; ~30 s total plus summary_stats ~30 s)
cd .ultramath/smxplacod/m4
python3 compute_table32.py        # |A| <= 32 table
python3 verify_blocks.py          # block Gauss-sum formulas
python3 verify_criterion.py       # 4987 block multisets, 861 twist-real, 0 mismatches
python3 block_table.py            # 114 Gram matrices -> block_table.md (all assertions pass)
python3 verify_cond.py            # 5416 subgroups, 561 isotropic, 0 mismatches
python3 verify_small_anti.py      # anti-isometries/involutions |A| <= 32
python3 summary_stats.py          # orders 64/81/128/256 (and 49/121/125)
python3 examples.py; python3 examples_extra.py; python3 anomsig_check.py; python3 hermit_candidates.py

# m3 (blockwise signs, relations, examples)
cd .ultramath/smxplacod/m3/scripts
python3 report_checks.py
```

## 9. Addendum: Q1 for the test forms — splitting and conjugacy

Two follow-up swarms addressed Q1 (splitting of $1\to O_\#(L)\to O(L)\to
\operatorname{Aut}(A,q)\to1$) on the two test forms: `smxpovu2o` (8 members; accepted **m1**,
**m6**; ended solved) and `smxppfjn1` (6 members; accepted **m3**, **m4**, **m2**, **m6**;
ended solved). All computations below were re-run by the coordinator; the $D_4$ enumeration,
the $L_4$ isotropic basis and the ten $D_4\oplus U$ invariants were also recomputed
independently.

### 9.1 The two test forms and their realisations

- $F_1=((\mathbb Z/2)^2,\,q(x,y)=(x^2+xy+y^2)/2\bmod1)$: $q=\tfrac12$ on the three nonzero
  elements, $c(F_1)=4$, $\operatorname{Aut}(F_1)=S_3$ (order 6), $\ell(F_1)=2$.
- Order-12 form $A=\mathbb Z_2^2\times\mathbb Z_3$,
  $q=x^2/4+y^2/4+2z^2/3\bmod1$: $c(A,q)=0$,
  $\operatorname{Aut}(A,q)=C_2\times C_2=\langle\sigma_2,\sigma_3\rangle$ with
  $\sigma_2(x,y,z)=(y,x,z)$, $\sigma_3(x,y,z)=(x,y,-z)$ (order 4).
  Its minimal number of generators is $\ell(A)=2$ (invariant factors $2\mid6$; $p$-ranks
  $\ell_2=2$, $\ell_3=1$; the value $3$ is the sum of the $p$-ranks and is not $\ell(A)$).
  Note $q\not\cong -q$.
- Realising lattices: $D_4$ (rank 4, $\det4$, signature $(4,0)$, disc $F_1$);
  $L_0=A_1^2\oplus E_6$ (rank 8, $\det12$, signature $(8,0)$, disc $A$);
  $L_2=\langle2\rangle\oplus\langle-6\rangle$ (rank 2, $\det-12$, signature $(1,1)$, disc
  $A$, the minimal-rank indefinite realisation);
  $N=(-D_6)\oplus(-A_2)$ (rank 8, $\det12$, signature $(0,8)$, disc $A$);
  $L_4=A_1^2\oplus(-A_2)$ (rank 4, $\det12$, signature $(2,2)$, disc $A$).

**$L_4$ is isotropic (correction).** With $G_{L_4}=\operatorname{diag}(2,2,
\left(\begin{smallmatrix}-2&1\\1&-2\end{smallmatrix}\right))$, the vectors
$e=(1,0,1,0)$, $f=(1,0,1,1)$, $u=(0,1,0,0)$, $w=(3,0,4,2)$ give a basis with Gram matrix
$U\oplus\langle2\rangle\oplus\langle-6\rangle$ ($U=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$),
and $M=\left(\begin{smallmatrix}-1&-2&1&1\\2&1&-1&-1\\-2&-2&2&1\\-2&-2&1&2\end{smallmatrix}\right)$
is an isometry with $M=I+N$, $N^2\ne0$, $N^3=0$, hence of infinite order. So $O(L_4)$ is
infinite; the group of order $96$ is only the block subgroup $H_0=O(A_1^2)\times O(-A_2)$
(kernel $N_0=W(A_1^2)\times W(A_2)$ of order 24). This supersedes an earlier table entry
that listed $|O(L_4)|=96$ and 8 classes as exact.

### 9.2 Splitting (Q1): answer yes in the stable range

Nikulin (Izv. 43 (1979) / Math. USSR-Izv. 14 (1980), Thm 1.14.2, Cor. 1.13.4): an even
indefinite lattice $L$ with $\operatorname{rank}L\ge \ell(A_L\otimes\mathbb Z_p)+2$ for all
$p$ (and not the exceptional $2$-adic case) is unique in its genus and
$O(L)\to\operatorname{Aut}(A_L,q_L)$ is surjective. Both test forms satisfy these
inequalities for every indefinite lattice ($F_1$: $p-q\equiv4\pmod8$ forces rank $\ge6$;
$A$: $p-q\equiv0\pmod8$, rank $\ge4$, the rank-2 case $L_2$ checked directly).

- **$F_1$, $L=D_4$:** $O(D_4)=W(D_4)\rtimes S_3$ has order $1152$, $O_\#(D_4)=W(D_4)$ has
  order $192$, quotient $S_3$. The diagram automorphisms of the $D_4$ Dynkin diagram
  (central node first, $\alpha_1,\alpha_3,\alpha_4$ leaves) give the section
  $\tau=\left(\begin{smallmatrix}1&0&0&0\\0&0&1&0\\0&1&0&0\\0&0&0&1\end{smallmatrix}\right)$,
  $\rho=\left(\begin{smallmatrix}1&0&0&0\\0&0&0&1\\0&1&0&0\\0&0&1&0\end{smallmatrix}\right)$
  with $\tau^2=\rho^3=(\tau\rho)^2=I$, generating $S_3$ and acting faithfully on
  $D_4^*/D_4$. So $D_4$ splits: $O(D_4)=W(D_4)\rtimes\langle\tau,\rho\rangle$.
  Every $D_4\oplus E_8^a\oplus E_8(-1)^b\oplus U^c$ splits blockwise (identity on the
  unimodular summands).
- **$A$, $L_0=A_1^2\oplus E_6$:** $O(L_0)=O(A_1^2)\times O(E_6)$,
  $|O(A_1^2)|=8$, $|O(E_6)|=2|W(E_6)|=103\,680$, $|O(L_0)|=829\,440$,
  $O_\#(L_0)=C_2^2\times W(E_6)$ of order $207\,360$. The section is
  $g_2=\operatorname{diag}(\mathrm{swap},I_6)$, $g_3=\operatorname{diag}(I_2,-I_6)$
  ($g_2^2=g_3^2=I$, $g_2g_3=g_3g_2$, image $V_4$). (Equivalently, on the $E_6$ block one may
  use the diagram involution $P_{E_6}$ or a root reflection $R_{E_6}$ twisted by $-I_6$;
  see §9.3.)
- **$A$, $L_2=\langle2\rangle\oplus\langle-6\rangle$ (rank 2, signature $(1,1)$):** $O(L_2)
  \cong D_\infty\times C_2$ is infinite; it splits with
  $H_2=\{I_2,\,-I_2,\,Pr,\,-Pr\}$, $P=\left(\begin{smallmatrix}2&3\\1&2\end{smallmatrix}\right)$,
  $r=\left(\begin{smallmatrix}1&0\\0&-1\end{smallmatrix}\right)$,
  $O_\#(L_2)=\langle s,P^2\rangle\cong D_\infty$ of index 4.
- **$A$, $N=(-D_6)\oplus(-A_2)$:** splits with
  $h_1=\operatorname{diag}(P_{D_6},I_2)$ ($P_{D_6}$ the fork swap),
  $h_2=\operatorname{diag}(I_6,-I_2)$.
- **All indefinite lattices split.** Let $L$ be even indefinite with disc form $F_1$ and
  signature $(p,q)$; Milgram forces $p-q\equiv4\pmod8$, and the split models
  $D_4\oplus U^q\oplus E_8^s$ (if $p\ge q$) or $(-D_4)\oplus U^p\oplus E_8(-1)^s$ (if
  $q>p$) realise every such signature; Nikulin's uniqueness identifies $L$ with one of them,
  and splitting is an isometry invariant. Likewise for $A$: $p-q\equiv0\pmod8$ and the split
  models $L_2\oplus U^{q-1}\oplus E_8^s$ / $L_2\oplus U^{p-1}\oplus E_8(-1)^s$ (and
  $N\oplus\dots$ for $q-p\ge8$) cover all signatures.
- **Definite failures of surjectivity (outside the stable range).** $D_{12}$ has
  discriminant form $F_1$ and signature $(12,0)$, but $O(D_{12})=B_{12}=W(D_{12})\rtimes C_2$
  acts on $F_1$ with image $C_2<S_3$: no section exists. $D_4\oplus E_8$ has the same rank
  and signature and splits. Similarly $-E_7\oplus\langle-6\rangle$ (rank 8, signature
  $(0,8)$, $\det12$) has disc form $A$, $O=W(E_7)\times\{\pm1\}$ of order $5\,806\,080$, and
  image $C_2<V_4$ (only the sign change acts, as $\sigma_3$); no $V_4$-section exists. The
  genus of the order-12 form in signature $(0,8)$ therefore contains at least two classes,
  the non-split $-E_7\oplus\langle-6\rangle$ and the split $N=(-D_6)\oplus(-A_2)$ (and the
  genus in signature $(12,0)$ for $F_1$ contains $D_{12}$ and $D_4\oplus E_8$).

So for both test forms Q1 has a positive answer in the stable range and for every indefinite
lattice; no non-abelian $H^2$ obstruction occurs; the only failure mechanism seen is failure
of surjectivity for certain definite lattices of small rank.

### 9.3 Conjugacy: the splitting section is far from unique

Write $G=O(L)$, $N=O_\#(L)=\ker(G\to Q)$, $Q=\operatorname{Aut}(A,q)$, and fix a base
section $s_0$. Sections $s$ correspond to $Z^1(Q,N)$ by $s(x)=c(x)s_0(x)$, $N$-conjugacy
classes to the pointed set $H^1(Q,N)$, and $G$-conjugacy of complements coincides with
$N$-conjugacy ($gHg^{-1}=nHn^{-1}$). For non-abelian $N$ one has
$|H^1|\ne |Z^1|/|B^1|$ in general, and $|B^1|=|N|/|N^Q|$. In every model below the
$Q$-action on $H^1(Q,N)$ is trivial (verified by orbit enumeration), so $G$-classes
$=N$-classes $=|H^1(Q,N)|$.

| $L$ | rank / signature | $|O(L)|$ | $|N|$ | $Q$ | sections $=|Z^1|$ | $O(L)$-classes | orbit sizes |
|---|---|---|---|---|---|---|---|
| $D_4$ | $4$ / $(4,0)$ | 1,152 | 192 | $S_3$ | **224** | **5** | 96, 48, 48, 16, 16 |
| $L_0=A_1^2\oplus E_6$ | $8$ / $(8,0)$ | 829,440 | 207,360 | $C_2^2$ | **201,856** | **90** | $2\times45$ |
| $N=(-D_6)\oplus(-A_2)$ | $8$ / $(0,8)$ | 552,960 | 138,240 | $C_2^2$ | **413,440** | **448** | $112\times4$ |
| $L_4$ block $H_0$ | $4$ / $(2,2)$ | 96 (block) | 24 | $C_2^2$ | **40** | **8** (block) | 2,2,6,6,6,6,6,6 |

- $D_4$: $|Z^1|=224$, $|B^1|=192/12=16$, $|Z^1|/|B^1|=14\ne5$. Eight or more distinct
  $O(L_4)$-classes: the eight block classes on $L_4$ have distinct trace triples, hence stay
  pairwise non-conjugate in the full (infinite) $O(L_4)$; m6 sharpens this to $\ge36$ (§9.5);
  the exact full count is open.
- $L_0$: $|Z^1|=4\cdot50\,464$, where $50\,464$ is the number of commuting involution pairs
  in $W(E_6)$ (892 involutions including the identity), falling into $45$ $W(E_6)$-orbits;
  the $A_1^2$ factor contributes $2$ orbits, so $90=2\cdot45$ classes.
- $N$: $112$ orbits of commuting pairs $(t,v)$ with $t\in W(D_6)\sigma$ an involution
  ($632$ such, $6$ orbits) and $v\in W(D_6)$ an involution commuting with $t$ ($41\,344$
  pairs), times $4$ orbits in $\operatorname{Hom}(C_2^2,S_3)$: $448=112\cdot4$ classes.
- **Explicit non-conjugate sections.**
  - $D_4$: the diagram section $(\tau,\rho)$ (fixed lattice $D_4^H\cong A_2$, rank 2) versus
    $(-\tau,\rho)$ (fixed lattice $0$); the five classes have fixed-lattice ranks
    $0,0,1,1,2$ and one distinguishes them by the character of $S_3$ on $D_4\otimes\mathbb C$
    and the isometry type of $D_4^H$ (e.g. classes with character $(4,0,1,1,0,0)$ have
    $D_4^H\cong\langle6\rangle$ and $\langle2\rangle$).
  - $L_0$: $(g_2,g_3)$ (fixed lattice of rank 1) versus
    $(\operatorname{diag}(\mathrm{swap},R_{E_6}),g_3)$ (fixed rank 2; traces
    $\operatorname{tr}g_2=6$ vs $4$).
  - $N$: $(h_1,h_2)$ (fixed rank 5) versus $(h_1,\operatorname{diag}(I_6,-R_{A_2}))$
    (fixed rank 6; or $h_1'=\operatorname{diag}(P_{D_6},R_{A_2})$ with trace $4$ vs $6$).
  - $L_4$ block: $(\operatorname{diag}(\mathrm{swap},I_2),\operatorname{diag}(I_2,-I_2))$
    (fixed rank 3) versus the same with $R_{A_2}$ on the $-A_2$ block (fixed rank 2).
- **Stabilisations change the class count.**
  - $+E_8$: $O(L\oplus E_8)=O(L)\times O(E_8)$ and
    $\#\text{classes}(L\oplus E_8)=\#\text{classes}(L)\cdot h_Q(W(E_8))$, where
    $h_Q(W(E_8))=\#\{\text{$W(E_8)$-classes of homomorphisms }Q\to W(E_8)\}$. Exact:
    $h_{S_3}(W(E_8))=36$ and $h_{C_2^2}(W(E_8))=327$ (from the 10 involution classes and 4
    order-3 classes of $W(E_8)$; the order-3 inversion-coset orbit counts are
    $1,10,4,11$, summing to 26, so $10+26=36$; centralizer involution-class sums
    $10+10+20+20+35+37+37+46+56+56=327$). Hence **$D_4\oplus E_8$: 180 classes** and
    **$L_0\oplus E_8$: 29,430 classes**.
  - $+U$: $O(L)\times O(U)\subsetneq O(L\oplus U)$ is infinite, $O(U)\cong C_2^2$; lower
    bounds $D_4\oplus U\ge10$, $L_0\oplus U\ge148$, $D_4\oplus E_8\oplus U\ge48$ (distinct
    fixed-lattice/trace invariants; 25 distinct trace triples for $S_3\to W(E_8)$).
  - So the number of conjugacy classes is not an invariant of the discriminant form; it
    grows under adding unimodular summands.

**Conclusion for Q1.** For both $F_1$ and the order-12 form the extension splits in the
stable range (and for all indefinite lattices), but the splitting section is not unique up
to conjugacy: the diagram section is 1 of 5 classes for $D_4$, and $(g_2,g_3)$ is 1 of 90
for $A_1^2\oplus E_6$. "Splits" therefore does not mean "canonically split"; the conjugacy
classes of sections are an additional invariant not determined by the discriminant form.

### 9.4 Files and reproduction

- `.ultramath/smxpovu2o/m1/report.md`, `verify_q1.py` — first solution of Q1 (accepted).
- `.ultramath/smxpovu2o/m6/report.md`, `verify_report.py`, `fqm.py`, `lattice_utils.py` —
  second solution of Q1 (accepted): $D_4$, $L_0$, $L_2$, $N$, $D_{12}$, $-E_7\oplus\langle-6\rangle$.
- `.ultramath/smxppfjn1/m3/report.md` with `d4.py`, `d4_check.py`, `l4.py`, `e6.py`,
  `d6.py`, `final_checks.py`, `verify_forms.py` — conjugacy counts for $D_4$, $L_0$,
  $L_4$ (block), $N$ (accepted; its $L_4$ row is superseded by m4/m2).
- `.ultramath/smxppfjn1/m4/report.md` with GAP/Sage scripts `D4.g`, `L4_isotropic.g`,
  `L4.g`, `L4_trace.g`, `explicit_sections.g`, `stabilization_bounds.g`, `e8_counts.py`,
  `e8_trace_profiles.py` — the $L_4$ correction and the exact $E_8$ multipliers (accepted).
- `.ultramath/smxppfjn1/m2/report.md` with `d4_py.py`, `l4_py.py`, `verify_explicit.py`,
  `invariants_stab.py`, `d4.g`, `e6_pairs.g`, `d6.g`, `e6_order.g`, `e6_types.g` —
  independent verification (accepted).
- `.ultramath/smxppfjn1/m6/report.md` with `d4.py`, `d4b.py`, `d4inv2.py`, `d4.g`,
  `we6.g`, `we6b.g`, `n2.g`, `d6check3.py`, `l4_check.py`, `l4block.py`, `l4_orbits2.py`,
  `e8.sage`, `e8d.sage` — character-theoretic counting, independent confirmation and the
  $L_4$ lower bound (accepted; see §9.5).

```
# splitting
python3 .ultramath/smxpovu2o/m1/verify_q1.py
python3 .ultramath/smxpovu2o/m6/verify_report.py
# conjugacy
cd .ultramath/smxppfjn1/m3 && python3 d4.py && python3 d4_check.py && python3 l4.py && python3 e6.py && python3 d6.py
cd .ultramath/smxppfjn1/m4 && gap -q -b D4.g && gap -q -b L4_isotropic.g && sage e8_counts.py
cd .ultramath/smxppfjn1/m2 && python3 d4_py.py && python3 l4_py.py && python3 verify_explicit.py
```

### 9.5 m6 (d5, character-theoretic counting): refinements

Fourth accepted report of `smxppfjn1` (character/class-algebra direction); it reproduces all
counts above and adds:

- **$L_4$: at least 36 $O(L_4)$-classes.** A bounded search (isometry matrices with entries in
  $[-4,4]$) finds 344 sections; their characters on $L_4\otimes\mathbb Q$ realise 36 distinct
  quadruples $(\operatorname{rank},\operatorname{signature})$ of the four eigenspaces
  $V_\chi$ ($\chi\in\widehat Q$). Since conjugation by an isometry maps $V_\chi(s)$
  isometrically onto $V_\chi(gsg^{-1})$, these 36 patterns are pairwise non-conjugate in the
  full $O(L_4)$. (This improves the $\ge 8$ from trace triples in §9.3; the exact count is
  open, and the number of $O(L_4)$-classes is finite by Jordan–Zassenhaus.)
- **$L_0$: characters do not separate the 90 classes.** The 90 classes realise 66 distinct
  characters of $Q$ on $L_0\otimes\mathbb Q$ (the 45 $W(E_6)$-pairs realise 41 distinct
  fixed-rank triples), so characters alone leave at least 24 classes undistinguished
  ($90-66$); the fixed lattice $L^H$ or the pair class is still needed.
- **$D_4$ explicit representatives** (five pairs of $4\times4$ integral matrices in the
  simple-root basis, with $L^H$: $0$, $\langle2\rangle$, $\langle6\rangle$, $0$, $A_2$ and
  fixed ranks $(2,0,2),(2,2,2),(2,2,2),(1,2,1),(3,2,3)$); the diagram section is the class
  of size 16 with $L^H\cong A_2$.
- **$h_{E_8}(S_3)=36$ by a second route:** summed over involution classes $u$ of $W(E_8)$,
  the number of $C_{W(E_8)}(u)$-orbits on $\{y:y^3=1,\ uyu^{-1}=y^{-1}\}$ is 36 ($26$ orbits
  with $y$ of order 3, from `e8d.sage`: $0,0,2,2,9,1,1,1,5,5$, plus $10$ from $y=1$). Also
  $|\operatorname{Hom}(S_3,W(E_8))|=236\,367\,632$, so $D_4\oplus E_8$ has
  $5\cdot36=180$ classes and $224\cdot236\,367\,632$ sections; $h_{E_8}(C_2^2)=327$ again
  ($10+10+37+37+46+35+20+20+56+56$), so $L_0\oplus E_8$ has $29\,430$ classes.
- **$W(E_8)$ class data:** 112 classes; 10 involution classes (sizes
  $1,1,120,120,3150,3780,3780,37800,37800,113400$; $199\,952$ involutions); 4 order-3
  classes (sizes $2240,89600,268800,4480$, all real; $365\,120$ order-3 elements).
- **$+U$ bounds by character sums** (weaker than §9.3 and consistent with it):
  $D_4\oplus U\ge6$, $L_0\oplus U\ge75$.
- Minor misprint in that report: the printed summand list for $h_{E_8}(S_3)$,
  "$1+1+2+2+10+3+3+2+6+6$", does not match its own `e8d.sage` output (per-class orbits
  $0,0,2,2,9,1,1,1,5,5$ on order-3 elements, plus $1$ per class for $y=1$); the total
  $36$ is correct and agrees with m4's independent $10+26$.

Reproduction: `cd .ultramath/smxppfjn1/m6 && python3 d4.py && python3 d4inv2.py && gap -q -b
we6b.g && gap -q -b n2.g && python3 l4_orbits2.py && sage e8d.sage`.

## 10. Addendum: Q1 for $H_3$, $H_5$ and the anisotropic $(\mathbb Z/3)^2$ form

Swarm `smxprmwaq` (8 members, model `deepseek/deepseek-v4.1-flash`, 100 steps/member, 360
min) tested Q1 and the conjugacy classification on three further forms: the hyperbolic
$H_p=((\mathbb Z/p)^2,\,xy/p)$ for $p=3,5$ and the anisotropic
$Q=((\mathbb Z/3)^2,\,(x^2+y^2)/3)$. Accepted reports: **m4** (d3) and **m1** (d2); six
members were still running when this section was written. All computations were rerun by the
coordinator (including the Sage $W(E_8)$ count, 52 s) and the explicit splitting matrices
were checked independently.

### 10.1 The three forms

| form | $\ell(A)$ | $c(A,q)$ | $\operatorname{Aut}(A,q)$ | notes |
|---|---:|---:|---|---|
| $H_3=((\mathbb Z/3)^2,xy/3)$ | 2 | 0 | $V_4$ (order 4) | metabolic; the two isotropic axes are the only Lagrangians and $\operatorname{Aut}$ swaps them |
| $H_5=((\mathbb Z/5)^2,xy/5)$ | 2 | 0 | $D_8$ (order 8) | $\operatorname{Aut}=\{\operatorname{diag}(a,a^{-1})\}\rtimes\langle\mathrm{swap}\rangle=\mathbb F_p^\times\rtimes C_2$ |
| $Q=((\mathbb Z/3)^2,(x^2+y^2)/3)$ | 2 | 4 | $D_8=O_2^-(3)$ (order 8) | anisotropic; $q\cong -q$ via $\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$; 8 anti-isometries of orders 4 and 8 (4 each), no anti-involution |

For $Q$ no lattice of rank $<4$ exists (Milgram forces $\sigma(L)\equiv4\pmod8$, while
$|\sigma|\le\operatorname{rank}\le3$). Rank $4$ is necessarily definite: $A_2\oplus A_2$
(signature $(4,0)$, $\det9$) and $-A_2\oplus -A_2$ (signature $(0,4)$) realise $Q$; the
minimal indefinite rank is $6$, signature $(5,1)$ ($A_2\oplus A_2\oplus U$).

### 10.2 Splitting and conjugacy: verdict table

| form | lattice $L$ | rank, signature | $O(L)\to Q$ | splits? | sections | $O(L)$-classes |
|---|---|---:|---|---|---:|---:|
| $H_3$ | $L_3=\left(\begin{smallmatrix}0&3\\3&0\end{smallmatrix}\right)=3U$ | $2,(1,1)$ | isom. onto $V_4$ | **yes** | 1 | **1** |
| $H_5$ | $L_5=5U$ | $2,(1,1)$ | image $V_4$ of index 2 | **no** | 0 | **0** |
| $Q$ | $A_2\oplus A_2$ | $4,(4,0)$ | onto $D_8$, $|O_\#|=36$ | **yes** | **60** | **4** |
| $Q$ | $(-A_2)\oplus(-A_2)$ | $4,(0,4)$ | onto $D_8$ | **yes** | 60 | 4 |
| $Q$ | $A_2\oplus A_2\oplus E_8$ | $12,(12,0)$ | onto $D_8$ | **yes** | $168\,319\,933\,440$ | **2712** |
| $H_3$ | $L_3\oplus U$ (and $+U^k$, $+E_8$, $+E_8(-1)$, $+U+E_8$) | indefinite | onto | **yes** | infinite | $\ge10$ ($\ge7$ for $+E_8$) |
| $H_5$ | $L_5\oplus U$ | $4,(2,2)$ | onto | **yes** | infinite | $\ge3$ |
| $H_5$ | $L_5\oplus U^k$ ($k\ge1$), $L_5\oplus U\oplus E_8$ | indefinite | onto | **yes** | infinite | $\ge3$ |
| $H_5$ | $L_5\oplus E_8$, $L_5\oplus E_8(-1)$ | $10,(9,1),(1,9)$ | onto | **yes** | infinite | $\ge2$ |
| $Q$ | $A_2\oplus A_2\oplus U$ (and $+U^2,U^3$) | $6,(5,1)$ etc. | onto | **yes** | infinite | $\ge29$ |
| $Q$ | $A_2\oplus A_2\oplus E_8(-1)$ | $12,(4,8)$ | onto | **yes** | infinite | $\ge7$ |
| $Q$ | $(-A_2)\oplus(-A_2)\oplus E_8(-1)$ | $12,(0,12)$ | onto | **yes** | — | 2712 |

For the infinite groups the exact counts are not determined (they are finite by
Jordan–Zassenhaus); the numbers are unconditional lower bounds from distinct
trace/fixed-lattice invariants.

### 10.3 Minimal-rank realisations

- **$H_3$, $L_3=3U$:** $O(L_3)=\{\pm I,\pm\mathrm{swap}\}\cong V_4$ (solving
  $M^{\mathsf T}UM=U$ over $\mathbb Z$ forces signed permutations), $O_\#(L_3)=1$, and
  $O(L_3)\xrightarrow{\sim}\operatorname{Aut}(H_3)$; the section is **unique** (1 section,
  1 class).
- **$H_5$, $L_5=5U$:** same $O(L_5)=\{\pm I,\pm\mathrm{swap}\}$ of order 4; its image is the
  index-2 subgroup $V_4\subsetneq D_8$; $\operatorname{diag}(2,3)$ and $\operatorname{diag}(3,2)$
  do not lift. Not surjective, **0 sections**. Rank 2 is below the stable range $\ell+2=4$;
  $L_5$ is the only indefinite non-split lattice for these forms.
- **$Q$, $A_2\oplus A_2$:** $O(L)=(O(A_2)\times O(A_2))\rtimes C_2$, $|O|=12^2\cdot2=288$,
  $O_\#=W(A_2)\times W(A_2)$ ($36$), image $D_8$. Section:
  $n_1=\operatorname{diag}(-I_2,I_2)$, $n_2=\operatorname{diag}(I_2,-I_2)$,
  $\tau=\left(\begin{smallmatrix}0&I_2\\I_2&0\end{smallmatrix}\right)$ generate an order-8
  dihedral subgroup (equivalently $g_1=\operatorname{diag}(-I_2,I_2)$ and the block swap
  $s$). **60 sections, 4 $O(L)$-classes**, orbit sizes $18,18,18,6$, stabilisers
  $2,2,2,6$. Trace vector on $(1,A,A^2,A^3,B,AB,A^2B,A^3B)$ and fixed lattice $L^H$
  separate them: class 0: $(4,0,0,0,0,2,0,2)$, $L^H$ rank 1 ($\langle4\rangle$); class 1:
  $(4,0,0,0,0,-2,0,-2)$, $L^H=0$; classes 2 and 3 share the character
  $(4,0,-4,0,0,0,0,0)$ and $L^H=0$, and are separated by the fixed lattice of $AB$
  ($\langle$det 12$\rangle$ vs $A_2$, det 3). Explicit representatives are in
  `.ultramath/smxprmwaq/m4/report.md` §2.3.

### 10.4 Stable range: every indefinite lattice splits

Nikulin (Thm 1.14.2 and Cor. 1.13.4): an even indefinite lattice with
$\operatorname{rank}\ge\ell_p(A_L\otimes\mathbb Z_p)+2$ for all $p$ is unique in its genus
and $O(L)\to\operatorname{Aut}(A_L,q_L)$ is surjective. For all three forms $\ell=2$ at a
single odd prime and $\ell_2=0$, so the hypothesis is $\operatorname{rank}\ge4$ (automatic
for indefinite $Q$-lattices, which have rank $\ge6$). Explicit split models in every
admissible signature then give a section for every indefinite lattice:

- **$H_3$** ($r-s\equiv0\bmod8$): $L_3\oplus U^{s-1}\oplus E_8^{(r-s)/8}$ (or the negative
  version).
- **$H_5$**: for $r\ge s\ge2$, $L_5\oplus U\oplus U^{s-2}\oplus E_8^{(r-s)/8}$; for
  $s>r\ge2$, $L_5\oplus U\oplus U^{r-2}\oplus E_8(-1)^{(s-r)/8}$; for the corner signatures
  $(1+8k,1)$ and $(1,1+8k)$ ($k\ge1$) use $A_4\oplus A_4\oplus U\cong L_5\oplus E_8$
  (rank 10, signature $(9,1)$, $\det-25$, discriminant form $H_5$ via
  $2(x^2+y^2)/5\cong xy/5$, $(X,Y)=(u+2v,2u+v)$), its $E_8^{k-1}$-stabilisations, and their
  negatives. $A_4\oplus A_4\oplus U$ splits with
  $d=\left(\begin{smallmatrix}0&-I_4\\I_4&0\end{smallmatrix}\right)$,
  $s=\operatorname{diag}(I_4,-I_4)$ acting trivially on $U$ (dihedral of order 8, faithful
  on the discriminant); hence $L_5\oplus E_8$ and $L_5\oplus E_8(-1)$ split.
  $L_5\oplus U$ splits explicitly with
  $D=\left(\begin{smallmatrix}2&0&0&-1\\0&-2&-1&0\\-5&0&0&2\\0&-5&-2&0\end{smallmatrix}\right)$,
  $S=\operatorname{diag}(\text{swap on }\mathbb Z^2,\, I_2)$ (or with
  $J=\left(\begin{smallmatrix}2&0&0&1\\0&-2&1&0\\0&-5&2&0\\-5&0&0&-2\end{smallmatrix}\right)$,
  $B=\operatorname{diag}(\text{swap},-I_2)$): $D^4=S^2=I$, $SDS=D^{-1}$, and the induced
  actions $\operatorname{diag}(3,2)$ and the swap generate $D_8$.
- **$Q$** ($r-s\equiv4\bmod8$): $A_2^2\oplus U^s\oplus E_8^{(r-s-4)/8}$ if $r-s\ge4$;
  $-A_2^2\oplus U^r\oplus E_8(-1)^{-(r-s-4)/8-1}$ if $r-s\le-4$.

By Nikulin uniqueness, every other lattice in the same signature and genus is isometric to
one of these, and splitting is an isometry invariant. Hence **every indefinite even lattice
with discriminant form $H_3$, $H_5$ (rank $\ge4$) or $Q$ splits**; the sole indefinite
exception among these forms is $L_5=5U$ (rank 2, not surjective).

### 10.5 Stabilisation and conjugacy

- **$Q$, $+E_8$:** $O(A_2^2\oplus E_8)=O(A_2^2)\times W(E_8)$, so sections are pairs
  $(s_1,\varphi)$ with $s_1$ a section for $A_2^2$ and
  $\varphi\in\operatorname{Hom}(D_8,W(E_8))$. Exact Sage/GAP computation:
  $|\operatorname{Hom}(D_8,W(E_8))|=2\,805\,332\,224$ in $678$ $W(E_8)$-classes (327 from
  elements of order $\le2$, 351 from order-4 classes). Hence
  $|{\rm sections}|=60\cdot2\,805\,332\,224=168\,319\,933\,440$ and
  $4\cdot678=2712$ classes; the same for $(-A_2)^2\oplus E_8(-1)$.
- **$H_3$:** $L_3$ has 1 class; $L_3\oplus U$ has $\ge10$ (distinct trace profiles of block
  sections with $\varphi\in\operatorname{Hom}(V_4,O(U))$), $L_3\oplus E_8$ and
  $L_3\oplus E_8(-1)$ at least 7.
- **$H_5$:** $L_5\oplus U$ has three explicit sections with distinct trace profiles
  (types A, B, C in m4's report), so $\ge3$ classes; $L_5\oplus E_8$ and
  $L_5\oplus E_8(-1)\ge2$; all $L_5\oplus U^k$ and $L_5\oplus U\oplus E_8\ge3$.
- **$Q$, $+U$:** $A_2^2\oplus U$ (and $+U^k$) has $\ge29$ classes (29 distinct labeled trace
  profiles from the 4 classes of $A_2^2$ and the 16 characters in
  $\operatorname{Hom}(D_8,V_4)$); $A_2^2\oplus E_8(-1)\ge7$.
- In every case the $Q$-action on $H^1(Q,O_\#(L))$ is trivial (computed for the finite
  models), so $O(L)$-conjugacy and $N$-conjugacy coincide; for non-abelian $N$ the correct
  object is the pointed set $H^1(Q,N)\cong$ sections$/N$, not $|Z^1|/|B^1|$.

### 10.6 Mechanism and structural remarks

- **No Aut-invariant Lagrangian** for $H_p$: the two coordinate axes are the only
  Lagrangians and the swap exchanges them. For $Q$ there is no nonzero isotropic subgroup
  at all. This rules out the naive induction through a canonical overlattice but is not by
  itself an obstruction to splitting: $H_3$ splits at rank 2 and $Q$ splits at rank 4.
- **Why $L_5$ fails:** in $L_p=pU$ the only primitive isotropic vectors lie on the two
  coordinate axes, forcing $O(L_p)=\{\pm I,\pm\mathrm{swap}\}$. Only scalar automorphisms
  $\operatorname{diag}(a,a^{-1})$ with $a=\pm1$ lift; for $p=3$ that exhausts
  $\mathbb F_3^\times$ (so $L_3$ splits uniquely), for $p=5$ the elements
  $\operatorname{diag}(2,3),\operatorname{diag}(3,2)$ are missed. Adding $U$ introduces
  enough isotropic directions for the mixing matrix $D$ (reduction $\operatorname{diag}(3,2)$).
- **Conjugacy is never unique in the stable range:** $L_3$: 1 class; $A_2\oplus A_2$: 4
  classes; $A_2\oplus A_2\oplus E_8$: 2712; infinite lattices have growing lower bounds
  ($H_3\oplus U\ge10$, $L_5\oplus U\ge3$, $A_2^2\oplus U\ge29$). Thus splitting holds for
  every indefinite lattice, but the section is not canonical and the class count is not an
  invariant of the discriminant form.
- **Definite versus indefinite:** Nikulin's theorem covers the indefinite stable range; the
  definite lattices $A_2\oplus A_2$ (and its $E_8$-stabilisations) split explicitly. The
  known definite failures for other forms ($D_{12}$, $-E_7\oplus\langle-6\rangle$) show
  that surjectivity can fail outside the indefinite range.

### 10.7 Files and reproduction

- `.ultramath/smxprmwaq/m4/report.md` with `finite_forms.py`, `a2a2_sections.py`,
  `a2a2_invariants.py`, `verify_h5_sections.py`, `a4a4_section.py`,
  `e8_d8_count.py`, `e8_d8_count.out`, `stabilization_bounds.py`, `build_l5_e8_iso.py`
  (accepted, d3).
- `.ultramath/smxprmwaq/m1/report.md` with `verify_d2.py`, `verify_d2.out`
  (accepted, d2): Nikulin hypothesis check, general signature covering, splitting matrices
  $D,S$ for $L_5\oplus U$ and $d,s$ for $A_4^2\oplus U$.
- **Swarm `smxprmwaq` closed** (solved, 2 accepted: m4, m1). The other six members
  (m2, m3, m5, m6, m7, m8) ended without submitting, so no further results beyond
  §§10.1–10.6 were added. Open items from this round: exact conjugacy counts for the
  infinite groups $L_3\oplus U$, $L_5\oplus U$, $A_2^2\oplus U$, $L_5\oplus E_8$, ...;
  and Q1 for arbitrary $(A,q)$ beyond these three forms.

```
cd .ultramath/smxprmwaq/m4 && python3 finite_forms.py && python3 a2a2_sections.py && python3 verify_h5_sections.py && python3 stabilization_bounds.py && sage e8_d8_count.py
cd .ultramath/smxprmwaq/m1 && python3 verify_d2.py
```

## 11. Addendum: Q3 — the 2-adic Hermitian/Brown lift

Swarm `smxpsqsdi` (8 members, model `deepseek/deepseek-v4.1-flash`, 100 steps/member, 360
min) tested Q3: does every finite quadratic module $(A,q)$ lift to a Hermitian lattice over
$R=\mathbb Z_2[i]$ (involution $i\mapsto -i$) or over $\mathbb Z/4$ with Brown invariant
$c(A,q)\in\mathbb Z/8$? Accepted reports: **m1** (d6), **m6** (d1) and **m3** (d2), all in
the trace reading (§11.2, §11.6). **m5** (d7, even reading) was rejected once for a false
structure theorem (§11.4) and its revision was still running when this section was written.
m2 ended without submitting. m4, m5 (run 2), m8 ended without submitting their reports
(their drafts are on disk but unaccepted; see §11.7); m7 was still running. All computations below were rerun or
independently reproduced by the coordinator (exact 2-adic SNF, Gauss sums, random Hermitian
matrices, block checks).

### 11.1 The question and the three readings

Let $R=\mathbb Z_2[i]$, $K=\mathbb Q_2(i)$, $\pi=1+i$, $\sigma(i)=-i$, so
$\operatorname{Tr}(a+bi)=2a$, the different is $(2)=\pi^2 R$ and
$D^{-1}=\tfrac12R$. A Hermitian lattice is a free $R$-module $M\cong R^n$ with an integral
non-degenerate Hermitian form $h$ (Gram matrix $H=H^*=\bar H^T$).

- **Literal (h-dual) reading:** $M^*=\{x\in M\otimes K:h(x,M)\subseteq R\}$ and
  $q(x)=h(x,x)\bmod R$ on $M^*/M$. This is **degenerate**: the polar form
  $\operatorname{Tr}h(x,y)$ has radical $A[2]$ (or: $x\in\operatorname{rad}\iff 2x\in M$),
  and e.g. for $H=(2)$ the polar form vanishes identically on $A\cong(\mathbb Z/2)^2$ and the
  Gauss sum is $0$. So the literal reading has no non-degenerate instances (unimodular
  lattices give $A=0$). Both accepted reports prove this.
- **Trace (inverse-different) reading:** $M^\vee=\{x:\operatorname{Tr}h(x,M)\subseteq\mathbb Z_2\}=\tfrac12 M^*$
  and $q(x)=h(x,x)\bmod\mathbb Z_2$ on $A=M^\vee/M$; $(M,\operatorname{Tr}h)$ is an even
  $\mathbb Z_2$-lattice and $q$ is its discriminant form. This is the reading of m1 and m6
  (§11.2), and of Milgram's formula.
- **Even reading:** for Hermitian lattices with even diagonal ($h(x,x)\in2\mathbb Z_2$ for all
  $x$), $q(x)=h(x,x)/2\bmod\mathbb Z_2$ on $M^*/M$ (the discriminant form of the even
  $\mathbb Z_2$-lattice $(M,\operatorname{Re}h)$). This is the reading of m5's draft (§11.3).

In **every** reading the answer to Q3 is **NO**: no reading realises all finite quadratic
modules with their $c(A,q)$.

### 11.2 Trace reading (m1, m6 accepted): the exact image

**Block theorem (Jacobowitz 1962, ramified dyadic case; quoted via Brandhorst–Hofmann
arXiv:2104.12529, Thm 5.1/Cor 5.2).** Every integral Hermitian $\mathbb Z_2[i]$-lattice is
an orthogonal sum of copies of ($n\ge1$, $u\in\{1,3\}$, $\pi=1+i$)
$$\langle 2^{n-1}u\rangle,\qquad 2^{n-1}\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
2^{n-1}\begin{pmatrix}0&\pi\\\bar\pi&0\end{pmatrix},\qquad
2^{n-1}\begin{pmatrix}2&\pi\\\bar\pi&2\end{pmatrix}.$$

**Trace discriminants and Brown invariants** (all verified by exact computation for
$n\le3$ and by random sampling):

| Hermitian block | discriminant form $A=M^\vee/M$ | $c$ |
|---|---|---:|
| $\langle 2^{n-1}u\rangle$ | $C_n(u)^{\oplus2}$ | $2u\in\{2,6\}$ |
| $2^{n-1}H_{\rm hyp}$ | $E_n^{\oplus2}$ | $0$ |
| $2^{n-1}\binom{0\ \pi}{\bar\pi\ 0}$ | $E_{n+1}\oplus E_n$ | $0$ |
| $2^{n-1}\binom{2\ \pi}{\bar\pi\ 2}$ | $F_{n+1}\oplus F_n$ | $4$ |

Hence (m1 Thm 3.2, m6 Cor. 2.2):

- **Exact image:** a finite $2$-primary quadratic module is the trace discriminant form of a
  Hermitian $\mathbb Z_2[i]$-lattice iff it is a sum of copies of
  $$C_n(1)^{\oplus2},\quad C_n(3)^{\oplus2},\quad E_n^{\oplus2},\quad E_n\oplus E_{n+1},\quad
  F_n\oplus F_{n+1}\qquad(n\ge1).$$
- **Universal obstructions:** $|A|=4^n|\det H|_2^{-2}=2^{2n+2v_2\det H}$ is a square;
  $A\cong B_0\oplus B_0$ (all cyclic multiplicities even); $c(A,q)\in2\mathbb Z/8$ is
  **even**, in fact $c=2\sum_i\eta(u_i)\bmod8$ where $u_i$ are the $K$-diagonal entries of
  $h$ and $\eta(u)\in\{\pm1\}$ is the unit part mod 4. (So $c\equiv
  2n+4[\text{unit part of }\det H\equiv3\bmod4]\pmod8$.)
- **Non-liftable in the trace reading:** $C_1(1)$ ($c=1$), $C_1(3)$ ($7$), $C_2(3)$ ($3$),
  $E_1$ ($0$), $F_1$ ($4$), $C_1(1)\oplus C_1(3)$, cyclic $\mathbb Z/2^r$, cyclic
  $\mathbb Z/3$, the order-12 class. At order $4$ exactly $2$ of the $9$ classes lift
  ($C_1(1)^{\oplus2}$, $C_1(3)^{\oplus2}$); at order $16$ exactly $5$ of $30$ lift
  ($C_2(1)^2$, $C_2(3)^2$, $E_1^2$, $C_1(1)^4\cong C_1(3)^4$, $C_1(1)^2\oplus C_1(3)^2$).
  All four even values $0,2,4,6$ occur.
- **Witt group:** $W^\sigma(\mathbb Q_2(i))\cong\mathbb Z/4$ (generated by
  $[\langle1\rangle]$, with $[\langle3\rangle]=-[\langle1\rangle]$), the Brown invariant of
  the trace discriminant is $\beta=2[M]_K$ and gives an isomorphism
  $W^\sigma(K)\to2\mathbb Z/8\cong\mathbb Z/4$; the image of $\beta$ over all Hermitian
  lattices is exactly the four even residues. The integral Witt group carries a large
  Brown kernel (e.g. $\langle1\rangle\oplus\langle3\rangle$ has $\beta=0$).
- **Odd-primary and global:** the anisotropic $(\mathbb Z/3)^2$ form ($c=4$) **does** lift
  over $\mathbb Z_3[i]$ via $\langle3\rangle$; but no cyclic $\mathbb Z/3$ (or $\mathbb Z/p^k$)
  can occur over $\mathbb Z_p[i]$ (orders are squares), so the $3$-part of the order-12 class
  obstructs; a global $\mathbb Z[i]$-lattice has $|A|=4^n(\det H)^2$ with non-trivial
  $2$-primary part for $n\ge1$, so no global Hermitian lattice has purely odd-order or
  order-12 discriminant form.
- **$\mathbb Z/4$:** a free $\mathbb Z/4$-module with a non-degenerate Hermitian form
  (identity involution, $x\mapsto-x$, or conjugation on $\mathbb Z[i]/4$) has $M^*=M$, so
  the discriminant form is trivial; Brown's $\mathbb Z/4$-valued quadratic forms cover
  exactly the exponent-$2$ groups; free quadratic $\mathbb Z/4$-modules give only
  $(\mathbb Z/4)^n$ with denominator $4$. No reading of "Hermitian lattice over $\mathbb Z/4$"
  realises all finite quadratic modules.

### 11.3 Even reading (m5's draft; coordinator-verified core)

For Hermitian lattices with even diagonal, $q(x)=h(x,x)/2\bmod\mathbb Z_2$ on
$M^*/M$ is a non-degenerate finite quadratic module (the discriminant form of
$(M,\operatorname{Re}h)$, polar form $\operatorname{Re}h$). Coordinator checks (22 random
even Hermitian matrices, ranks 1–3, exact 2-adic SNF):

- $|A|=4^{v_2(\det H)}$ is a square, and $c(A,q)$ is **even**:
  $c\equiv2n+4[\text{unit part of }\det(h/2)\equiv3\bmod4]\pmod8$.
- At $|A|=4$ the forms that occur include $E_1$ (e.g. $H=\begin{pmatrix}2&1+i\\1-i&4\end{pmatrix}$,
  $q$-values $\{0,0,0,\tfrac12\}$, $c=0$) and $F_1$
  ($H=\begin{pmatrix}-2&1+i\\1-i&-2\end{pmatrix}$, values $\{0,\tfrac12,\tfrac12,\tfrac12\}$,
  $c=4$), as well as $C_1(1)^2$ ($H=(2)$) and $C_1(3)^2$ ($H=(6)$); a random search finds 6
  distinct order-4 forms and at least 9 forms at order 16. So in the even reading $E_1$ and
  $F_1$ **do** lift (unlike the trace reading), but the obstruction $|A|=4^k$ and the parity
  of $c$ still rule out e.g. $C_1(1)$, $C_1(3)$, $C_2(3)$ and the order-12 class.
- Common error to avoid: an even Hermitian matrix (all $h(x,x)\in2\mathbb Z_2$) need **not**
  have all entries even; "even = $2H_1$ with $H_1$ integral" is false, and the
  order-$4$/order-$16$ classification must be done with general even matrices.

### 11.4 Status of m5

m5's draft claimed Q3 is NO (correct) with (O1) $|A|=4^k$ and (O2) $c$ even (correct in the
even reading), but used the false structure theorem "every integral Hermitian lattice is
$U\perp 2H_1$ with $H_1$ integral" to conclude that at $|A|=4$ only $C_1(1)^2$ and
$C_1(3)^2$ occur and that $E_1,F_1$ do not lift. That is wrong in the even reading (explicit
matrices above); §2.3 and the $|A|=4$ and $|A|=16$ tables of that draft are to be corrected.
The report was rejected once with this reason; its revision was still running when this
section was written and is not included.

### 11.5 Files and reproduction

- `.ultramath/smxpsqsdi/m1/report.md`, `scripts/` (`hermlib.py`, `verify_test_cases.py`,
  `verify_blocks.py`, `compute_blocks.py`, `identify3.py`, `isometry_check.py`,
  `random_check.py`), `refs/2104.txt` — trace reading, block theorem, exact image (accepted,
  d6).
- `.ultramath/smxpsqsdi/m6/report.md`, `verify_q3.py`, `verification.txt` — trace reading,
  block theorem, small cases, Witt group, $\mathbb Z/4$ (accepted, d1).
- `.ultramath/smxpsqsdi/m5/report.md` — even reading draft, rejected (see §11.4);
  coordinator's independent checks in the transcript (not a member file).

### 11.6 m3 (d2): $\mathbb Z/4$ readings and additional checks

m3's accepted report (§10, files below) agrees with §11.2–§11.4 and adds:

- **$R=\mathbb Z/4$, identity involution (= symmetric bilinear forms).** For
  $M=(\mathbb Z/4)^n$ with symmetric $H$, $\det H$ odd, $Q(x)=x^{\mathsf T}Hx\bmod4$
  factors through $V=M/2M\cong\mathbb F_2^n$ and is a Brown nonsingular
  $\mathbb Z/4$-valued quadratic form; its Brown invariant (defined by
  $\sum_{v\in V}i^{Q(v)}=\sqrt{2^{\dim V}}\,e^{2\pi i\beta/8}$, equivalently
  $\sum_{x\in M}e^{2\pi iQ(x)/4}=|M|^{3/4}e^{2\pi i\beta/8}$) equals $c(A,q)$ for the
  exponent-$2$ finite quadratic module $A=V$, $q=Q/4$. So over $\mathbb Z/4$ (identity)
  **all exponent-$2$ modules lift** (in particular $C_1(1),C_1(3),E_1,F_1,C_1(1)^2,
  C_1(3)^2,C_1(1)\oplus C_1(3)$), all eight values of $\beta$ occur, and modules with an
  element of order $\ge4$ or odd order do not lift. Exhaustive counts of nonsingular
  $Q$ on $\mathbb F_2^m$: $m=1$: $2$ forms with $\beta\in\{1,7\}$; $m=2$: $16$ forms,
  distribution $0{:}9,2{:}3,4{:}1,6{:}3$; $m=3$: $224$ forms, distribution
  $1{:}84,7{:}84,3{:}28,5{:}28$ — matching $c$ in every case.
- **$R=\mathbb Z[i]/4$ with conjugation.** Unimodular Hermitian forms give Brown forms
  on $V=M/2M\cong\mathbb F_2^{2n}$ with $\beta\in2\mathbb Z/8$ and
  $\beta\equiv2n\pmod4$: rank 1 gives $\{2,6\}$ ($H=(1)\mapsto2$, $H=(3)\mapsto6$),
  rank 2 gives $\{0,4\}$ (hyperbolic plane $\mapsto0$, $I_2\mapsto4$). Non-unimodular
  regular forms ($\det H\equiv2\bmod4$) have $A\cong(\mathbb Z/2)^2$ with zero polar
  form (degenerate).
- **Involution $x\mapsto-x$ on $\mathbb Z/4$** is not a ring involution; Hermitian forms
  are skew-symmetric, $q$ is additive with zero polar form, no Brown invariant.
- **Odd primes / global.** For $p$ odd and for $\mathbb Z[i]$, $|A|$ is a square; the
  anisotropic $(\mathbb Z/3)^2$ form lifts over $\mathbb Z_3[i]$ and over $\mathbb Z[i]$
  by $H=(3)$ with $c=4$; the cyclic $\mathbb Z/3$ and the order-12 class fail; over the
  unramified $\mathbb Z_2[\omega]$, $H=(2)$ gives $F_1$ ($c=4$) while $E_1$ does not
  occur at rank 1.
- **Witt groups:** $W^\sigma(\mathbb Q_2(i))\cong\mathbb Z/4$ generated by
  $[\langle1\rangle]$, trace Brown invariant $2s$ an isomorphism onto $2\mathbb Z/8$;
  $W^\sigma(\mathbb Q_2(\omega))\cong(\mathbb Z/2)^2$; Brown's $\mathbb Z/4$-valued
  forms have Witt group $\mathbb Z/8$ (the only genuine $\mathbb Z/8$ signature, and it
  covers only exponent-2 modules).
- **Integral vs rational classification:** over $\mathbb Z_2[i]$ the integral
  classification is finer than the rational one (e.g. $\operatorname{diag}(1,1)$,
  $\operatorname{diag}(1,3)$ and the hyperbolic plane are pairwise non-isometric, with
  norm ideals $2\mathbb Z_2$ or $\mathbb Z_2$); the trace invariant $2s$ sees only the
  rational Witt class.

Files: `.ultramath/smxpsqsdi/m3/report.md` with `fqm.py`, `z2i.py`, `trace_form.py`,
`mod4.py`, `herm_generic.py`, `verify_claims.py`, `z4_correspondence.py`,
`blocks_check.py`, `literature_notes.md` (accepted, d2).

### 11.7 Status of the remaining members (not submitted)

- **m4 (d4)** and **m8 (d3)** wrote reports to disk but their runs ended without
  submitting them (state abandoned, no verdict). Their scripts were rerun by the
  coordinator and pass; their content agrees with the accepted trace-reading results and is
  *not* part of the accepted record.
  - m4's draft adds an odd-primary classification: for $p\equiv3\pmod4$, every Hermitian
    $\mathbb Z_p[i]$-lattice is isometric to $\operatorname{diag}(p^{a_1},\dots,p^{a_n})$,
    with discriminant form $\bigoplus_j(O(p,a_j,1)\oplus O(p,a_j,1))$ and
    $c\equiv4\,\#\{j:a_j\ \text{odd}\}\pmod8\in\{0,4\}$ (so the anisotropic
    $(\mathbb Z/3)^2$ lifts, the hyperbolic $H_3=O(3,1,1)\oplus O(3,1,2)$ and cyclic
    $O(p,k,u)$ do not); for $p\equiv1\pmod4$ every Hermitian $\mathbb Z_p[i]$-lattice is
    hyperbolic with discriminant form $\bigoplus_j H_{p,a_j}$, $c=0$. It also records
    $W^\sigma(\mathbb Q_p(i))\cong(\mathbb Z/2)^2$ for $p\equiv3\ (4)$ and $0$ for
    $p\equiv1\ (4)$, and the global assembly over $\mathbb Z[i]$.
  - m8's draft recovers the same Jacobowitz block image, the order-4/order-16 census
    (2 of 9 and 5 of 30), the $\mathbb Z/4$ Brown correspondence, plus a surgery
    interpretation (every finite quadratic module is a spin linking form of a spin
    3-manifold; $c(A,q)=\pm\sigma(W)\bmod8$; Guillou–Marin mod 16) and a lift of the
    order-12 class over the mixed ring $\mathbb Z_2[i]\times\mathbb Z_3$ (with $c=0$).
    Caveat: its statement that conjugation on $\mathbb Z[i]/4$ gives "no $\mathbb Z/4$-valued
    Brown invariant" conflicts with the accepted m3 report (where rank-1 $H=(1),(3)$ give
    $\beta=2,6$ via $\sum_{x\in M}e^{2\pi i x^*Hx/4}=|M|^{3/4}e^{2\pi i\beta/8}$); the
    accepted m3 computation is the correct one.
- **m5 (d7, run 2)** ended without resubmitting its corrected report; its rejection (§11.4)
  stands.
- **m7 (d8, mass formula)** submitted a report (same trace-dual reading: literal form degenerate,
  $|A_T|=4^{n+v_2\det H}$, compatible complex structure $J^2=-1$, $R$-module types
  $g_i\ge2$ with odd $g_i$ paired, census $2/9$ at order 4 and $5/30$ at order 16, orders
  $\le16$) and was rejected once for two factual errors: its order-16 census table omits the
  group $[4,2,2]=\mathbb Z/4\times\mathbb Z/2\times\mathbb Z/2$ (8 classes, all odd $c$;
  so order 16 has 30 classes not 22, cumulative 54 not 46), and its claim
  $|O(H)|=|\{u\in R^\times:N(u)=1\}|=4$ for rank-1 lattices is false (the norm-one group is
  infinite: $-15\equiv1\pmod8$ is a square in $\mathbb Z_2$, so $u=a+4i$ has $N(u)=1$). Its
  run 2 edited the report at 08:01 UTC to fix both points — the census table now includes
  $[4,2,2]$ (8 classes, $c$-distribution $1^2,3^2,5^2,7^2$, no compatible $J$), giving 30
  classes at order 16 and 54 through order 16, and the rank-1 paragraph now states that the
  norm-one torus is infinite — and its `verify_report.py` (updated to check the $[4,2,2]$
  distribution and absence of a compatible $J$) passes. But the run ended **without
  resubmitting**, so no verdict was issued and nothing from m7 is in the accepted record
  (accepted: m1, m6, m3). The swarm `smxpsqsdi` is closed with those three accepted reports.

Files (unaccepted drafts): `.ultramath/smxpsqsdi/m4/report.md` with `verify_odd.py`,
`verify_global.py`, `verify_2adic.py`, `verify_even_reading.py`; `.ultramath/smxpsqsdi/m8/report.md`
with `verify_blocks.py`, `verify_brown_formula.py`, `verify_z4.py`, `verify_odd.py`,
`order16_census.py`.

## 12. Addendum: Q2, Q5 and the Witt-group structure (swarm `smxpui859`)

Swarm `smxpui859` (8 members, model `deepseek/deepseek-v4.1-flash`, 100 steps/member,
360 min) addressed the remaining subquestions Q2, Q4 and Q5. Accepted reports: **m3**
(Q2, direction d3), **m7** (Q5, direction d2) and **m1** (tensor/Witt direction d7).
The direct Q4 computation (m8), m6 (Lean certification), m2 (literature) and m4
(canonicality of minimal-rank block lattices) ended without submitting; m5 left an
unsubmitted draft on reality/chirality. Q4 was not settled here; it is answered in §13.
All quoted
computations were rerun or independently reproduced by the coordinator; the correction
to `reality.tex` `prop:wittmetric` recorded in §12.1 is applied in
`results/tex/reality.tex` (Proposition `prop:wittmetric` and Remark `rem:wittmetric2`).

### 12.1 Q5 (m7): anti-isometry extension, failure of Witt cancellation, minimal order 128

**Criterion (Theorem 1).** Let $B\le A$ be non-degenerate for the polar form, so
$A=B\oplus C$ orthogonally with $C=B^\perp$. For an anti-isometry $\varphi$ of $B$:
the following are equivalent: (i) $\varphi$ extends to an anti-isometry of $A$;
(ii) $C$ is real; (iii) every anti-isometry of $B$ extends. Thus extension is
independent of $\varphi$, and if $B$ and $A$ are real it holds iff $C$ is real. If
$B$ is non-degenerate and characteristic in $A$ and $A$ is real, then $C$ is real and
every anti-isometry of $B$ extends (no failure in the characteristic case). The
criterion is prime-by-prime on Sylow components.

**Failure of `reality.tex` `prop:wittmetric` (Theorem 2).** The isometry-monoid
cancellation and isometry-extension assertions of `reality.tex` ll. 1528–1542 are
false for $2$-primary groups. Put
\[
B_2=C_1(1)\oplus C_2(7)\cong(\mathbb Z/2\times\mathbb Z/4,\ x^2/4+7y^2/8),
\]
\[
C=C_1(1)\oplus C_3(3)\cong(\mathbb Z/2\times\mathbb Z/8,\ x^2/4+3y^2/16),
\qquad C'=C_1(3)\oplus C_3(1)\cong -C .
\]
Then $B_2$ is real; $C$ is chiral (witness: $N_C(3/16)=2$ and $N_C(13/16)=0$) and
metabolic with $c(C)=0$; and $B_2\oplus C\cong B_2\oplus C'$ (explicitly, in block
coordinates $(2,4,2,8)$, the map sending the four generators to
$(0,2,1,0)$, $(0,1,1,2)$, $(1,0,0,0)$, $(0,1,1,3)$ is an isometry). Hence
Witt cancellation $B_2\oplus C\cong B_2\oplus C'$ fails while $C\not\cong C'$. In the
ambient group $B_2\oplus C$ the subgroup $B_2$ and its image under this isometry are
isometric non-degenerate subgroups with non-isometric orthogonal complements $C$ and
$C'\cong -C$, so the isometry $B_2\to B'$ does not extend. The `prop:antiext` example
of `reality.tex` is one of these pairs (with $A_-\cong B_2\oplus C$).

**Minimal order and classification (Theorem 3).** The minimal order of a failure
$(A,B)$ with $B\le A$ non-degenerate real, $A$ real and $B^\perp$ chiral is **128**.
At order $128$ there are exactly four ordered isometry types:
\[
B\in\{B_1=C_1(1)\oplus C_2(3),\ B_2=C_1(1)\oplus C_2(7)\},\qquad
C\in\{C_1(1)\oplus C_3(3),\ C_1(3)\oplus C_3(1)\}.
\]
They give two ambient classes
\[
A_+=C_1(1)^2\oplus C_2(1)\oplus C_3(1)\quad(c=4),\qquad
A_-=C_1(1)^2\oplus C_2(5)\oplus C_3(1)\quad(c=0).
\]
All four failures have $c(C)=0$ with $C$ metabolic; the $c=0$ vs $c=4$ dichotomy does
not detect the obstruction, and the same ambient class admits both extendable and
non-extendable real subgroups. (The exhaustive search covers all $351$ $2$-primary
isometry classes of order $\le128$; there are no value-distribution collisions, and
the lower bound is also proved by a hand argument reducing to order $16$.)

**Lagrangians (Theorems 5.1--5.3).** For an isotropic Lagrangian $L\le A$ and a
set-theoretic section $s:L^*\to A$ with cocycle $c:L^*\times L^*\to L$ and
$Q(f)=q(s(f))$, an automorphism $\varphi\in\operatorname{Aut}(L)$ extends to an
anti-isometry of $A$ iff there is $t:L^*\to L$ satisfying
\[
t(f+g)+\varphi(c(f,g))=t(f)+t(g)+c(\bar\sigma f,\bar\sigma g),\qquad
Q(\bar\sigma f)+\bar\sigma(f)(t(f))=-Q(f),
\]
where $\bar\sigma=-\varphi^{-*}$. For cyclic odd groups
$A=(\mathbb Z/m^2,ux^2/m^2)$ the criterion is $a^2\equiv-1\pmod m$; the identity
extends iff $m=1$, recovering `rem:lagherm`. The minimal order of a Lagrangian
failure among real $A$ is **16**: already for the characteristic Lagrangian
$L_0=2A\cong(\mathbb Z/2)^2$ of $E_2=((\mathbb Z/4)^2,xy/4)$, where
$|\operatorname{Aut}(E_2)|=96$, $|\operatorname{Anti}(E_2)|=4$, and the restrictions
to $L_0$ form only a subgroup of order $2$ of $\operatorname{Aut}(L_0)\cong S_3$;
there is also a non-characteristic order-$16$ example on $(\mathbb Z/2)^4$,
$q=(x_1^2+x_2^2+3x_3^2+3x_4^2)/4$.

**Lattice translation (Theorem 6.1).** In the indefinite stable range (Nikulin
uniqueness/surjectivity) an anti-isometry of $A=\operatorname{disc}(L)$ lifts to an
isometry $L\to-L$ iff $\operatorname{sig}(L)$ is balanced ($p=q$), which forces
$c(A)=0$; if $c(A)=4$, no even lattice with discriminant form $A$ admits an
anti-isometry. A non-degenerate splitting $A=B\oplus C$ lifts in high rank to an
orthogonal lattice splitting $L\cong L_B\oplus L_C$, and lifting to summand-level
anti-isometries requires $c(B)=c(C)=0$ with balanced signatures. Even overlattices
implement isotropic condensation $K^\perp/K$; they do not model non-degenerate
splittings (the preimage of a non-degenerate $B$ is not even).

**Files.** `.ultramath/smxpui859/m7/report.md`; certificates
`q5_cert_small.py`, `q5_search128.py`, `q5_lagr_min.py` (outputs in the same
directory; all assertions pass; the order-$128$ search takes about $103$ s).

### 12.2 Q2 (m3): Kawauchi–Kojima graded realisation

**Definition and identification with KK.** For a finite metric group $(A,q)$ and
$k\ge0$ define $\sigma_k(A,q)\in\mathbb Z/8\cup\{\infty\}$ as the phase of the higher
Gauss sum $\tau_{2^k}(q)=\sum_{a\in A}e^{2\pi i\,2^k q(a)}$:
$\sigma_k=\infty$ if $\tau_{2^k}(q)=0$, and
$\tau_{2^k}(q)=|\tau_{2^k}(q)|\,e^{2\pi i\sigma_k/8}$ otherwise; thus
$\sigma_0=c(A,q)$. For $2$-primary $A$, $\sigma_k$ equals the Kawauchi–Kojima
invariant $a_k(b)$ of the polar bilinear linking $b$ (KK Definition 2.1/Theorem 4.1;
Geiko–Moore eq. (4.7)); the characteristic element lives in
$V_k=A[2^k]/(A[2^{k-1}]+2A)$ of dimension $\#\{\text{cyclic summands of order }2^k\}$,
and $\sigma_k$ is independent of the quadratic refinement of $b$ for $k\ge1$.

**Quotient forms (Theorem 1.4).** $\tau_{2^k}(q)\ne0$ iff $2^kq$ vanishes on
$A[2^k]$. In that case $\widetilde q_k(\bar x):=2^kq(x)$ is a well-defined
non-degenerate finite quadratic form on $\widetilde A_k=A/A[2^k]$, functorial under
isometries and anti-isometries and monoidal on the submonoid where $\tau_{2^k}\ne0$,
with
\[
\tau_{2^k}(q)=|A[2^k]|\,\tau(\widetilde q_k),\qquad c(\widetilde A_k,\widetilde q_k)=\sigma_k(A,q).
\]
Hence every finite $\sigma_k$ is realised by an even positive definite lattice of
rank $\equiv\sigma_k\pmod8$ (Milgram–Wall–Nikulin–Zhu), unique in Wall's stable
category; this is the strongest levelwise "graded" statement.

**Block formulas.** With the Wall–Durfee blocks of §3.1,
\[
\sigma_k(C_r(t))=\begin{cases}
t+4(r-k)\varepsilon(t)\pmod8,&1\le k<r,\\
\infty,&k=r,\\
0,&k>r,
\end{cases}\qquad
\sigma_0(C_r(t))=t+4r\varepsilon(t),
\]
$\sigma_k(E_r)=0$ ($k\ge1$), $\sigma_0(E_r)=0$,
$\sigma_k(F_r)=4$ if $k<r$ and $r-k$ odd, $0$ otherwise,
$\sigma_0(F_r)=4r\pmod8$, and for $O(p,k,u)$ (with $j\ge0$ the level)
$\sigma_j(O(p,k,u))=0$ if $k$ is even; if $k$ is odd and $p\equiv1\pmod4$ it is $0$
or $4$ according as $(u2^j/p)=1$ or $-1$; if $k$ is odd and $p\equiv3\pmod4$ it is
$2(u2^j/p)\pmod8$. All $426$ block checks against exact cyclotomic sums pass.

**Obstructions to a natural graded family.**
- *Infinite values.* $C_k(1)$ has $\sigma_k=\infty$ while $E_k$ has $\sigma_k=0$; no
  integer signature represents $\infty$ distinctly from $0$.
- *Condensation fails for $k\ge1$.* At order $4$, $A=C_1(1)\oplus C_1(3)$ with
  Lagrangian $K=\langle(1,1)\rangle$ condenses to $0$, with $\sigma_1(A)=\infty$ and
  $\sigma_1(0)=0$. At order $8$, $A=C_3(1)$ with $K=\langle4\rangle$ condenses to
  $Q\cong C_1(1)$, with finite mismatch $\sigma_2(A)=1\ne0=\sigma_2(Q)$. At order
  $16$, $E_2$ with $K=\langle(2,2)\rangle$ condenses to a form with
  $\sigma_1=\infty$, and $F_2$ with Lagrangian $2A$ has $\sigma_1(F_2)=4\ne0$. For
  every $k\ge2$ the family $A=C_{k+1}(1)$ with $K=\langle2^k\rangle$ gives
  $Q\cong C_{k-1}(1)$ and $\sigma_k(A)=1\ne0=\sigma_k(Q)$.
- *Anti-isometry.* $F_2=((\mathbb Z/4)^2,(x^2+xy+y^2)/4)$ is real, with
  anti-involution $J=\left(\begin{smallmatrix}1&2\\2&3\end{smallmatrix}\right)\pmod4$,
  and $\sigma_1(F_2)=4$. A functorial integer signature $s\equiv4\pmod8$ compatible
  with anti-isometries would satisfy $s=-s$, hence $s=0$, a contradiction; order
  $16$ is minimal for this finite-value obstruction.
- *Additivity.* For $x=(\mathbb Z/3,x^2/3)$, $y=(\mathbb Z/3,2x^2/3)$ one has
  $x\oplus x\cong y\oplus y$ while $\sigma_1(x)=6\ne2=\sigma_1(y)$; in the
  $2$-primary case $C_3(1)$ and $C_3(5)$ on $\mathbb Z/8$ have isometric doubles
  (matrix $\left(\begin{smallmatrix}2&3\\3&6\end{smallmatrix}\right)\pmod8$) but
  $\sigma_1=1\ne5$. Hence no additive integer lift exists even at $k=1$.
- *Order-12 class.* For $A_0=\mathbb Z_2^2\times\mathbb Z_3$,
  $q=(x^2+y^2)/4+2z^2/3$,
  \[
  (\sigma_0,\sigma_1,\sigma_2,\sigma_3,\ldots)=(0,\infty,6,2,6,2,\ldots),
  \]
  with $|\tau_1|^2=12$, $|\tau_{2^k}|^2=48$ for $k\ge2$; the $2$-primary KK part
  is $(\infty,0,0,\ldots)$ and the finite quotient forms alternate between
  $O(3,1,2)$ ($c=6$, $E_6$, rank $6$) and $O(3,1,1)$ ($c=2$, $A_2$, rank $2$). This
  distinguishes the order-12 class from trivial already at $k=1$ and at every $k\ge2$,
  whereas $c=\sigma_0=0$ does not.

**Completeness.** The $|A|\le32$ $2$-primary census has $102$ classes
($1,2,9,12,30,48$ by order); group type plus $\{\sigma_k\}_{k\ge1}$ has $35$ collision
groups, all $76$ colliding pairs having isometric polar bilinear forms (a finite check
of KK Theorem 4.1), and adding $\sigma_0$ separates all $102$ classes. Whether
$(\text{group type},\sigma_0,\sigma_1,\ldots)$ is complete in general is left as a
conjecture. The power-of-two sequence alone is not complete on arbitrary finite metric
groups: $O(3,2,1)$ and $O(3,2,2)$ on $\mathbb Z/9$ are non-isometric metabolic forms
with $\sigma_k=0$ for all $k\ge0$.

**Files.** `.ultramath/smxpui859/m3/report.md`; scripts `scripts/q2lib.py`,
`compute_q2_tables.py`, `verify_q2_obstructions.py`, `verify_kk_small.py` and outputs
`outputs/tables.txt`, `obstructions.txt`, `kk_completeness.txt` (all exit $0$).

### 12.3 Witt group, Adams twists and tensor products (m1)

**No product-of-values tensor product.** Every bilinear map
$\mathbb Q/\mathbb Z\times\mathbb Q/\mathbb Z\to\mathbb Q/\mathbb Z$ is zero, so
there is no tensor product of finite metric groups (or bilinear linkings) satisfying
$b\otimes b'(a\otimes a',c\otimes c')=b(a,c)b'(a',c')$: on
$C_1(1)\otimes C_1(1)$ it would force $b''(1,1)=1/4$ on $\mathbb Z/2$, violating
bilinearity. Thus $W_{\mathrm{pt}}$ is not a Witt ring via such a product. (The
argument rules out product-of-values tensors and their immediate variants, not every
exotic monoidal structure on the groupoid; that classification is left open.)

**Bilinear Witt group and the polar forgetful map.** Let $W_{\mathrm{bil}}$ be the
Witt group of non-degenerate symmetric bilinear linkings modulo Lagrangian-metabolic
forms. With the Wall bilinear blocks $A_r(u)=(\mathbb Z/2^r,uxy/2^r)$, $E_r$, $F_r$
one proves $W_{\mathrm{bil}}(2)\cong\mathbb Z/2$, generated by $A_1$ (each other block
is metabolic, and $A_1^2$ is metabolic while $A_1$ is not). For odd $p$,
$W_{\mathrm{pt}}(p)\xrightarrow{\sim}W_{\mathrm{bil}}(p)$ (the unique refinement
$q=\frac12 b(x,x)$). Let $F:W_{\mathrm{pt}}\to W_{\mathrm{bil}}$ be the polar
forgetful map. With $u=[C_1(1)]$, $v=[C_2(1)]\in W_{\mathrm{pt}}(2)$:
\[
W_{\mathrm{pt}}(2)=\langle u,v\mid 8u=0,\ 2v=2u\rangle,\qquad
W_{\mathrm{pt}}(2)=\langle v\rangle\oplus\langle k\rangle\cong\mathbb Z/8\oplus\mathbb Z/2,
\quad k=v-u,
\]
with $c(u)=c(v)=1$, $c(k)=0$, $F_1=4u$. The map $F$ has
$\ker F=\langle v\rangle\cong\mathbb Z/8$, on which $c$ is an isomorphism, and
$F(k)=A_1\ne0$ while $c(k)=0$; hence $F$ is not proportional to $c\bmod2$, and globally
$W_{\mathrm{pt}}\cong W_{\mathrm{bil}}\oplus\mathbb Z/8$ with $F$ the projection.

**Adams operations.** For $\gcd(n,\operatorname{exp}A)=1$ let
$\psi_n(A,q)=(A,nq)$. Then
\[
\tau_n(q)=|A|^{-1/2}\sum_{x\in A}e^{2\pi i n q(x)}=\tau(nq)=e^{2\pi i c(\psi_n(A,q))/8},
\]
so the unit-index higher Gauss sums are exactly the Adams twists; on $W_{\mathrm{pt}}(2)$
(with $\varepsilon(n)=(-1)^{(n-1)/2}$),
\[
\psi_n(u)=\varepsilon(n)u,\qquad \psi_n(v)=nv,\qquad
\psi_n(k)=(n-\varepsilon(n))u+k.
\]
For $p\equiv3\pmod4$, $\psi_n$ acts on the generator $x=O(p,1,1)$ by $(n/p)$; for
$p\equiv1\pmod4$ it is the identity if $(n/p)=1$ and exchanges the two generators
$O(p,1,1),O(p,1,\theta)$ if $(n/p)=-1$. This is the unit-index part of the
Kawauchi–Kojima sequence; the $2$-power indices require the characteristic-element
quotient of §12.2.

**Tensor with an even lattice.** For an even lattice $L=(\mathbb Z^s,G)$,
$(A\otimes L,q_L)$ with $q_L(x)=\frac12x^{\mathsf T}(Q_A\otimes G)x\pmod1$ is a
metric group iff $\gcd(\det G,|A|)=1$, is additive in $A$ and $L$, and sends
metabolic lattices to metabolic forms. The lattices $U$ and $E_8$ act by zero on
$W_{\mathrm{pt}}$ (every even unimodular lattice acts by zero). The phase $c$ is not
multiplicative in the lattice variable:
$c(O(3,1,1)\otimes\langle2\rangle)=6\ne2=1\cdot c(O(3,1,1))$, and $\langle2\rangle$
and $\langle4\rangle$ have the same signature but different actions
($O(3,1,1)\otimes\langle2\rangle=O(3,1,2)$ with $c=6$, while
$O(3,1,1)\otimes\langle4\rangle=O(3,1,1)$ with $c=2$). Tensoring can create reality:
$C_1(1)\otimes A_2\cong F_1$. Also
$O(5,1,1)\otimes A_2\cong O(5,1,4)\oplus O(5,1,3)$.

**Files.** `.ultramath/smxpui859/m1/report.md`; scripts `fqm.py`, `cyc.py`,
`subgroup.py`, `verify.py` and `certificates.txt` (exit $0$).

### 12.4 Q4: answered in §13

Q4 was not settled in `smxpui859` (the designated member m8 ended without submitting);
it was settled by the follow-up swarm `smxpx42rt` and is recorded in §13.

## 13. Addendum: Q4 — $s_{\min}$, the carry 2-cocycle, and its cohomology class (swarm `smxpx42rt`)

Swarm `smxpx42rt` (8 members, model `deepseek/deepseek-v4.1-flash`, 100 steps/member,
360 min) addressed Q4. Accepted reports: **m6** (direction d7, signature-sensitive minimal
rank) and **m3** (direction d2, cohomology of the carry and exact computations). Members
m1, m4, m5, m7 and m8 ended without submitting. Member m2 submitted a report whose main
theorems and computations agree with the accepted record but which was rejected once for
a false cohomology passage (it identified $H^2(M,\mathbb Z)$ with $H^2(M^{\mathrm{gp}},\mathbb Z)$
and spoke of torsion in the group completion, which is torsion-free); it did not
resubmit, so nothing from m2 is used below. All quoted computations were rerun or
independently reproduced by the coordinator.

### 13.1 Exact $s_{\min}$ via Nikulin's criterion

Let $L(A)=\max_p\ell_p(A_p)$ be the length of $A$ (the minimal number of generators),
$c=c(A,q)\in\mathbb Z/8$, and
$$r_0(A)=\min\{r\ge L(A):\ r\equiv c\pmod 8\}.$$
Nikulin's existence theorem (Izv. 43 (1979), Thm.~1.10.1; Brandhorst--Sonel--Veniani
arXiv:2003.08914, Thm.~3.5; Peters, Thm.~12.4.4) gives the following exact formula
(m6 Theorem~2; m3 Corollary~3.2):
$$s_{\min}(A,q)=\begin{cases}
r_0,&r_0>L(A)\text{ or }(r_0=L(A)\text{ and }\varepsilon^{+}_{L}(A)=1),\\
r_0+8,&r_0=L(A)\text{ and }\varepsilon^{+}_{L}(A)=0,
\end{cases}$$
where the boundary bit $\varepsilon^{+}_{L}(A)$ is the conjunction of the Nikulin
determinant conditions at rank $r=L(A)$:
- for every odd prime $p$ with $\ell_p(A_p)=L(A)$,
  $\chi_p(|A_{p'}|)=\chi_p\bigl(\prod_{O(p,k,u)}2u\bigr)$;
- if $\ell_2(A_2)=L(A)$ and the $2$-primary part contains no $C_1$ block (equivalently
  no $x\in A_2[2]$ with $q(x)\in\{1/4,3/4\}$), then $|A_{2'}|\equiv\pm U_2(A)\pmod 8$
  with $U_2(A)=\prod_{C_r(t),\,r\ge2}t\cdot(-1)^{\#E}\cdot 3^{\#F}\pmod 8$.

The lower bound is rigorous (rank $\ge\ell_p(A_p)$ for every $p$, and the determinant
conditions are necessary at equality); existence at the first allowed rank is Nikulin's
sufficiency. In particular $s_{\min}(A,q)\equiv c(A,q)\pmod 8$ and
$L(A)\le s_{\min}(A,q)\le L(A)+8$.

**Block values.** With the Wall--Durfee blocks of §3.1:
- $s_{\min}(C_r(1))=1$ for all $r\ge1$; $s_{\min}(C_r(7))=7$;
- $s_{\min}(C_r(3))=3$ for $r$ even and $7$ for $r$ odd;
- $s_{\min}(C_r(5))=5$ for $r$ even; $s_{\min}(C_r(5))=9$ for $r$ odd $r\ge3$
  (the infinite boundary-failure family; $s_{\min}(C_1(5))=1$ since $C_1(5)\cong C_1(1)$);
- $s_{\min}(E_r)=8$ for all $r\ge1$;
- $s_{\min}(F_r)=4$ for $r$ odd and $8$ for $r$ even;
- $s_{\min}(O(p,k,u))=8$ for $k$ even; for $k$ odd, $s_{\min}=2$ if $(u/p)=1$ and $6$ if
  $(u/p)=-1$ when $p\equiv3\pmod4$, and $s_{\min}=8$ if $(u/p)=1$ and $4$ if $(u/p)=-1$
  when $p\equiv1\pmod4$.

**Census.** Exact $s_{\min}$ was computed for all $260$ classes of order $\le32$ (m6, m3;
independently agreeing), all $99$ classes of order $64$, all $14$ of order $81$, all $150$
of order $128$, and the orders $49,121,125$ (m3). The number of boundary-obstructed
classes ($s_{\min}=r_0+8$ at $r_0=L$) is $33$ among the $523$ classes of m6: $16$ at
order $\le32$, $8$ at order $64$, $1$ at order $81$ and $8$ at order $128$. (m3 reports
$9$ at order $64$ in its prose; its own data files and m6 give $8$.) Explicit positive
definite even Gram matrices are exhibited for every distinct value $0,\dots,13$ (m3,
`explicit_lattices.py`), and an exhaustive Minkowski-reduced enumeration of rank $\le4$,
determinant $\le32$ (m3 `validate_lowrank.py`; m2 independently for determinant $\le16$)
reproduces the $93$ classes with $s_{\min}\le4$ (rank distribution
$1,16,25,25,26$) with $0$ mismatches. All $114$ block matrices of the m4 table were parsed
and checked exactly (m6 `check_block_matrices.py`): $46$ are positive definite attaining
$s_{\min}$, $27$ negative definite attaining $s_{\min}(-q)$, $41$ indefinite attaining
$s_{\mathrm{indef}}$.

**Signature-sensitive refinement (m6).** For an indefinite lattice let
$s_{\mathrm{indef}}(A)$ be the minimal rank over signatures $(t_+,t_-)$ with
$t_+,t_-\ge1$. Nikulin's criterion gives the signature spectrum: every signature with
$r>L(A)$ and $t_+-t_-\equiv c\pmod8$ is realised, none with $r<L(A)$, and at $r=L(A)$
realisation is governed by the boundary bit with sign $(-1)^{t_-}$. Consequently
$$g(A):=s_{\min}(A)-s_{\mathrm{indef}}(A)\in\{-2,0,2,4,6\}$$
with all five values occurring; the distribution over the $523$ classes is
$\{-2{:}144,\ 0{:}59,\ 2{:}79,\ 4{:}105,\ 6{:}136\}$. The exact indefinite rank formula
(m6 Theorem~3) uses $r_0(c)=2+\min(c,8-c)$ and the boundary bit at the parity-forced
signature.

**Cyclic submonoids (m6 Theorem 5).** For $A\ne0$ and $n\ge1$, with $k=c(A)-L(A)$,
$$s_{\min}(nA)=nL(A)+\delta_n,\qquad
\delta_n=\begin{cases}
8,& n\ \text{odd},\ c(A)\equiv L(A)\ (8),\ \varepsilon^{+}_{L}(A)=0,\\
[nk\bmod 8]\in\{0,\dots,7\},&\text{otherwise}.
\end{cases}$$
Hence $s_{\min}(8A)=8L(A)$ and $s_{\min}(nA)/n\to L(A)$. For
$x=O(3,1,1)=(\mathbb Z/3,x^2/3)$ and $y=O(3,1,2)=(\mathbb Z/3,2x^2/3)$ this specialises
to $s_{\min}(nx)=n+(n\bmod8)$ and $s_{\min}(ny)=n+(5n\bmod8)$ (the compression steps are
the rank-$8$ lattice $3E_8$ with discriminant form $8x$ and the rank-$6$ lattice $L_5$
with discriminant form $5y$).

### 13.2 The carry: tautology, range, defect and cohomology

Define the carry
$$d(A,B):=\frac{s_{\min}(A\oplus B)-s_{\min}(A)-s_{\min}(B)}{8}\in\mathbb Z,$$
which is an integer because $s_{\min}\equiv c\pmod8$ and $c$ is additive.

**Tautology (m3 Theorem 2.1; m6 Theorem 4).** For *every* function
$s:M\to\mathbb Z$ on the isometry monoid with $s\equiv c\pmod8$, the defect
$d_s(A,B)=(s(A\oplus B)-s(A)-s(B))/8$ is a symmetric normalised 2-cocycle:
$$d_s(A,B)+d_s(A\oplus B,C)=d_s(B,C)+d_s(A,B\oplus C)
=\frac{s(A\oplus B\oplus C)-s(A)-s(B)-s(C)}{8}.$$
So the triple identity is formal and tests no lattice information.

**Range (m6 Theorem 4; m3 §4.4).** Subadditivity $s_{\min}(A\oplus B)\le s_{\min}(A)+s_{\min}(B)$
gives $d\le0$, and $s_{\min}\ge L$ with $s_{\min}\le L+8$ gives $d\ge-2$; hence
$$d(A,B)\in\{-2,-1,0\}.$$
All three values occur:
- $d(x,x)=0$, $d(y,y)=-1$, $d(x,y)=0$ for $x=O(3,1,1)$, $y=O(3,1,2)$
  (with $s_{\min}(2x)=s_{\min}(2y)=4$);
- $d(C_3(5),C_3(5))=(2-9-9)/8=-2$, with $C_3(5)^2$ realised at rank $2$ by the positive
  definite Gram matrix $\begin{pmatrix}16&8\\8&8\end{pmatrix}$;
- $d(O(5,1,1),C_3(5))=(1-8-9)/8=-2$, where $\langle40\rangle$ has discriminant form
  $O(5,1,1)\oplus C_3(5)$.

**Defect decomposition (m3 Theorem 2.2).** With
$\bar c(A)\in\{0,\dots,7\}$, $q_s(A)=(s(A)-\bar c(A))/8$, and
$\varepsilon(a,b)=\lfloor(a+b)/8\rfloor$ for $a,b\in\{0,\dots,7\}$,
$$d_s(A,B)=\delta_{-q_s}(A,B)-c^*\varepsilon(A,B),\qquad
\delta f(A,B)=f(A)+f(B)-f(A\oplus B).$$
Thus $[d_s]=-c^*[\varepsilon]\in H^2(M,\mathbb Z)$ is independent of the choice of $s$;
it is the pullback of the standard carry class generating $H^2(\mathbb Z/8,\mathbb Z)\cong\mathbb Z/8$.
On $W_{\mathrm{pt}}$ the map $c:W_{\mathrm{pt}}\to\mathbb Z/8$ is onto
($c(C_1(1))=1$), so the class has exact order $8$.

**Non-coboundary (O1).** $d$ is a coboundary in $\mathbb Z$-valued cochains iff there is
an additive $h:M\to\mathbb Z$ with $h\equiv c\pmod8$; this is obstructed by O1: with
$x=O(3,1,1)$, $y=O(3,1,2)$ one has $2x\cong2y$ (matrix
$\begin{pmatrix}1&1\\1&2\end{pmatrix}$) and $c(x)=2$, $c(y)=6$, so an additive lift would
give $2h(x)=h(2x)=h(2y)=2h(y)$, hence $2\equiv6\pmod8$, impossible. Equivalently
$d(x,x)-d(y,y)=1$ cannot be a coboundary difference on the two presentations of the same
class $2[x]=2[y]$.

**Non-descent to the Witt group.** $d$ is not a function of the Witt class: $E_1$
is metabolic, $s_{\min}(E_1)=8$, yet $d(E_1,C_1(3))=-1\ne0=d(0,C_1(3))$; similarly
$(\mathbb Z/9,x^2/9)$ is metabolic and $d((\mathbb Z/9,x^2/9),x)=-1$. For the same
$(c_A,c_B)=(1,1)$ all three values $0,-1,-2$ occur, and for the same group types
$(\mathbb Z/2,\mathbb Z/8)$ and $c=(1,1)$ one gets $d=0$ or $-1$ according to the
quadratic refinements. (Hence m2's rejected claim of an isomorphism
$H^2(M,\mathbb Z)\cong H^2(W_{\mathrm{pt}},\mathbb Z)$ is not needed and is not used:
the class lives on $M$ and is pulled back from $c$ on the Witt group.)

**Computed distributions (m6, m3).** Over all $137{,}026$ unordered pairs of the $523$
classes: $d=-2$: $927$; $d=-1$: $73{,}239$; $d=0$: $62{,}860$. Over the $33{,}930$ pairs
of order $\le32$: $d=-2$: $221$; $d=-1$: $17{,}993$; $d=0$: $15{,}716$. The triple
identity was also checked exhaustively on $10^6$ small triples and $50{,}000$ random
triples (m3 `cocycle_certificate.py`) with zero failures.

### 13.3 Relation to Q1/Aut-lifts and what remains open

$s_{\min}$ is a rank function (a $0$-cochain on isometry classes), not a canonical choice
of minimal lattice: the minimal-rank stratum can contain several lattices (accepted Q1:
$D_4$ realising $F_1$ has $224$ sections in $5$ classes; $A_1^2\oplus E_6$ realising the
order-12 form has $201{,}856$ sections in $90$ classes), and $s_{\min}$ is not monoidal
(that would be an additive integer lift of $c$, excluded by O1). No identification is
proved between the abelian monoid-cohomology class $[d]=-c^*[\varepsilon]$ and the
non-abelian $H^1/H^2$ Aut-lift obstruction of Q1; the two non-canonicities are
independent. Remaining open in this direction: exact values for general orders beyond
the computed census, and whether the carry class has a natural interpretation in the
Aut-lift picture. The closed formula for the defect
$\tau(A)=(s_{\min}(A)-\hat c(c(A)))/8$ and its locality are settled in §14.

**Files.** `.ultramath/smxpx42rt/m6/report.md` (scripts `qflib.py`,
`compute_tables.py`, `analyze.py`, `analyze2.py`, `stabilisation.py`,
`check_block_matrices.py`, `examples.py`, `validate_invariants.py`, `make_tables.py`;
tables `classes.csv`, `blocks.csv`, `per_order.csv`, `summary.json` and logs).
`.ultramath/smxpx42rt/m3/report.md` (scripts `smin_certificate.py`, `smin_extended.py`,
`smin_128.py`, `block_table.py`, `explicit_lattices.py`, `pair_analysis.py`,
`cocycle_certificate.py`, `validate_lowrank.py`; work files in `work/`). All scripts exit
$0$ on rerun; all arithmetic is exact (`Fraction`, integer matrices, cyclotomic
arithmetic in $\mathbb Z[\zeta_N]$).

## 14. Addendum: the carry defect $\tau$ — closed formula and locality (swarm `smxq24e5t`)

Swarm `smxq24e5t` (8 members, model `deepseek/deepseek-v4.1-flash`, 100 steps/member,
360 min) addressed the carry defect
$$\tau(A)=\frac{s_{\min}(A)-\hat c(c(A))}{8}\quad (A\ne0),\qquad \tau(0)=0,\qquad
\hat c(0)=8,\ \hat c(c)=c\ (1\le c\le7),$$
where $s_{\min}(A)$ is the minimal rank of an even positive definite lattice with
discriminant form $(A,q)$ (Q4, §13). Accepted reports: **m1** (direction d3,
cohomological/cocycle side), **m2** (direction d2, genus/counterexample side),
**m3** (direction d7, signature-sensitive side; rejected once for a slip in a displayed
$c=0$ special case of the formula, corrected and resubmitted) and **m7** (direction d4,
computation-only angle; §14.5). Members m4, m5, m6 and m8 ended without submitting.
All quoted computations were rerun or independently reproduced by the coordinator.

### 14.1 Closed formula

Let $A\ne0$, $\ell=\ell(A)=\max_p\ell_p(A)$, $c=c(A,q)\in\mathbb Z/8$, and let
$\varepsilon^+_\ell(A)\in\{0,1\}$ be the positive-definite Nikulin boundary bit of §13.1.
Then (m1 Theorem 1; m2 Theorem 2.1; m3 Theorem 4):
$$\tau(A)=\left\lfloor\frac{\ell-\hat c(c)}{8}\right\rfloor
+1-\mathbf 1_{\{\ell\equiv c\ (8)\}}\,\varepsilon^+_\ell(A)
=\left\lceil\frac{\ell-\hat c(c)}{8}\right\rceil
+\mathbf 1_{\{\ell\equiv c\ (8)\ \text{and}\ \varepsilon^+_\ell(A)=0\}}.$$
The two expressions are equivalent: $\lceil x/8\rceil=\lfloor (x-1)/8\rfloor+1$ and the
boundary indicator switches the case $\ell\equiv c\pmod 8$.

\begin{center}
\begin{tikzpicture}[font=\scriptsize,
  box/.style={draw, rounded corners=2pt, align=center, inner sep=3pt, text width=4.45cm},
  root/.style={draw, rounded corners=2pt, align=center, inner sep=3pt, text width=10.8cm, fill=blue!6},
  leaf/.style={draw, rounded corners=2pt, align=center, inner sep=3pt, text width=4.6cm, fill=green!7},
  fail/.style={draw, rounded corners=2pt, align=center, inner sep=3pt, text width=4.6cm, fill=red!7}]
\node[root] (root) at (0,3.05) {$A\ne0$: $\ell=\ell(A)=\max_p\ell_p(A)$, $c=c(A,q)\in\mathbb Z/8$, $r_0=\min\{r\ge\ell: r\equiv c\pmod 8\}$};
\node[box] (left) at (-3.6,1.15) {$r_0>\ell$ (so $\ell\not\equiv c\pmod8$):\\[1pt] $s_{\min}=r_0$,\quad $\tau=\lfloor(\ell-\hat c(c))/8\rfloor+1$};
\node[box] (right) at (3.6,1.15) {$r_0=\ell$ (so $\ell\equiv c\pmod8$):\\[1pt] compute the boundary bit $\varepsilon^+_\ell(A)$};
\node[leaf] (ok) at (-2.0,-1.05) {$\varepsilon^+_\ell=1$:\\[1pt] $s_{\min}=\ell$,\quad $\tau=(\ell-\hat c(c))/8$};
\node[fail] (bad) at (3.2,-1.05) {$\varepsilon^+_\ell=0$:\\[1pt] $s_{\min}=\ell+8$,\quad $\tau=(\ell-\hat c(c))/8+1$};
\node[box, text width=10.8cm, fill=yellow!8] (sum) at (0,-2.65) {Equivalently $\tau(A)=\lfloor(\ell-\hat c(c))/8\rfloor+1-\mathbf 1_{\{\ell\equiv c\,(8)\}}\,\varepsilon^+_\ell(A)$; $\tau$ is determined by $(\ell,c,\varepsilon^+_\ell)$ and hence by the local $p$-adic data};
\draw[-{Latex[length=2mm]}] (root) -- (left);
\draw[-{Latex[length=2mm]}] (root) -- (right);
\draw[-{Latex[length=2mm]}] (right) -- (ok);
\draw[-{Latex[length=2mm]}] (right) -- (bad);
\draw[-{Latex[length=2mm]}] (left.south) |- (sum.west);
\draw[-{Latex[length=2mm]}] (ok) -- (sum);
\draw[-{Latex[length=2mm]}] (bad) -- (sum);
\end{tikzpicture}
\end{center}

**Figure 2.** Decision tree for the minimal positive-definite rank $s_{\min}$ and the carry defect $\tau$ (§13--§14). The boundary bit $\varepsilon^+_\ell(A)$ is the conjunction of Nikulin's determinant conditions at the primes with $\ell_p(A)=\ell$.

**Residue forms.** Write $\ell=8m+s$ with $1\le s\le8$ (so $m=\lfloor(\ell-1)/8\rfloor$
and $s\equiv\ell\pmod8$). Then
$$\tau(A)=\left\lfloor\frac{\ell-1}{8}\right\rfloor
+\mathbf 1_{\{\hat c(c)<s\}}+\mathbf 1_{\{s=\hat c(c)\}}\bigl(1-\varepsilon^+_\ell(A)\bigr).$$
Equivalently, with $\ell=8q+a$, $a\in\{0,\dots,7\}$,
$$\tau(A)=q+\mathbf 1_{\{a>c\}}-\mathbf 1_{\{c=0\}}+\mathbf 1_{\{a=c,\ \varepsilon^+_\ell=0\}},$$
whose $c=0$ branch is $q-\mathbf 1_{\{a=0\}}+\mathbf 1_{\{a=0,\varepsilon^+=0\}}
=q-\mathbf 1_{\{a=0,\varepsilon^+=1\}}$ (so $a>0$ gives $\tau=q$; e.g.
$(\mathbb Z/9,x^2/9)$ has $\ell=1,c=0,\tau=0$). In particular $\tau$ depends on the full
integer $\ell$, not only on $\ell\bmod 8$: $C_1(1)^{\oplus8}$ and $C_1(1)^{\oplus16}$
both have $\ell\equiv0\pmod8$, $c=0$, $\varepsilon^+_\ell=1$, but $\tau=0$ and $1$.
The reduced defect $\delta(A)=s_{\min}(A)-\ell(A)$ does depend only on
$(\ell\bmod8,c,\varepsilon^+_\ell)$:
$$\delta(A)=\delta_0+8\,\mathbf 1_{\{\delta_0=0,\ \varepsilon^+_\ell=0\}},\qquad
\delta_0=(c-\ell)\bmod8\in\{0,\dots,7\}.$$

**Normalisation relations (m1 Theorem 5; m2 §2.3; m3 §4).** For $A\ne0$:
$$q_{s_{\min}}(A):=\frac{s_{\min}(A)-\bar c(c(A))}{8}=\tau(A)+\mathbf 1_{\{c(A)=0\}},
\qquad s_{\min}(A)=\hat c(c(A))+8\tau(A).$$
With $\Delta\tau(A,B)=\tau(A\oplus B)-\tau(A)-\tau(B)$ and the overflow cocycle
$o(A,B)=\bigl(\hat c(c_A)+\hat c(c_B)-\hat c(c_{A\oplus B})\bigr)/8$, one has
$d(A,B)=\Delta\tau(A,B)-o(A,B)$ for $A,B,A\oplus B\ne0$, with the zero-summand
correction $\delta_{1_0}(A,B)=\mathbf 1_{A=0}+\mathbf 1_{B=0}-\mathbf 1_{A\oplus B=0}$ in
general; equivalently $d=\delta_{-q_{s_{\min}}}-c^*\varepsilon$ in m3's convention. The
cohomology class $[d]=-c^*[\varepsilon]$ is independent of the chosen section and of
$s\equiv c\pmod8$.

### 14.2 Determination by local/genus data

**Locality (m1 Theorem 2; m2 Theorem 3.1; m3 Theorem 5).** $\tau(A)$ is determined by the
boundary datum $(\ell(A),c(A),\varepsilon^+_{\ell(A)}(A))$, hence by the local
$p$-adic forms $\{(A_p,q_p)\}_p$ and even by the coarser local tuple
$$\bigl((\ell_p,c_p,v_p(|A|))_p,\ \{\chi_p(|A_{p'}|),\chi_p(\textstyle\prod 2u)\}_{\ell_p=\ell},\
C_1\text{-presence},|A_{2'}|\bmod8,U_2(A)\bigr),$$
i.e. by Nikulin's local determinant characters and the $2$-adic class
$U_2=\prod_{C_r(t),r\ge2}t\cdot(-1)^{\#E}\cdot3^{\#F}\bmod8$. Equivalently, $\tau$ is a
genus invariant of any even lattice $L$ with $\operatorname{disc}(L)\cong(A,q)$: a genus
of even lattices is determined by signature and discriminant form (Nikulin), so all
lattices in a genus share $\tau$, and adding $E_8$ or the hyperbolic plane $U$ leaves
$\tau$ unchanged. For finite quadratic modules themselves, two forms with identical full
local $p$-adic data are isometric (primary decomposition), so there is no non-isometric
pair with the same full local data and different $\tau$.

**Sharpness (counterexamples).** $\tau$ is **not** determined by order, group type, $c$,
$\ell$, or Witt class. For every odd $r\ge3$, the forms
$$C_r(1)=(\mathbb Z/2^r,x^2/2^{r+1}),\qquad C_r(5)=(\mathbb Z/2^r,5x^2/2^{r+1})$$
have the same order $2^r$, the same underlying group $\mathbb Z/2^r$, the same $c=1$
and $\ell=1$, and the same Witt class: with $a=(r-1)/2$,
$$K_r=\{(2^aX,2^aY)\in(\mathbb Z/2^r)^2:\ X\equiv Y\pmod2\}$$
is a Lagrangian of order $2^r=\sqrt{|C_r(1)\oplus C_r(3)|}$ in $C_r(1)\oplus C_r(3)$
(and $C_r(3)\cong -C_r(5)$), so $[C_r(1)]=[C_r(5)]\in W_{\mathrm{pt}}$. Yet
$\tau(C_r(1))=0$ while $\tau(C_r(5))=1$ (the $2$-adic boundary condition
$1\equiv\pm5\pmod8$ fails; $U_2=5$). The case $r=3$ is $C_3(1)$ vs $C_3(5)$ from §13.2.
The separation is already local: the coarse local tuple and the boundary bit differ
($U_2=1$ vs $5$). In the $523$-class census, grouping by the coarse local tuple gives
$369$ cells with $0$ mixed $\tau$ cells ($67$ containing more than one isometry class);
the coarser global cells $(N,\text{group type},c,\ell)$ have $29$ mixed cells ($16$
among $|A|\le32$), all boundary-bit splits. Further examples: $C_1(1)^{\oplus4}$ vs
$E_1\oplus F_1$ (both order $16$, group $(\mathbb Z/2)^4$, $c=4$, $\ell=4$; $\tau=0$ vs
$1$), and the metabolic pair $8C_3(5)$ vs $16C_3(5)$ ($\tau=0$ vs $1$, since
$s_{\min}=8$ vs $16$).

**Genus, mass and Nikulin.** At the boundary rank $r=\ell$ with
$\ell\equiv c\pmod8$, the positive-definite genus $G_\ell(A)$ is nonempty iff
$\varepsilon^+_\ell(A)=1$; equivalently $s_{\min}(A)=\ell$, or $\tau(A)=(\ell-\hat c(c))/8$,
or the Minkowski--Siegel mass is positive, or the product of local densities is positive
(m1 Theorem 4; m2 Theorem 5.1). Local densities/mass presuppose the same local
compatibility conditions, so they do not bypass Nikulin's boundary criterion: deciding
$\varepsilon^+_\ell$ is equivalent to deciding existence of a rank-$\ell$ even lattice
with discriminant form $(A,q)$, whose necessity is elementary and whose sufficiency is
Nikulin's theorem. The strongest clean statement is the closed formula above with the
explicit local bit.

### 14.3 Signature-sensitive refinement (m3)

For $A\ne0$ and signature difference $s=t_+-t_-$, let $R_A(s)$ be the minimal rank of an
even lattice of signature $(t_+,t_-)$ with discriminant form $(A,q)$ (m3 Theorem 1):
- $R_A(s)=\infty$ unless $s\equiv c(A,q)\pmod8$;
- $R_A(s)=|s|$ if $|s|>\ell$;
- $R_A(s)=\ell+1$ if $|s|\le\ell$ and $\ell\not\equiv c\pmod2$;
- if $|s|\le\ell$ and $\ell\equiv c\pmod2$, then $R_A(s)=\ell$ or $\ell+2$ according
  as $\varepsilon^{\sigma_\ell}_\ell(A)=1$ or $0$, with
  $\sigma_\ell=(-1)^{(\ell-c)/2}$ (the same boundary bit for every $s\equiv c\pmod8$).

The hyperbolic excess $h_A(s)=(R_A(s)-|s|)/2=\min(t_+,t_-)$ is explicit and equals the
minimal number of hyperbolic planes $U$ needed for signature difference $s$. The
orientation asymmetry $\Delta(A)=s_{\min}(A,q)-s_{\min}(A,-q)$ satisfies
$$\Delta(A)=0\iff c(A,q)\in\{0,4\},$$
and otherwise lies in $\{\pm2,\pm4,\pm6\}$; over the $522$ nontrivial census classes its
distribution is
$$\Delta=-6{:}32,\ -4{:}63,\ -2{:}96,\ 0{:}140,\ 2{:}96,\ 4{:}63,\ 6{:}32.$$
Finally $\tau(A)=\min\{m\ge0:\mathcal G_m(A)\ne\varnothing\}$, where $\mathcal G_m(A)$
is the genus of even lattices of signature $(\hat c(c(A))+8m,0)$ and discriminant form
$(A,q)$: $\tau$ is the minimal positive-definite genus level.

### 14.4 Computations and files

- $523$-class census (orders $\le32$, $64$, $81$, $128$): $\tau=0{:}412$, $\tau=1{:}111$;
  $33$ boundary failures, all with $\tau=1$; $78$ non-boundary classes with $\tau=1$
  ($c\in\{1,\dots,7\}$, $\ell<8$, $\ell>c$). Max $\ell$ in the census is $7$.
- Further exact classes (m1): orders $49,121,125,169,243,256$ ($4,4,8,4,24,281$ classes,
  $325$ total), all formula checks pass, distribution $\tau=0{:}213$, $\tau=1{:}112$;
  combined with the $523$ census, $848$ exact isometry classes verified.
- Blocks: $C_r(t)$ for $r\le12$ and $E_r,F_r$ for $r\le8$, $O(p,k,u)$ with
  $p^k\le125$ (m1); $1636$ single blocks (m3) including $C_r(t)\ r\le8$, $E_r,F_r\ r\le6$,
  $O(p,k,u)$ with $p^k\le125$; all $114$ explicit block matrices checked (m3: $113$
  attain the signature profile $R_A(p-q)$, the single exception being the $C_1(3)$
  matrix of signature $(1,2)$ rank $3$, since $R_{C_1(3)}(-1)=1$ via $\langle-2\rangle$).
- The family $A_n=C_1(1)^{\oplus n}$ has $s_{\min}=n$ and
  $\tau=\lfloor(n-1)/8\rfloor$; explicit witnesses attain $\tau=0,1,2,3,4$ at
  $n=1,9,17,25,33$.
- All $137{,}026$ unordered pairs of the $523$ classes satisfy the carry identities with
  $d\in\{-2,-1,0\}$ and distribution $927/73{,}239/62{,}860$.
- Files: `.ultramath/smxq24e5t/m1/report.md` (scripts `census.py`, `exact_gauss.py`,
  `extra_orders.py`, `verify_formula.py`, `verify_blocks.py`, `verify_cohomology.py`,
  `analyze_locality.py`, `verify_stabilisation.py` and certificates);
  `.ultramath/smxq24e5t/m2/report.md` (scripts `formula_certificate.py`,
  `block_certificate.py`, `counterexamples_certificate.py`, `census_certificate.py` and
  logs); `.ultramath/smxq24e5t/m3/report.md` (scripts `certify_signature_profile.py`,
  `certify_block_matrices.py`, `signature_lib.py` and certificates). All scripts exit $0$
  on rerun with exact arithmetic only.

### 14.5 m7 addendum: computation-only certificates and further orders

Member **m7** (direction d4) re-derived the closed formula in the residue form
$\ell=8a+b$, $0\le b\le7$, $\bar c=c\bmod 8$:
$$\tau(A)=a+\mathbf 1_{\{b>\bar c\}}-\mathbf 1_{\{c=0\}}
+\mathbf 1_{\{b=\bar c,\ \varepsilon^+_\ell=0\}}
=\left\lfloor\frac{s_{\min}(A)-1}{8}\right\rfloor\qquad(A\ne0),$$
checked the normalisation identities with $q_s$, $\delta$ and the carry
$d=\partial\tau-o_{\hat c}-\partial z$ (including the overflow cocycle identity
$o_{\hat c}=c^*\varepsilon_{\mathrm{car}}+\delta\mathbf 1_{\{c=0\}}$), and confirmed
locality with the Nikulin local data. Its new computational content:

- **All $281$ classes of order $256$** (exhaustive from $1309$ block multisets, exact
  isometry deduplication, $0$ inconsistencies): $\tau=0{:}178$, $\tau=1{:}103$, with
  $21$ boundary failures (all $2$-adic, all $\tau=1$); exact cyclotomic Gauss sums for
  all representatives agree. The $c$-distribution
  $\{0{:}47,1{:}32,2{:}37,3{:}32,4{:}32,5{:}32,6{:}37,7{:}32\}$ matches the accepted m4
  census.
- **Further exact orders** (canonical primary decomposition, all Gauss sums exact):
  orders $36,48,49,72,96,100,108,121,125,144,162,200,216,225,243,324,400,486$ give
  $990$ classes beyond the $523$ census and the $281$ of order $256$ (with order $81$
  as a cross-check); the extended set ($990+281+14=1285$ classes) has
  $\tau=0{:}963$, $\tau=1{:}322$, all $\tau\in\{0,1\}$ since $\ell\le8$ there.
  Examples: order $36$: $36$ classes ($\tau=0{:}32,1{:}4$); order $144$: $120$ classes
  ($93/27$); order $243$: $24$ classes ($15/9$); order $486$: $48$ classes ($30/18$).
- **Further checks:** $70$ block Gauss sums ($C_r(t)$ $r\le8$, $E_r,F_r$ $r\le6$,
  $O(p,k,u)$ with $p^k\le243$); $368$ formula triples $(a,b,c,\varepsilon)$;
  intrinsic $C_1$ criterion checked on $523+281$ classes with $0$ mismatches; the
  metabolic family $E_1^n$ has $\tau(E_1^n)=\lfloor(n-1)/4\rfloor$, unbounded on the
  zero Witt class; $C_1(1)\oplus E_1^{\oplus5}$ has $\ell=11$, $s_{\min}=17$, $\tau=2$;
  the order-$729$ pair
  $O(3,1,1)\oplus O(3,2,1)\oplus O(3,3,2)$ and
  $O(3,1,2)\oplus O(3,2,1)\oplus O(3,3,1)$ is non-isometric with identical Nikulin
  local data and both $\tau=0$.
- Coarse split counts among the $523$ classes: $25$ cells of $(N,c,\ell)$, $29$ of
  $(N,\text{group type},c)$, $28$ of $142$ cells of $(N,c)$, and $5$ of $40$ cells of
  $(c,\ell)$ are mixed in $\tau$.

Files: `.ultramath/smxq24e5t/m7/report.md`; scripts `tau_lib.py`, `verify_523.py`,
`cert_blocks_exact.py`, `census_256.py`, `census_extended.py`, `check_intrinsic.py`,
`examples.py`, `block_families.py`, `formula_table.py`, `reproduce.sh`, with
certificates `cert_523.json`, `cert_order256.json`, `cert_extended.json`,
`cert_blocks_exact.json`, `cert_intrinsic.json`, `cert_examples.json`,
`cert_block_families.json`, `cert_formula_table.json` and logs. All checks exit $0$ on
rerun.

## 15. Addendum: Q1 — section multiplicities, exact splitting families, and indefinite surjectivity failures (swarm `smxq3s9eh`)

Swarm `smxq3s9eh` (8 members, model `deepseek/deepseek-v4.1-flash`, 100 steps/member,
360 min) addressed Q1 in general. Accepted report: **m8** (direction d2, section
multiplicities and conjugacy classes). Members m1–m7 ended without submitting; the
general splitting criterion, the $2$-adic sharpness analysis, invariant-form and
gluing-code directions therefore remain open. All computations below were rerun by the
coordinator (`./run_all.sh`, including exact Sage computations for the Weyl groups and
discriminant actions).

Let $L$ be an even lattice, $G=O(L)$, $N=O_\#(L)=\ker(G\to\operatorname{Aut}(A_L,q_L))$,
$Q=\operatorname{Aut}(A_L,q_L)$. When $\pi:G\to Q$ is surjective, sections are
$Z^1(Q,N)$ and conjugacy classes are $Q$-orbits on the non-abelian $H^1(Q,N)$; section
existence requires surjectivity, and for $Q=C_2$ sections are precisely the involutions
in $G\setminus N$ with $N$-conjugacy equal to $G$-conjugacy (Lemma 1).

### 15.1 Rank-1 lattices

For $L=\langle N\rangle$ ($N$ even), $A_L\cong\mathbb Z/N$ and
$$Q=\operatorname{Aut}(A_L,q_L)=\{u\in(\mathbb Z/N)^\times:\ u^2\equiv1\pmod{2N}\},$$
while the image of $O(L)=\{\pm1\}$ has order $1$ for $N=2$ and $2$ for $N>2$. Writing
$N=2^a r$ with $r$ odd,
$$|Q|=\begin{cases}2^{\omega(r)},&a=1,\\ 2^{\omega(r)+1},&a\ge2.\end{cases}$$
Hence $\pi$ is surjective (and then the section is unique) iff $|Q|\le2$; the first
positive-definite rank-1 failures are
$$\langle12\rangle,\ \langle20\rangle,\ \langle24\rangle,\ \langle28\rangle,\ \langle30\rangle,$$
with $|Q|=4$ and image of index $2$. In particular $\langle4\rangle$ and $\langle8\rangle$
split.

### 15.2 Irreducible ADE root lattices

- **$A_n$ ($n\ge2$, $m=n+1$):** $A_n^*/A_n\cong\mathbb Z/m$ and
  $|\operatorname{Aut}(A_n)|=2^{\omega(m)}$ if $m$ is odd or $m\equiv2\pmod4$, and
  $2^{\omega(r)+1}$ if $m=2^a r$ with $a\ge2$. Surjectivity (and splitting) holds iff
  this order is $2$; the first failures are
  $$A_{11},\ A_{14},\ A_{19},\ A_{20},\ A_{23}.$$
  When $Q=C_2$, $O(A_n)=S_{n+1}\times C_2$, $N=S_{n+1}$, and sections are
  $(-I,w)$ with $w\in S_{n+1}$ an involution, so the number of sections is the number of
  involutions of $S_{n+1}$ and the number of classes is $\lfloor(n+1)/2\rfloor+1$
  (e.g. $A_2:4/2$, $A_3:10/3$, $A_4:26/3$, $A_{12}:568\,504/7$).
- **$D_n$ ($n\ge5$):** $\operatorname{Aut}(A_{D_n},q)$ is $S_3$ if $n\equiv4\pmod8$ and
  $C_2$ otherwise; the image of $O(D_n)=B_n$ is always the order-$2$ subgroup generated
  by an odd sign change. Thus $\pi$ is **not surjective exactly for**
  $$D_{12},D_{20},D_{28},\dots\qquad(n\equiv4\pmod8),$$
  and in the other cases $Q=C_2$ and sections are the odd-signed signed-permutation
  involutions. Their number and class count are
  $$S(n)=\sum_{t=0}^{\lfloor(n-1)/2\rfloor}\frac{n!\,2^{\,n-2t-1}}{t!\,(n-2t)!},
  \qquad
  C(n)=\begin{cases}h(h+1)/2,&n=2h,\\(h+1)(h+2)/2,&n=2h+1,\end{cases}$$
  e.g. $D_6:632/6$, $D_7:3256/10$, $D_8:15360/10$, $D_{12}:0$.
- **$E_6,E_7,E_8$:** $E_6$ has $Q=C_2$, $O(E_6)=W(E_6)\times\langle-I\rangle$, and
  $892$ sections in $5$ classes (involutions of $W(E_6)$); $E_7$ and $E_8$ have trivial
  quotient and one section in one class.

### 15.3 $E_8^r$ stabilisation

For $L_0$ one of $A_n$ ($n\ge2$), $D_n$ ($n\ge5$), $E_6$, or a positive-definite
rank-1 even lattice, and $M_a=E_8^a$ (or the negative-definite analogue),
$$O(L_0\oplus M_a)\cong O(L_0)\times\bigl(W(E_8)\wr S_a\bigr),\qquad
O_\#(L_0\oplus M_a)\cong O_\#(L_0)\times\bigl(W(E_8)\wr S_a\bigr).$$
With $I_1=199\,952$ the number of involutions of $W(E_8)$ and $c_1=10$ its number of
involution classes, the sections and classes multiply by
$$I_r=\sum_{t=0}^{\lfloor r/2\rfloor}\frac{r!}{2^t t!(r-2t)!}\,|W(E_8)|^t I_1^{\,r-2t},
\qquad
c_r=\sum_{t=0}^{\lfloor r/2\rfloor}\binom{c_1+r-2t-1}{r-2t}.$$
The first values are $I_1=199\,952$, $I_2=40\,677\,531\,904$,
$I_3=8\,412\,178\,813\,227\,008$; $c_1=10$, $c_2=56$, $c_3=230$, $c_4=771$. The counts
grow without bound (they never stabilise). Examples: $A_4\oplus E_8$ has $5\,198\,752$
sections in $30$ classes; $D_6\oplus E_8^2$ has $25\,708\,200\,163\,328$ sections in
$336$ classes; $E_6\oplus E_8$ has $178\,357\,184$ sections in $50$ classes. If the
base fails surjectivity, adding $E_8$ summands cannot repair it.

### 15.4 Indefinite rank-2 exact cases and surjectivity failures

- **$L_2=\langle2\rangle\oplus\langle-6\rangle$** (the accepted minimal order-12
  lattice): $O(L_2)=\{\pm P^k,\pm rP^k\}\cong D_\infty\times C_2$ and
  $O_\#(L_2)=\langle P^2,-r\rangle$; with $Q=V_4=\langle\sigma_2,\sigma_3\rangle$ the
  sections are
  $$s_a(\sigma_2\sigma_3)=(-I)P^a r,\qquad s_a(\sigma_3)=-I,\qquad a\in2\mathbb Z+1.$$
  Thus there are **infinitely many sections**, while $N$-conjugation sends
  $a\mapsto a+4m$ and $a\mapsto-a$, so every odd $a$ is conjugate to $1$: exactly **one**
  $O(L_2)$-class.
- **$P_p=pU$** with Gram matrix $\begin{pmatrix}0&p\\p&0\end{pmatrix}$ and discriminant
  form $H_p=((\mathbb Z/p)^2,xy/p)$: $O(P_p)=\{\pm I,\pm\mathrm{swap}\}\cong V_4$ and
  $|\operatorname{Aut}(H_p)|=2(p-1)$ for odd $p$; the image is the four-element subgroup
  generated by $-I$ and swap. Hence
  $$p=2:\ 2\ \text{sections}/2\ \text{classes};\qquad p=3:\ 1/1\ \text{(unique)};\qquad
  p\ge5\ \text{prime}:\ 0\ \text{sections}.$$
  Thus $P_p$ for $p\ge5$ is an infinite family of **indefinite rank-2 lattices** (outside
  the stable rank bound $2<\ell_p+2=4$) for which $O(L)\to\operatorname{Aut}(A,q)$ is
  not surjective.

### 15.5 Lattice dependence and relation to Q4 invariants

Splitting and section multiplicities are not functions of the discriminant form, the
genus, the boundary bit $\varepsilon^+_\ell$, or the carry defect $\tau$:
- $D_{12}$ and $D_4\oplus E_8$ have the same signature $(12,0)$ and discriminant form
  $F_1$ (hence lie in the same genus), but $D_{12}$ has no section while $D_4\oplus E_8$
  splits.
- The rank-1 lattices $\langle12\rangle$ (failure) and $\langle4\rangle$ (split) both
  have $\ell=1$, $s_{\min}=1$, $\varepsilon^+_1=1$, yet differ in splitting.
- $E_8^r$ stabilisation leaves $(A,q)$, $\varepsilon^+_\ell$ and $\tau$ unchanged while
  the section/class counts grow by the factors $I_r,c_r$.

No canonical map between the non-abelian Aut-lift obstruction and the abelian carry class
$[d]$ is proved; the two invariants are independent in these examples. Exact counts for
the infinite groups $L_3\oplus U$, $L_5\oplus U$, $A_2^2\oplus U$, $D_4\oplus U$ remain
open beyond the accepted lower bounds; so do the general splitting criterion for
non-cyclic $Q$ and a lattice with surjective $\pi$ but non-split extension.

**Files.** `.ultramath/smxq3s9eh/m8/report.md`; scripts `root_family_counts.py`,
`verify_discriminant_families.sage`, `weyl_constants.sage`, `verify_L2_sections.py`,
`verify_pU.py`, `run_all.sh` and their `.out` certificates. All checks exit $0$.

## 16. Addendum: Q1 — Kneser–Eichler structure of the discriminant kernel and the non-abelian $H^1$ criterion (swarm `smxqfzc00`)

Swarm `smxqfzc00` (4 members, model `deepseek/deepseek-v4.1-flash`, 100 steps/member,
360 min) was the narrow Q1 follow-up on a non-split surjective lattice and exact counts
for $L_3\oplus U$, $L_5\oplus U$. Accepted report: **m3** (direction d3,
Kneser–Eichler structure of the discriminant kernel). The exact counts for
$L_3\oplus U$, $L_5\oplus U$, the non-split surjective search and the 2-adic analysis
(members m1, m2, m4) were still running when this section was written and are not
included.

### 16.1 Structure of $N=O_\#(L)$ in the Kneser–GHS range

Let $L$ be an even integral lattice, $G=O(L)$, $N=O_\#(L)=\ker(G\to\operatorname{Aut}(A_L,q_L))$,
$Q=\operatorname{Aut}(A_L,q_L)$, and assume the Kneser–GHS conditions
$$\tag{K} L\text{ contains two orthogonal unimodular hyperbolic planes }U^2,\qquad
\operatorname{rank}_2(L)\ge6,\qquad \operatorname{rank}_3(L)\ge5,$$
where $\operatorname{rank}_p(L)$ is the maximal rank of a sublattice with determinant
coprime to $p$. Put
$$P:=N\cap SO(L)\cap\ker\operatorname{sn}_{\mathbb R}.$$

Then (Gritsenko–Hulek–Sankaran, J. Algebra 322 (2009), Thm.~1.7 and Prop.~3.3–3.4;
Kneser 1981):
1. $P=O'(L)=E(L)$, the group generated by the Eichler transvections
   $t(e,a)$ with $e^2=(e,a)=0$, $\operatorname{div}(e)=1$, and $P$ is perfect:
   $[P,P]=P$.
2. For a hyperbolic plane $\mathbb Ze+\mathbb Zf\subseteq L$, the reflections
   $\sigma_{e-f}$ and $\sigma_{e+f}$ commute, belong to $N$, and generate a
   $V_4\cong C_2\times C_2$ with $(\det,\operatorname{sn}_{\mathbb R})$ equal to
   $(-1,+1)$ and $(-1,-1)$. Hence
   $$N=P\rtimes V_4,\qquad [N,N]=P,\qquad N^{\mathrm{ab}}\cong V_4,$$
   with $N/P\cong C_2\times C_2$ via $(\det,\operatorname{sn}_{\mathbb R})$.
3. $V:=N/P$ is central in $G/P$ and
   $$G/P\cong V_4\times Q_G,\qquad G^{\mathrm{ab}}\cong V_4\times Q_G^{\mathrm{ab}},
   \qquad Q_G:=G/N\le Q.$$
   In particular, when $\pi:G\to Q$ is surjective (e.g. in Nikulin's stable range),
   $G/P\cong V_4\times Q$ and $G^{\mathrm{ab}}\cong V_4\times Q^{\mathrm{ab}}$.

### 16.2 Non-abelian $H^1$ criterion

Assume $\pi:G\to Q$ is surjective. Every section $s:Q\to G$ has a character profile
$$\Theta(s)=(\det_G\circ s,\ \operatorname{sn}_{\mathbb R}\circ s)\in
\operatorname{Hom}(Q,V_4).$$
The profile is invariant under $G$-conjugation (hence under $N$-conjugation and the
residual $Q$-action). For a fixed $u\in\operatorname{Hom}(Q,V_4)$, a section with
$\Theta(s)=u$ exists iff the corresponding non-abelian $2$-cocycle obstruction
$\mathrm{ob}(u)\in H^2(Q,P_u)$ vanishes; if it vanishes, the sections with profile $u$
form a torsor under $Z^1(Q,P_u)$ (with $P_u$ the twisted $Q$-module). Thus
$$|\mathrm{Sec}(G\to Q)|=\sum_{\substack{u\in\operatorname{Hom}(Q,V_4)\\ \mathrm{ob}(u)=0}}
|Z^1(Q,P_u)|,$$
and conjugacy classes are obtained fiberwise. In generator-relator form: for
$Q=\langle x_1,\dots,x_r\mid R_j\rangle$ and prescribed values $u(x_i)$, choose lifts
$g_i\in G$ with $(\det,\operatorname{sn}_{\mathbb R})(g_i)=u(x_i)$; the profile is
realised iff there are $p_i\in P$ with every relator $R_j(g_1p_1,\dots,g_rp_r)=1$.
For cyclic $Q=\langle x\mid x^m=1\rangle$ this becomes: $u$ is realised iff some lift
$g$ with $(\det,\operatorname{sn}_{\mathbb R})(g)=u(x)$ admits $n\in P$ with
$(gn)^m=1$; for $Q=C_2$ this is the involution criterion of §15.

**Consequence.** Under (K), if a section exists and $Q\ne1$, then there are infinitely
many sections while there are only finitely many $O(L)$-conjugacy classes (finiteness
by Jordan–Zassenhaus; infinitude by Zariski density of $O(L)$ in $O(L\otimes\mathbb R)$,
or by the explicit root reflections $-\sigma_{e_1-f_1+ke_2}$ when the image is
$\{\pm I\}$). If no section exists, both numbers are $0$; for $Q=1$ there is one section
in one class. A finite nonzero number of sections cannot occur in this range.

### 16.3 Applications and sharpness

- **$5U\oplus U^2$ (rank $6$).** It contains $U^2$, has $\operatorname{rank}_2=\operatorname{rank}_3=6$,
  determinant $-25$, discriminant form $H_5=((\mathbb Z/5)^2,xy/5)$ and
  $Q\cong D_8$. Hence (K) holds, Nikulin's stable range applies,
  $$N^{\mathrm{ab}}\cong V_4,\qquad O(L)^{\mathrm{ab}}\cong V_4\times D_8^{\mathrm{ab}}\cong C_2^4,$$
  and $L$ has infinitely many sections and finitely many $O(L)$-classes. The three
  accepted sections of $5U\oplus U$ extend by the identity on the extra $U$; their
  $(\det,\operatorname{sn}_{\mathbb R})$ profiles on the generators $d,S$ of $D_8$ are
  pairwise distinct:
  $$\begin{array}{c|cc}
   & \Theta(d) & \Theta(S)\\\hline
   \text{A} &(+1,+1)&(+1,-1)\\
   \text{B} &(-1,+1)&(-1,-1)\\
   \text{C} &(-1,-1)&(-1,+1)
  \end{array}$$
  giving three distinct $O(5U\oplus U^2)$-classes independently of trace invariants.
- **Sharpness of (K).**
  - $3U\oplus U^2$ (rank $6$) has $\operatorname{rank}_2=6$ but $\operatorname{rank}_3=4<5$,
    so (K) fails exactly at $p=3$ (the expected boundary where extra $3$-torsion in
    $P^{\mathrm{ab}}$ can occur; cf. GHS Example 1.5).
  - $3U\oplus U^k$ satisfies (K) for $k\ge3$ ($\operatorname{rank}_3=2k\ge6$,
    $\operatorname{rank}_2=2k+2\ge8$), so $N^{\mathrm{ab}}\cong V_4$ and
    $O(L)^{\mathrm{ab}}\cong V_4\times V_4$.
  - The rank-4 target lattices $3U\oplus U$ and $5U\oplus U$ have
    $\operatorname{rank}_2=\operatorname{rank}_3=4$, so (K) does not apply
    (indeed their exact section/class counts remain open).
  - $U^2\oplus A_2\oplus A_1$ (rank $7$) satisfies (K) with $Q\cong C_2$, giving
    $O(L)^{\mathrm{ab}}\cong V_4\times C_2$.

**Files.** `.ultramath/smxqfzc00/m3/report.md`; scripts `verify_kneser_structure.py`,
`spinor_norm.py`, `verify_sections_profiles.py`, `search_block_sections.py`,
`verify_finite_forms.py`, `run_all.sh`, the saved source `ghs09.txt` and the `.out`
certificates. All checks exit $0$.

## 17. Addendum: Q1 — an infinite family of surjective non-split extensions (swarm `smxqhww5w`)

Swarm `smxqhww5w` (4 members, model `deepseek/deepseek-v4.1-flash`, 100 steps/member,
360 min) addressed the non-split surjective search. Accepted report: **m4** (direction d4,
Nikulin sharpness / critical ranks). Members m1, m2, m3 were still running when this
section was written. All computations below were rerun by the coordinator.

### 17.1 The family

**Theorem.** Let $p\equiv5\pmod8$ be prime and let
$$L_p=U\oplus\langle16p\rangle,\qquad
G_p=\operatorname{diag}\!\left(\begin{pmatrix}0&1\\1&0\end{pmatrix},\,16p\right),$$
an even lattice of rank $3$, signature $(2,1)$ and determinant $-16p$ (with basis
$e,f,v$: $e^2=f^2=0$, $(e,f)=1$, $v^2=16p$). Then:

1. $A_{L_p}=L_p^\vee/L_p\cong\mathbb Z/16p$, generated by $x=v/(16p)$, with
   $q_{L_p}(x)=1/(32p)\bmod1$.
2. $Q_p=\operatorname{Aut}(A_{L_p},q_{L_p})=\{u\bmod16p:\ u^2\equiv1\pmod{32p}\}
   =\{u:\ u\equiv\pm1\pmod{16},\ u\equiv\pm1\pmod p\}\cong V_4$.
3. $\pi_p:O(L_p)\to Q_p$ is **surjective**.
4. The extension
   $$1\longrightarrow O_\#(L_p)\longrightarrow O(L_p)\xrightarrow{\ \pi_p\ }Q_p\longrightarrow1$$
   is **non-split**.

This gives infinitely many pairwise non-isometric even lattices (their determinants
$-16p$ are distinct) with surjective non-split Aut-lift extension. The smallest member is
$p=5$:
$$L=U\oplus\langle80\rangle,\qquad
G=\begin{pmatrix}0&1&0\\1&0&0\\0&0&80\end{pmatrix},\qquad
Q=\{1,31,49,79\}\cong V_4,$$
with
$$M=\begin{pmatrix}5&-8&80\\-72&125&-1200\\3&-5&49\end{pmatrix}\in O(L),\qquad
\pi(M)=49.$$

### 17.2 Proof

**Surjectivity.** Put $s=(5p-1)/8\in\mathbb Z_{\ge3}$ and $c=10p-1=16s+1$. Then
$$M_p=\begin{pmatrix}
p&-8&16p\\
-8s^2&40s+5&-80ps\\
s&-5&16s+1
\end{pmatrix}\in O(L_p),\qquad \det M_p=1,$$
with $M_p^tG_pM_p=G_p$ (polynomial identities in $p$), and
$$M_p(v)=(16p,-80ps,16s+1),\qquad
M_p(v)-c\,v=16p\,(1,-5s,0)\in16p\,L_p.$$
Thus $\pi_p(M_p)=c$ on $A_{L_p}=\langle v/(16p)\rangle$. Since $c\equiv1\pmod{16}$,
$c\equiv-1\pmod p$, one has $c\in Q_p\setminus\{\pm1\}$; and $\pi_p(-I)=-1$. As $c$ and
$-1$ generate $Q_p\cong V_4$, $\pi_p$ is onto.

**Non-splitting.** The key facts about involutions and reflections:

- *Lemma 1.* Every involution $A\in O(L_p)$ is $\pm I$ or $\pm\sigma_w$, where
  $w=ae+bf+\xi v\in L_p$ is primitive, $w^2=2k$ with $k=ab+8p\xi^2$, and the reflection
  $\sigma_w$ is integral iff $k\mid\gcd(a,b,16p\xi)$.
  (Proof: $V=L_p\otimes\mathbb Q=L_+\perp L_-$; if $\dim L_-=1$ generated by primitive
  $w$, then $2P_{L_-}(x)=x-Ax\in L_p$ forces $k\mid(x,w)$ for $x=e,f,v$; if $\dim L_-=2$
  apply this to $-A$.)
- *Lemma 2.* Every integral reflection $\sigma_w$ acts on $A_{L_p}$ by multiplication by
  $u\equiv1-16p\xi^2/k\pmod{16p}$, and in fact $u\equiv\pm1\pmod{16p}$.
  (Proof: $\sigma_w(x_0)=x_0-(\xi/k)w$ for $x_0=v/(16p)$ gives the formula. Put
  $T=8p\xi^2/k\in\mathbb Z$, so $u\equiv1-2T\pmod{16p}$. From $k\mid a,b$ write
  $a=kA,b=kB$; then $1-kAB=T$ and $Tk=8p\xi^2$ with $\gcd(T,k)=1$. Distributing the
  prime powers of $8p\xi^2=2^3p\xi^2$ between $T$ and $k$ and using $p\equiv5\pmod8$
  (so $(2/p)=-1$ and $(-1/p)=+1$) gives in the cases $T>0$ and $T<0$:
  $u\equiv\pm1\pmod{16p}$.)

Now suppose a section $s:Q_p\to O(L_p)$ existed. Since $c\in Q_p\setminus\{\pm1\}$ has
order $2$, $s(c)$ would be an involution in $O(L_p)$ with $\pi_p(s(c))=c\notin\{\pm1\}$.
By Lemma 1 every involution is $\pm I$ or $\pm\sigma_w$, and by Lemma 2 every such
element maps under $\pi_p$ into $\{\pm1\}$ (and $\pm I$ maps to $\pm1$). Contradiction.
Hence no section exists.

### 17.3 Position in the theory

- **Critical rank.** For $L_p$ one has $\ell_2(q)=\ell_p(q)=1$ and
  $\operatorname{rank}L_p=3=\ell_2(q)+2=\ell_p(q)+2$: the example lies exactly at
  Nikulin's bound and surjectivity holds, so the failure is not a surjectivity failure
  of Nikulin type.
- **Outside the Kneser–GHS range (K).** Here $\operatorname{rank}_2(L_p)=
  \operatorname{rank}_p(L_p)=2$, while §16 requires $\operatorname{rank}_2\ge6$ and
  $\operatorname{rank}_3\ge5$; the perfect-kernel character-pair method does not apply.
- **Mechanism.** In signature $(2,1)$ every involution is $\pm I$ or $\pm$ a reflection.
  For $p\equiv5\pmod8$ every integral reflection acts on the discriminant group by
  $\pm1$, so the non-scalar elements of $Q_p\cong V_4$ have no involutive lifts, although
  all elements of $Q_p$ are represented in $O(L_p)$.
- **Contrast.** The accepted splitting results (rank-1, $A_n$, $D_n$, $E_6$, $E_7/E_8$,
  $L_2$, $P_p$ for $p=2,3$, $H_3$, $H_5$, order-12 form, and all indefinite lattices in
  the tested forms) either split when surjective or fail surjectivity; the $P_p=pU$ family
  for $p\ge5$ is a surjectivity failure (§15.4). The family $L_p=U\oplus\langle16p\rangle$
  ($p\equiv5\pmod8$) is the first surjective non-split family.
- **Related observation.** For $L_n=U\oplus\langle2n\rangle$ the map $\pi$ is always
  surjective (an isotropic/reflection argument producing a vector of norm $2n$ and
  discriminant class $u$); for $n=8p$ with $p\equiv5\pmod8$ no reflection gives a
  non-scalar class, which is exactly what produces the non-split extension.


\begin{center}
\begin{tikzpicture}[font=\scriptsize,
  col/.style={draw, rounded corners=3pt, align=left, inner sep=4pt, text width=4.75cm, minimum height=6.0cm},
  title/.style={font=\small\bfseries, align=center}]
\node[col, fill=green!7] (split) at (-5.25,0) {\textbf{\small Surjective and split}\\[2pt]
 $\bullet$ $F_1$, order-12, $H_3,H_5$, anisotropic $(\mathbb Z/3)^2$ (§9--10)\\[2pt]
 $\bullet$ rank-1 $\langle N\rangle$ except the failures in the third column; $A_n$ except $A_{11},A_{14},\dots$; $D_n$ for $n\not\equiv4\ (8)$; $E_6,E_7,E_8$ (§15)\\[2pt]
 $\bullet$ $L_2=\langle2\rangle\oplus\langle-6\rangle$; $P_2,P_3$ (§15)\\[2pt]
 $\bullet$ Kneser--GHS stable range $(K)$ via the character-pair criterion and $P=N\cap SO\cap\ker\operatorname{sn}_{\mathbb R}$ perfect (§16)};
\node[col, fill=red!7] (nonsplit) at (0,0) {\textbf{\small Surjective, non-split}\\[2pt]
 $\bullet$ $L_p=U\oplus\langle16p\rangle$, $p\equiv5\pmod8$ prime (rank $3$, signature $(2,1)$, det $-16p$, $Q_p\cong V_4$) (§17)\\[2pt]
 $\bullet$ smallest: $U\oplus\langle80\rangle$, $Q=\{1,31,49,79\}$, $M(v)\equiv49v\pmod{80L}$\\[2pt]
 $\bullet$ infinitely many by Dirichlet; critical rank $3=\ell_q+2$; outside $(K)$\\[2pt]
 $\bullet$ mechanism: every involution of $O(L_p)$ is $\pm I$ or $\pm$ a reflection, and every integral reflection acts on $A_{L_p}$ by $\pm1$};
\node[col, fill=blue!5] (fail) at (5.25,0) {\textbf{\small Not surjective}\\[2pt]
 $\bullet$ $D_{12}$ (disc $F_1$, $Q=S_3$, image $C_2$); $-E_7\oplus\langle-6\rangle$ (disc order-12, $Q=V_4$, image $C_2$) (§3.5, §9)\\[2pt]
 $\bullet$ rank-1 $\langle12\rangle,\langle20\rangle,\langle24\rangle,\dots$; $A_{11},A_{14},A_{19},\dots$; $D_{12},D_{20},\dots$ ($D_{4+8j}$) (§15)\\[2pt]
 $\bullet$ $P_p=pU$, prime $p\ge5$: rank-2 indefinite, $|\operatorname{Aut}(H_p)|=2(p-1)$, image $V_4$ (§15.4)\\[2pt]
 $\bullet$ general splitting criterion for non-cyclic $Q$ and exact counts for $L_3\oplus U,L_5\oplus U$ remain open};
\end{tikzpicture}
\end{center}

**Figure 3.** The Q1 landscape: surjective split families, the new surjective non-split family $L_p=U\oplus\langle16p\rangle$, and the known surjectivity failures (§15--§17).

**Files.** `.ultramath/smxqhww5w/m4/report.md`; scripts `symbolic_family.py`,
`certificate_family.py`, `verify_reflection_cases.py`, auxiliary `latlib.py`,
`qforms.py`, `qclass.py`, `reflect_search.py`, `scan_nonsplit.py`, `verify_U80.py`,
`run_all.sh` and their `.out` certificates. All checks exit $0$.


## 18. Addendum: Q1 — complementary $Q=C_2$ and $Q=V_4$ splitting results (swarm `smxqhww5w`, m2)

Member **m2** (direction d2) submitted a corrected report after one rejection; the
corrected version was verified and accepted. Its companion to `m4`'s family (§17) gives
exact criteria for the smallest quotients $Q$:

### 18.1 The $Q\cong V_4$ involution criterion

Let $Q=\operatorname{Aut}(A_L,q_L)\cong V_4$ and suppose $\pi:G=O(L)\to Q$ is surjective.
If $A_L$ is not exponent $2$, then $-1:x\mapsto -x$ is a nontrivial isometry, hence one of
the two elements of $Q\setminus\{1,-1\}$, and it is the image of the central involution
$-I\in G$; since $(-I\,g)^2=g^2$, the element $g$ and $-I\,g$ have the same square.
Consequently:
$$\text{the extension splits}\iff
\exists\,h\in G\ \text{with}\ h^2=1,\ \pi(h)\notin\{1,-1\}.$$
For $m4$'s lattice $L_p=U\oplus\langle16p\rangle$ ($p\equiv5\pmod8$), $A_{L_p}\cong
\mathbb Z/16p$ is not exponent $2$; in signature $(2,1)$ every involution is $\pm I$ or
$\pm\sigma_w$ for an integral reflection, and every integral reflection acts on
$A_{L_p}$ by $\pm1$ (the valuation analysis of §17), so the criterion's obstruction is
realized and no section exists.

### 18.2 Splitting for $Q=C_2$

**Non-exponent-$2$ case.** If $Q\cong C_2$ and $A_L$ is not exponent $2$, then $-1$ is the
unique nontrivial isometry of $(A_L,q_L)$ and $\pi(-I)=-1$; hence whenever $\pi$ is
surjective it splits (the involution $-I$ is a section).

**The $H_2$ case.** Let $H_2=((\mathbb Z/2)^2,xy/2)$ (so $\operatorname{Aut}(H_2)\cong C_2$).
Every even lattice $L$ with $A_L\cong H_2$ and surjective $\pi$ splits:
- *Indefinite case.* The genus is a single isometry class (Nikulin's uniqueness theorem,
  rank $\ge\ell_2(H_2)+2=4$ in rank $\ge4$; rank $2$ gives $G=2U$), modelled by
  $2U\oplus U^{k-1}\oplus E_8^{\oplus s}$ of signature $(k+8s,k)$; the swap involution
  on $2U$ is an involution outside $O_\#(L)$ acting nontrivially on $H_2$, hence a
  section.
- *Definite case.* Every positive-definite even lattice with $A_L\cong H_2$ is
  $L_v=\{x\in E_8^{\oplus a}:(x,v)\equiv0\pmod 2\}$ for $0\ne v\in E_8^a/2E_8^a$. Writing
  $v$ with $s$ singular, $b$ nonsingular and $z$ zero components ($b$ even), its root
  lattice is
  $$R_{s,b}=D_8^{\,s}\oplus(E_7\oplus A_1)^{\,b},\qquad L_v=L_{s,b}\oplus E_8^{\oplus z}.$$
  The glue subgroup $L_{s,b}/R_{s,b}$ is the full even-parity subgroup
  $$H_{\mathrm{even}}=\Bigl\{\sum_{i=1}^{s+b}\varepsilon_i h_i:\ \sum_i\varepsilon_i=0\Bigr\}$$
  of order $2^{s+b-1}$ (with $h_i$ the isotropic class of the even unimodular overlattice
  $E_8$ in each component), and $A_L=H_{\mathrm{even}}^\perp/H_{\mathrm{even}}\cong H_2$.
  Its stabilizer in
  $G_0=(C_2\wr S_s)\times(S_b\times S_b)$ acts trivially on $A_L$ for $(s,b)=(2,0)$ and
  for every $s+b\ge3$, so $\pi$ is not surjective there; for $(s,b)=(1,0)$ ($D_8$) and
  $(0,2)$ the exhibited diagram/A$_1$ swaps are involutions outside $O_\#(L)$ acting
  nontrivially, so the extension splits. Adding $E_8^{\oplus z}$ does not change this.
  The corrected exact certificate checks all types with $s+b\le4$: $|A_L|=4$ throughout
  and nontrivial action only for $(1,0)$ and $(0,2)$.

**What remains for $Q=C_2$.** The exponent-$2$ forms of order $4$ with
$|\operatorname{Aut}|=2$ are $H_2$, $A_1^2{}^+$ (values $0,\frac14,\frac14,\frac12$) and
$A_1^2{}^-$ (values $0,\frac34,\frac34,\frac12$); $F_1$ has $|\operatorname{Aut}|=6$ and
is excluded. The forms $A_1^2{}^\pm$ have no nonzero isotropic element, so the
unimodular-overlattice reduction does not apply; their indefinite lattices split by
Nikulin uniqueness and explicit models $A_1^2\oplus U^k\oplus E_8^s$, and the rank-$2$
definite $A_1^2$ splits by component swap. The ranks $2$ and $6$ are single classes and the
ranks $10$ ($A_1^2{}^{+}$) and $14$ ($A_1^2{}^{-}$) are classified in §20 (two and four
classes, all split); the definite classification in ranks $18,22$ and beyond remains open;
the exponent-$2$ forms of order $\ge8$ with
$|\operatorname{Aut}|=2$ are exactly $\Delta_3^1,\Delta_3^2$ of order $8$ by §19, so the
remaining finite check is over lattices with these four discriminant forms; no non-split
$Q=C_2$ example is known. The indefinite genera of $\Delta_3^1,\Delta_3^2$ are classified
in §21 (each indefinite genus is a single class and every such lattice splits), so no
non-split $Q=C_2$ example exists there either.

**Files.** `.ultramath/smxqhww5w/m2/report.md`; scripts `verify_m4_family.py`,
`verify_Q_C2.py`, `verify_Q_C2_definite.py`, `glue_f2.py`, `root_glue.py`,
`search_root_glue.sage`, `analyze_H2_family.py` and `.out` certificates. All checks exit
$0$.


## 19. Addendum: Q1 — exponent-$2$ quadratic forms with $|\operatorname{Aut}|=2$ (swarm `smxqjlyks`, m1)

Swarm `smxqjlyks` (4 members, model `deepseek/deepseek-v4.1-flash`, 100 steps/member,
360 min) addresses the remaining $Q=C_2$ cases of §18.2. Accepted report: **m1**
(direction d1). Members m2, m3, m4 were still running when this section was written.
The classification below reduces the remaining $Q=C_2$ exponent-$2$ frontier to four
forms ($A_1^2{}^\pm$, $\Delta_3^1,\Delta_3^2$); the genus/splitting analysis of those
forms is in the other directions.

### 19.1 Classification theorem

Let $(A,q)$ be a nondegenerate finite quadratic form of exponent $2$ (i.e.
$2x=0$ for all $x\in A$) with $|\operatorname{Aut}(A,q)|=2$. Then
$A\cong(\mathbb Z/2)^n$ and there are **exactly five** such forms, all of orders $4$
and $8$:

| name | group | $q$-values (multiplicities) | $c(A,q)$ | block form |
|---|---|---|---|---|
| $H_2=E_1$ | $(\mathbb Z/2)^2$ | $0^3,\ \frac12$ | $0$ | $((\mathbb Z/2)^2,xy/2)$ |
| $A_1^2{}^{+}$ | $(\mathbb Z/2)^2$ | $0,\ \frac14^2,\ \frac12$ | $2$ | $C_1(1)\oplus C_1(1)$ |
| $A_1^2{}^{-}$ | $(\mathbb Z/2)^2$ | $0,\ \frac12,\ \frac34^2$ | $6$ | $C_1(3)\oplus C_1(3)$ |
| $\Delta_3^1$ | $(\mathbb Z/2)^3$ | $0^3,\ \frac14^3,\ \frac12,\ \frac34$ | $1$ | $C_1(1)\oplus C_1(1)\oplus C_1(3)$ |
| $\Delta_3^2=-\Delta_3^1$ | $(\mathbb Z/2)^3$ | $0^3,\ \frac14,\ \frac12,\ \frac34^3$ | $7$ | $C_1(1)\oplus C_1(3)\oplus C_1(3)$ |

For order $4$ there are five isometry classes in total: $H_2,A_1^2{}^+,A_1^2{}^-$
(all $|\operatorname{Aut}|=2$), $C_1(1)\oplus C_1(3)$ ($|\operatorname{Aut}|=1$) and
$F_1$ ($|\operatorname{Aut}|=6$). For order $8$ there are four classes:
$\Delta_3^1,\Delta_3^2$ (both $|\operatorname{Aut}|=2$) and $C_1(1)^3,C_1(3)^3$
(both $|\operatorname{Aut}|=6$). There are **no** exponent-$2$ forms of order
$\ge16$ with $|\operatorname{Aut}|=2$ (indeed for every $n\ge4$ one has
$|\operatorname{Aut}|\ge4$; at $n=4$ the minimum is $8$, exhaustively checked over
all $7168$ nondegenerate forms).

### 19.2 Proof

Write $A=(\mathbb Z/2)^n$. Since $4q(x)=q(2x)=0$, $q$ takes values in
$\frac14\mathbb Z/\mathbb Z$; the polar form $\beta(x,y)=2b(x,y)\bmod2$ is a
nondegenerate symmetric $\mathbb F_2$-bilinear form. Put
$\lambda(x)=2q(x)\in\mathbb F_2$. Then $\lambda$ is linear and
$\beta(x,x)=\lambda(x)$. There are two cases.

- **$\lambda=0$ (alternating $\beta$).** Then $q$ takes values in $\{0,\frac12\}$ and
  $\operatorname{Aut}(A,q)=O^\pm(2m,2)$ for $n=2m$. For $m=1$,
  $|O^+(2,2)|=2$ (the hyperbolic form $H_2$) and $|O^-(2,2)|=6$ (the anisotropic
  form $F_1$); for $m\ge2$ the orders are at least $72$ and $120$, never $2$.
- **$\lambda\ne0$ (nonalternating $\beta$).** Every nonalternating nondegenerate
  symmetric bilinear form over $\mathbb F_2$ is isometric to the dot product
  $I_n$. Choosing an orthonormal basis $e_1,\dots,e_n$, one has
  $q(e_i)\in\{\frac14,\frac34\}$ and $b(e_i,e_j)=0$ for $i\ne j$, so $q$ is
  determined by $r=\#\{i:q(e_i)=\frac34\}\in\{0,\dots,n\}$. The permutations of
  coordinates with equal values give $S_r\times S_{n-r}\subseteq
  \operatorname{Aut}(A,q)$, of order $r!(n-r)!\ge4$ for $n\ge4$ (and the full
  check at $n=4$ gives minimum $8$). For $n=1$ the automorphism group is trivial;
  for $n=2$, $O(I_2)=S_2$ gives $A_1^2{}^+$ ($r=0$), $A_1^2{}^-$ ($r=2$) and
  $C_1(1)\oplus C_1(3)$ ($r=1$, Aut trivial); for $n=3$, $O(I_3)\cong S_3$ gives
  $\Delta_3^1$ ($r=1$) and $\Delta_3^2$ ($r=2$) with Aut $S_2$ of order $2$, and
  the constant forms $r=0,3$ with Aut $S_3$ of order $6$.

The exact certificate exhaustively enumerates all nondegenerate forms on
$(\mathbb Z/2)^n$ for $n\le3$ and all $7168$ forms at $n=4$, and computes the
automorphism orders by exact enumeration.

### 19.3 Realising lattices and consequences for $Q=C_2$

Explicit even lattices realising the five forms (computed exactly from their Gram
matrices, with discriminant groups, value distributions, signatures and Gauss sums
verified):

| form | lattice | Gram matrix | rank | signature |
|---|---|---|---|---|
| $H_2$ | $D_8$ / $2U$ | Cartan $D_8$ / $\begin{pmatrix}0&2\\2&0\end{pmatrix}$ | $8$ / $2$ | $(8,0)$ / $(1,1)$ |
| $A_1^2{}^{+}$ | $A_1^2$ | $\operatorname{diag}(2,2)$ | $2$ | $(2,0)$ |
| $A_1^2{}^{-}$ | $D_6$ | Cartan $D_6$ | $6$ | $(6,0)$ |
| $\Delta_3^1$ | $A_1^2\oplus E_7$ / $\operatorname{diag}(2,2,-2)$ | — | $9$ / $3$ | $(9,0)$ / $(2,1)$ |
| $\Delta_3^2$ | $A_1\oplus D_6$ / $\operatorname{diag}(2,-2,-2)$ | — | $7$ / $3$ | $(7,0)$ / $(1,2)$ |

Their minimal positive-definite ranks are $8,2,6,9,7$ respectively.

**Consequence for Q1.** Combined with §18.2: for $Q=C_2$ the cases with $A_L$ not
exponent $2$ split automatically (via $-I$); the $H_2$ case splits for every
lattice with surjective $\pi$; and the only remaining exponent-$2$ forms with
$|\operatorname{Aut}|=2$ are $A_1^2{}^\pm$ (order $4$) and $\Delta_3^1,\Delta_3^2$
(order $8$). All five forms occur for definite and indefinite lattices, and the
explicit models above split by coordinate swap, $A_1$ swap or the $D_6$ diagram
involution. The classification of all lattices in the genera and the splitting
question for the remaining four forms are the object of the companion directions. The
rank-$10$ and rank-$14$ genera of $A_1^2{}^\pm$ are classified in §20, and the indefinite
genera of $\Delta_3^1,\Delta_3^2$ (each indefinite genus is a single class, and every such
lattice splits) in §21; the definite genera of $\Delta_3^1,\Delta_3^2$ in ranks $7,9,15$
are classified in §23 (ranks $7,9$ split completely; rank $15$ has nine classes, one
non-surjective), while ranks $17,23$ and higher and the higher-rank definite
$A_1^2{}^\pm$ genera stay open.

**Files.** `.ultramath/smxqjlyks/m1/report.md`; scripts `certify_d1.py`,
`verify_n4.py` and `.out` certificates. All checks exit $0$.

## 20. Addendum: Q1 — the definite rank-$10$ and rank-$14$ $A_1^2{}^{\pm}$ genera classified (swarm `smxqn0kls`, m1)

Swarm `smxqn0kls` (2 members, model `deepseek/deepseek-v4.1-flash`, 100 steps/member,
400 min) addressed the definite rank-$10$ ($A_1^2{}^{+}$) and rank-$14$
($A_1^2{}^{-}$) cases left open in §18.2 and §19.3. Accepted report: **m1**
(direction d2, the structural splitting criterion; its report also contains the complete
enumeration and mass certification of direction d1, which was assigned to m2; m2
independently confirmed the classification and splitting in a second report, see §22).
All computations below were rerun by the coordinator: `sage certify_all.sage`,
`sage neighbor_enum.sage`, `sage mass_checks.sage`,
`sage other_glue.sage`, `sage genus_symbols.sage` all exit $0$ and reproduce the tables.

### 20.1 Classification theorem

**Theorem.** Let $L$ be an even positive definite lattice of determinant $4$ whose
discriminant form is $A_1^2{}^{+}=\{0,\frac14,\frac14,\frac12\}$ or
$A_1^2{}^{-}=\{0,\frac12,\frac34,\frac34\}$ (so $|A_L|=4$,
$\operatorname{Aut}(A_L,q_L)\cong C_2$). Then:

1. Rank $2$, $A_1^2{}^{+}$: exactly **one** class, $A_1^2$.
2. Rank $6$, $A_1^2{}^{-}$: exactly **one** class, $D_6$.
3. Rank $10$, $A_1^2{}^{+}$: exactly **two** classes, $D_{10}$ and $E_8\oplus A_1^2$.
4. Rank $14$, $A_1^2{}^{-}$: exactly **four** classes, $D_{14}$, $E_8\oplus D_6$,
   $E_7\oplus E_7$, and $L_{12}$, the index-$2$ even overlattice of
   $D_{12}\oplus A_1\oplus A_1$ glued by the isotropic class $(s,1,1)$
   (explicit Gram matrix below).

| lattice $L$ | rank | root system $R(L)$ (\#roots) | $A_L$ | $|O(L)|$ | $|O_\#(L)|$ | $|O(L)|/|O_\#(L)|$ | section |
|---|---:|---|---|---:|---:|---:|---|
| $A_1^2$ | 2 | $A_1\oplus A_1$ (4) | $A_1^2{}^{+}$ | $8$ | $4$ | 2 | coordinate swap |
| $D_6$ | 6 | $D_6$ (60) | $A_1^2{}^{-}$ | $46\,080$ | $23\,040$ | 2 | odd sign change |
| $D_{10}$ | 10 | $D_{10}$ (180) | $A_1^2{}^{+}$ | $3\,715\,891\,200$ | $1\,857\,945\,600$ | 2 | odd sign change |
| $E_8\oplus A_1^2$ | 10 | $E_8\oplus A_1\oplus A_1$ (244) | $A_1^2{}^{+}$ | $5\,573\,836\,800$ | $2\,786\,918\,400$ | 2 | $A_1$-factor swap |
| $D_{14}$ | 14 | $D_{14}$ (364) | $A_1^2{}^{-}$ | $1\,428\,329\,123\,020\,800$ | $714\,164\,561\,510\,400$ | 2 | odd sign change |
| $E_8\oplus D_6$ | 14 | $E_8\oplus D_6$ (300) | $A_1^2{}^{-}$ | $32\,105\,299\,968\,000$ | $16\,052\,649\,984\,000$ | 2 | $D_6$ odd sign change |
| $E_7\oplus E_7$ | 14 | $E_7\oplus E_7$ (252) | $A_1^2{}^{-}$ | $16\,855\,282\,483\,200$ | $8\,427\,641\,241\,600$ | 2 | $E_7$-factor swap |
| $L_{12}$ | 14 | $D_{12}\oplus A_1\oplus A_1$ (268) | $A_1^2{}^{-}$ | $7\,847\,962\,214\,400$ | $3\,923\,981\,107\,200$ | 2 | $A_1$-factor swap $\tau_2$ |

**The gluing $L_{12}$.** Write $C(D_n)$ for the $D_n$ Cartan matrix, $e$ a generator of
one $A_1$, and let $w=\lambda_{12}+\frac e2+\frac f2$ in $D_{12}^\vee\oplus\mathbb Q e\oplus\mathbb Q f$
($\lambda_{12}$ the spinor fundamental weight, $\lambda_{12}^2=3$), so $w^2=4$. In the
basis $(\alpha_1,\dots,\alpha_{12},e,w)$ the Gram matrix is
$$G(L_{12})=\begin{pmatrix}C(D_{12})&0&\varepsilon\\0^{\mathsf T}&2&1\\\varepsilon^{\mathsf T}&1&4\end{pmatrix},
\qquad \varepsilon=(0,\dots,0,1)^{\mathsf T},$$
i.e. $(\alpha_i,\alpha_j)$ is the $D_{12}$ Cartan form, $(\alpha_i,e)=0$,
$(\alpha_i,w)=\delta_{i,12}$, $e^2=2$, $w^2=4$, $(e,w)=1$; its determinant is $4$, the
diagonal is even and it is positive definite. In $A_R=A_{D_{12}}\oplus C_1(1)\oplus C_1(1)$
for $R=D_{12}\oplus A_1\oplus A_1$ the nonzero isotropic elements are exactly
$(d,1,1)$ with $d\in A_{D_{12}}\setminus\{0\}$: gluing by the vector class $v$ gives
$D_{14}$ (extra roots, $364$ roots), gluing by the spinor class $s=\lambda_{12}$ (or
$c=s+v$) gives $L_{12}$ (no extra roots, $268$ roots).

**Completeness and mass.** The genus of an even lattice is determined by its signature
and discriminant form, so each rank carries a single genus; all eight lattices have the
same $2$-adic genus symbol per rank ($[2^2]_2$, $1^4[2^2]_6$, $1^8[2^2]_2$,
$1^{12}[2^2]_6$ for ranks $2,6,10,14$). Kneser $p$-neighbour enumeration
(`neighbor_enum.sage`: $p=3$ in ranks $6,10,14$ from the seeds $D_r$, $E_8\oplus A_1^2$,
$E_8\oplus D_6$; $p=5$ in rank $2$) reproduces exactly these lists. The Smith–Minkowski–Siegel
mass formula (Conway–Sloane form, `QuadraticForm.conway_mass()`, exact rationals) gives:

| form / rank | genus mass $m$ | classes | $\sum 1/|O(L)|$ |
|---|---:|---:|---:|
| $A_1^2{}^{+}$, rank 2 | $1/8$ | 1 | $1/8$ |
| $A_1^2{}^{-}$, rank 6 | $1/46\,080$ | 1 | $1/46\,080$ |
| $A_1^2{}^{+}$, rank 10 | $1/2\,229\,534\,720$ | 2 | $\frac1{3\,715\,891\,200}+\frac1{5\,573\,836\,800}=\frac1{2\,229\,534\,720}$ |
| $A_1^2{}^{-}$, rank 14 | $\dfrac{42\,151}{192\,824\,431\,607\,808\,000}$ | 4 | $\frac1{1\,428\,329\,123\,020\,800}+\frac1{32\,105\,299\,968\,000}+\frac1{16\,855\,282\,483\,200}+\frac1{7\,847\,962\,214\,400}=\frac{42\,151}{192\,824\,431\,607\,808\,000}$ |

The root counts $4$; $60$; $180,244$; $364,300,252,268$ are distinct within each rank, so
the classes are pairwise non-isometric; the reciprocal-order sum already equals the total
genus mass, so no further class exists. The mass routine was sanity-checked on
$E_8$ ($1/696\,729\,600$), $D_8$ ($1/10\,321\,920$) and $D_6$ (`mass_checks.sage`).

### 20.2 Splitting for all eight classes

**Structural criterion.** Let $L$ be an even positive definite lattice, $R=R(L)$ its full
root lattice (generated by all roots) and $H=L/R\subset A_R=R^\vee/R$ the glue subgroup.
Every isometry of $L$ preserves $R$ (roots are intrinsic), and an isometry of $R$ mapping
$H$ to itself preserves $L=\{x\in R^\vee:x\bmod R\in H\}$. Hence
$$O(L)\cong\operatorname{Stab}_{O(R)}(H).$$
Root reflections act trivially on $R^\vee/R$, so $W(R)\subseteq O_\#(L)$, and
$$O(L)/W(R)\cong\operatorname{Stab}_{\operatorname{Out}(R)}(H),\qquad
\operatorname{Out}(R):=\operatorname{Aut}(R)/W(R).$$
If $\operatorname{Stab}_{\operatorname{Out}(R)}(H)=\langle\tau\rangle\cong C_2$ and
$\tau$ acts nontrivially on $A_L=H^\perp/H$, then $\pi:O(L)\to\operatorname{Aut}(A_L,q_L)\cong C_2$
is surjective, $O_\#(L)=W(R)$, and the extension splits with section $\tau$.

This criterion is verified for all eight classes: $\operatorname{Out}(D_n)\cong C_2$
(odd sign change, $n\ge5$), $\operatorname{Out}(E_7)=\operatorname{Out}(E_8)=1$,
$\operatorname{Out}(A_1^2)\cong S_2$. For $L_{12}$,
$\operatorname{Out}(R)=\operatorname{Out}(D_{12})\times\operatorname{Out}(A_1^2)=C_2\times S_2$,
generated by $\tau_1$ (odd sign change on $D_{12}$, swapping the spinor classes $s,c$ and
fixing $v$) and $\tau_2$ (swap of the two $A_1$ factors); since
$h=(s,1,1)\mapsto(c,1,1)\ne h$ under $\tau_1$ and $h\mapsto h$ under $\tau_2$, the
stabiliser is exactly $\langle\tau_2\rangle$.

**Explicit sections.** For each class `certify_all.sage` checks exactly
$M^{\mathsf T}GM=G$, $M^2=I$, and that $M$ acts nontrivially on the four classes of
$A_L$ (it swaps the two elements of value $1/4$, respectively $3/4$, and fixes $0$ and
the value-$1/2$ class):
- $A_1^2$: swap the two coordinates, $\begin{pmatrix}0&1\\1&0\end{pmatrix}$.
- $D_n$ ($n=6,10,14$): in $D_n=\{x\in\mathbb Z^n:\sum x_i\in2\mathbb Z\}$, the odd sign
  change $\operatorname{diag}(-1,1,\dots,1)$; its matrix in the simple-root basis is
  integral, an isometry and an involution.
- $E_8\oplus A_1^2$: identity on $E_8$, swap of the two $A_1$ factors.
- $E_8\oplus D_6$: identity on $E_8$, odd sign change on $D_6$.
- $E_7\oplus E_7$: swap the two $E_7$ summands.
- $L_{12}$: $\tau_2$ acts by $\tau_2(\alpha_i)=\alpha_i$ ($i\le12$), $\tau_2(w)=w$,
  $$\tau_2(e)=2w-e-\sum_{i=1}^{12}c_i\alpha_i,\qquad
  (c_1,\dots,c_{12})=(1,2,3,4,5,6,7,8,9,10,5,6)$$
  (the coordinates of $2\lambda_{12}$), corresponding to $e\mapsto f$; on
  $A_L=H^\perp/H=\{0,[(0,1,1)]\ (q=\tfrac12),\ [(v,1,0)]\ (q=\tfrac34),\
  [(v,0,1)]\ (q=\tfrac34)\}$ it swaps the last two classes.

**Consequence for Q1.** In the two definite genera of the problem there is **no
non-surjective and no non-split class**: all eight classes have surjective $\pi$,
$O_\#(L)=W(R(L))$ and a splitting section. Together with §18.2 and §19 the definite
classification of $A_1^2{}^{\pm}$ now covers ranks $2,6,10,14$: one class in ranks
$2,6$, two in rank $10$ ($A_1^2{}^{+}$), four in rank $14$ ($A_1^2{}^{-}$). Ranks
$18$ ($A_1^2{}^{+}$), $22$ ($A_1^2{}^{-}$) and higher remain open (the indefinite
genera of $\Delta_3^1,\Delta_3^2$ are settled in §21; their definite genera remain open).

**Files.** `.ultramath/smxqn0kls/m1/report.md`; scripts `certify_all.sage`,
`neighbor_enum.sage`, `mass_checks.sage`, `other_glue.sage`, `genus_symbols.sage`,
`print_gram.sage`, `gram_matrices.txt` and `.out` certificates. All checks exit $0$.

## 21. Addendum: Q1 — the indefinite genera of $\Delta_3^1,\Delta_3^2$ and splitting (swarm `smxqnfraj`, m1)

Swarm `smxqnfraj` (2 members, model `deepseek/deepseek-v4.1-flash`, 100 steps/member,
400 min) addressed the two remaining exponent-$2$ forms with $|\operatorname{Aut}|=2$
left open in §18.2/§19.3, namely
$$\Delta_3^1=((\mathbb Z/2)^3,\ 0^3,(\tfrac14)^3,\tfrac12,\tfrac34)\ \ (c=1),\qquad
\Delta_3^2=-\Delta_3^1=((\mathbb Z/2)^3,\ 0^3,\tfrac14,\tfrac12,(\tfrac34)^3)\ \ (c=7),$$
with $\operatorname{Aut}(A_L,q_L)\cong C_2$. Accepted report: **m1** (direction d1:
indefinite genus/signature classification and splitting; direction d2, the definite-side
classification, is assigned to m2 and was still running when this section was written).
All computations below were rerun by the coordinator: `./run_all.sh` in
`.ultramath/smxqnfraj/m1/` executes `certify_forms.py`, `certify_models.py`,
`certify_splitting.py`, `certify_kneser.py`; all exit $0$ and reproduce the outputs.

### 21.1 Existence: the realized signatures

**Theorem 1 (existence).** Let $(A,q)$ be $\Delta_3^1$ ($c=1$) or $\Delta_3^2$ ($c=7$).
An even lattice of signature $(t_+,t_-)$ with discriminant form $(A,q)$ exists if and only if
$$t_+,t_-\in\mathbb Z_{\ge0},\qquad t_++t_-\ge3,\qquad t_+-t_-\equiv c(A,q)\pmod8.$$
In particular the rank is odd and at least $3$.

*Proof.* Necessity: $\ell_2(A)=3$ forces $\operatorname{rank}L\ge3$, and Milgram's
congruence gives $t_+-t_-\equiv c\pmod8$. Sufficiency: use Nikulin's existence theorem
(Nikulin 1979, Thm.~1.10.1; Brandhorst–Sonel–Veniani arXiv:2003.08914, Thm.~3.5), which
requires the conditions $A(t_+-t_-)$ (signature congruence), $B(t_+,t_-)$ at odd primes,
and $C(t_++t_-)$ at $p=2$: $\ell_2(q)\le t_++t_-$, with a determinant condition only if
equality holds **and** $q$ is even. Here $\ell_p(q)=0$ for odd $p$; $\ell_2(q)=3$; and in
Nikulin's $\mathbb Q/2\mathbb Z$ normalization
$$2\Delta_3^1\cong u_1\oplus w_{2,1}^1,\qquad 2\Delta_3^2\cong u_1\oplus w_{2,1}^3,
\qquad\text{i.e.}\qquad
\Delta_3^1\cong H_2\oplus C_1(1),\quad \Delta_3^2\cong H_2\oplus C_1(3),$$
so both forms are **odd** and the equality case $t_++t_-=3$ carries no determinant
condition (explicitly certified in `certify_forms.py`). The two rank-$3$ signatures are
realized by $\operatorname{diag}(2,2,-2)$ and $\operatorname{diag}(2,-2,-2)$; for rank
$\ge5$ all conditions hold automatically. Ranks $4,6,8,\dots$ are excluded because
$t_+-t_-\equiv t_++t_-\pmod2$ while $c$ is odd. $\square$

### 21.2 Explicit models and uniqueness of the indefinite genus

The base blocks (all even, checked exactly in `certify_models.py`) are:

| lattice | rank | signature | $\det$ | $A_L$ | $c$ |
|---|---:|---:|---:|---|---:|
| $\operatorname{diag}(2,2,-2)$ | 3 | $(2,1)$ | $-8$ | $\Delta_3^1$ | 1 |
| $\operatorname{diag}(2,-2,-2)$ | 3 | $(1,2)$ | $8$ | $\Delta_3^2$ | 7 |
| $A_1\oplus D_6$ | 7 | $(7,0)$ | $8$ | $\Delta_3^2$ | 7 |
| $-A_1\oplus(-D_6)$ | 7 | $(0,7)$ | $-8$ | $\Delta_3^1$ | 1 |
| $A_1^2\oplus E_7$ | 9 | $(9,0)$ | $8$ | $\Delta_3^1$ | 1 |
| $-A_1^2\oplus(-E_7)$ | 9 | $(0,9)$ | $-8$ | $\Delta_3^2$ | 7 |

together with the even unimodular blocks $U$ (signature $(1,1)$), $E_8$ ($(8,0)$) and
$-E_8$ ($(0,8)$), which do not change $(A_L,q_L)$.

**Models for every signature.** For $\Delta_3^1$ and an indefinite signature $(t_+,t_-)$
($t_+,t_->0$, $t_+-t_-\equiv1\pmod8$):
- if $t_+=1$, then $t_-=8m$ ($m\ge1$) and
  $$L\cong(-A_1\oplus(-D_6))\oplus U\oplus(-E_8)^{m-1};$$
- if $t_+\ge2$, put $q=(t_+-t_--1)/8$:
  - $q\ge0$: $L\cong\operatorname{diag}(2,2,-2)\oplus U^{\,t_--1}\oplus E_8^{\,q}$;
  - $q<0$, $m=-q$: $L\cong\operatorname{diag}(2,2,-2)\oplus U^{\,t_+-2}\oplus(-E_8)^{m}$.

For $\Delta_3^2$ take the negatives of the $\Delta_3^1$ models of signature $(t_-,t_+)$.
The definite signatures are realized as well: for $\Delta_3^1$,
$A_1^2\oplus E_7\oplus E_8^a$ has signature $(9+8a,0)$ and
$(-A_1\oplus(-D_6))\oplus(-E_8)^a$ has signature $(0,7+8a)$; for $\Delta_3^2$,
$A_1\oplus D_6\oplus E_8^a$ has signature $(7+8a,0)$ and
$(-A_1^2\oplus(-E_7))\oplus(-E_8)^a$ has signature $(0,9+8a)$. These cover all definite
signatures allowed by Theorem 1 (`certify_models.py` checks all $136$ indefinite
signatures of ranks $3\le n\le33$ and all definite signatures through rank $33$).

**Theorem 2 (indefinite genus is a single class).** For each $\Delta_3^i$ and each
indefinite signature $(t_+,t_-)$ satisfying Theorem 1, the genus (signature plus
discriminant form) contains exactly one isometry class.

*Proof.* Nikulin's uniqueness theorem (Nikulin 1979, Thm.~1.14.2; BSV Thm.~3.6): an even
indefinite lattice $T$ is alone in its genus if (a) $\operatorname{rank}T\ge
\ell_p(q(T))+2$ for every $p\ne2$, and (b) if $\operatorname{rank}T=\ell_2(q(T))$ then
$q(T)\cong u_1\oplus q'$ or $q(T)\cong v_1\oplus q'$. Here $\ell_p(q)=0$ for odd $p$, so
(a) is automatic in rank $\ge2$; for rank $\ge5$ we have $\operatorname{rank}>3=\ell_2(q)$,
so (b) is vacuous; and at rank $3=\ell_2(q)$ condition (b) holds because
$\Delta_3^1\cong H_2\oplus C_1(1)=u_1\oplus w_{2,1}^1$ and
$\Delta_3^2\cong H_2\oplus C_1(3)=u_1\oplus w_{2,1}^3$ (in the $\mathbb Q/2\mathbb Z$
normalization). $\square$

**Classes at ranks $3,5,7$.** Every indefinite genus in these ranks is a singleton:

| form | rank | signature | unique class |
|---|---:|---|---|
| $\Delta_3^1$ | 3 | $(2,1)$ | $\operatorname{diag}(2,2,-2)$ |
| $\Delta_3^1$ | 5 | $(3,2)$ | $\operatorname{diag}(2,2,-2)\oplus U$ |
| $\Delta_3^1$ | 7 | $(4,3)$ | $\operatorname{diag}(2,2,-2)\oplus U^2$ |
| $\Delta_3^2$ | 3 | $(1,2)$ | $\operatorname{diag}(2,-2,-2)$ |
| $\Delta_3^2$ | 5 | $(2,3)$ | $\operatorname{diag}(2,-2,-2)\oplus U$ |
| $\Delta_3^2$ | 7 | $(3,4)$ | $\operatorname{diag}(2,-2,-2)\oplus U^2$ |

At rank $7$ there is in addition one definite signature for each form:
$(0,7)$ for $\Delta_3^1$, realized by $-A_1\oplus(-D_6)$, and $(7,0)$ for $\Delta_3^2$,
realized by $A_1\oplus D_6$. The definite genera are not governed by Nikulin's indefinite
uniqueness theorem and are outside the scope of this section.

### 21.3 Splitting: every indefinite lattice splits

Let $G=O(L)$, $N=O_\#(L)=\ker\pi$ and $Q=\operatorname{Aut}(A_L,q_L)=\langle\theta\rangle\cong C_2$;
a section is an involution $s\in O(L)\setminus N$ with $\pi(s)=\theta$.

**Base sections** (`certify_splitting.py` verifies $s^{\mathsf T}Gs=G$, $s^2=1$, and that
the induced permutation of the eight classes of $A_L$ equals $\theta$; in each case four
of the eight classes move, and $-I$ acts trivially because $A_L$ has exponent $2$):
- $\operatorname{diag}(2,2,-2)$, $A_L=\Delta_3^1$ with basis $x_i=e_i/2$ of values
  $(\frac14,\frac14,\frac34)$: $s_1$ swaps $e_1\leftrightarrow e_2$ (the reflection in
  $e_1-e_2$), inducing $x_1\leftrightarrow x_2$, $x_3\mapsto x_3$.
- $\operatorname{diag}(2,-2,-2)$, $A_L=\Delta_3^2$ with values $(\frac14,\frac34,\frac34)$:
  $s_2$ swaps $e_2\leftrightarrow e_3$, inducing $x_2\leftrightarrow x_3$.
- $A_1\oplus D_6$ ($\Delta_3^2$; and the same matrix on $-A_1\oplus(-D_6)$, $\Delta_3^1$):
  identity on $A_1$ and the diagram involution $\alpha_5\leftrightarrow\alpha_6$ of $D_6$.
- $A_1^2\oplus E_7$ ($\Delta_3^1$; and on $-A_1^2\oplus(-E_7)$, $\Delta_3^2$): swap the
  two $A_1$ factors and fix $E_7$.

**Propagation.** If $s$ is a section for $L$ and $M$ is even unimodular ($U$, $E_8$,
$-E_8$, or an orthogonal sum), then $s\oplus\operatorname{id}_M$ is an involution in
$O(L\oplus M)$ acting as $s$ on $A_{L\oplus M}\cong A_L\oplus0$.

**Theorem 3 (all indefinite lattices split).** Let $L$ be an indefinite even lattice with
$A_L\cong\Delta_3^1$ or $A_L\cong\Delta_3^2$. Then $\pi:O(L)\to\operatorname{Aut}(A_L,q_L)\cong C_2$
is surjective, the extension $1\to O_\#(L)\to O(L)\to C_2\to1$ splits, and
$[O(L):O_\#(L)]=2$. In particular there is no non-surjective or non-split indefinite
lattice with discriminant form $\Delta_3^1$ or $\Delta_3^2$.

*Proof.* By Theorem 2, $L$ is isometric to the unique model of its signature from §21.2.
Each such model is an orthogonal sum of one of the base models above (carrying a section)
and copies of $U,E_8,-E_8$; extending the base section by the identity gives a section on
the model, and conjugation by an isometry carries it to any isometric lattice. The
certificate checks the sections explicitly for all signatures of rank $\le17$. $\square$

### 21.4 The rank-$3$ orthogonal groups, infinite sections, and the Kneser–GHS range

- **Infinite $O(L)$ and infinitely many sections.** For $L_1=\operatorname{diag}(2,2,-2)$
  the vectors $v_b=(1,b,b)$ ($b\in\mathbb Z$) have $v_b^2=2$, and the reflections
  $\sigma_{v_b}(x)=x-(x,v_b)v_b$ are integral and lie in $O_\#(L_1)$ (since
  $(x,v_b)\in\mathbb Z$ for $x\in L_1^\vee$). The product
  $P=\sigma_{(1,0,0)}\sigma_{(1,1,1)}=\begin{pmatrix}1&2&-2\\-2&-1&2\\-2&-2&3\end{pmatrix}$
  lies in $O_\#(L_1)$ and is unipotent: $P-I$ is nonzero with $(P-I)^3=0$, so $P$ has
  infinite order. The conjugates $P^ks_1P^{-k}$ ($k=0,\dots,5$) are pairwise distinct
  sections; thus the rank-$3$ class has infinitely many sections even though $Q=C_2$.
  The same holds for $\operatorname{diag}(2,-2,-2)\cong-\operatorname{diag}(2,2,-2)$
  (after permuting coordinates).
- **Comparison with (K) of §16.** For the balanced families
  $\operatorname{diag}(2,2,-2)\oplus U^k$ and $\operatorname{diag}(2,-2,-2)\oplus U^k$
  one has $\operatorname{rank}_2=2k$ and $\operatorname{rank}_3=3+2k$. Hence (K)
  ($U^2$, $\operatorname{rank}_2\ge6$, $\operatorname{rank}_3\ge5$) fails at ranks
  $3,5,7$ ($k=0,1,2$) and holds at rank $9$ ($k=3$: $\operatorname{rank}_2=6$,
  $\operatorname{rank}_3=9$) and after adding $E_8$ or $-E_8$. The boundary signatures
  $(1,8)$ of $\Delta_3^1$ and $(8,1)$ of $\Delta_3^2$ cannot contain $U^2$ for signature
  reasons (their rank-$9$ models have $\operatorname{rank}_2=6$,
  $\operatorname{rank}_3=9$). Splitting in ranks $3,5,7$ and in these boundary signatures
  is therefore proved by the explicit sections above, not by the Kneser–Eichler criterion;
  it is consistent with §16 in the (K)-range.

**Consequence for Q1.** For $Q=C_2$ the exponent-$2$ forms of order $4$ are settled:
$A_1^2{}^\pm$ in definite ranks $2,6,10,14$ (§18.2, §20) and all indefinite lattices of
$A_1^2{}^\pm$ split; $\Delta_3^1,\Delta_3^2$ have every indefinite genus a singleton
class and every indefinite lattice splits (§21). The definite genera of
$\Delta_3^1,\Delta_3^2$ in ranks $7,9,15$ are classified in §23 (ranks $7,9$ all split;
rank $15$ has nine classes, one non-surjective); ranks $17,23$ and higher, and the
definite $A_1^2{}^\pm$ genera in ranks $18,22$ and above, remain open.

**Files.** `.ultramath/smxqnfraj/m1/report.md`; scripts `qflib.py`, `lattice_defs.py`,
`certify_forms.py`, `certify_models.py`, `certify_splitting.py`, `certify_kneser.py`,
`run_all.sh` and `.out` certificates. All checks exit $0$.

## 22. Addendum: Q1 — independent confirmation of the rank-$10$/$14$ $A_1^2{}^{\pm}$ classification (swarm `smxqn0kls`, m2)

The second accepted report of swarm `smxqn0kls` (**m2**, direction d1) independently
reproduces the complete classification and splitting of §20 by a different construction:
a different basis of the glued lattice, its own exact Gram matrix, exhaustive
$p=3$ Kneser-neighbor orbit computations, and its own explicit involution matrices. The
swarm has now ended solved with two accepted solutions (m1 = §20, m2 = this section). The
coordinator reran `sage certify_all.sage` and `sage neighbor_orbits.sage <name>` for all
six classes: exit 0, all assertions and summaries reproduced.

### 22.1 The same eight classes, in a different glue basis

The class lists and masses are exactly those of §20:
rank $2$: $A_1^2$; rank $6$: $D_6$; rank $10$ ($A_1^2{}^{+}$): $D_{10}$, $E_8\oplus A_1^2$
(mass $1/2\,229\,534\,720$); rank $14$ ($A_1^2{}^{-}$): $D_{14}$, $E_8\oplus D_6$,
$E_7\oplus E_7$, $L_4$ (mass $42\,151/192\,824\,431\,607\,808\,000$). The root systems are
again $A_1^2$ (4 roots), $D_6$ (60), $D_{10}$ (180), $E_8\oplus A_1\oplus A_1$ (244),
$D_{14}$ (364), $E_8\oplus D_6$ (300), $E_7\oplus E_7$ (252),
$D_{12}\oplus A_1\oplus A_1$ (268), pairwise distinct in each rank.

Here $L_4$ is the same lattice as $L_{12}$ of §20. In the SNF coordinates
$A_R\cong(\mathbb Z/2)^4$ of $R=D_{12}\oplus A_1\oplus A_1$, the nonzero isotropic classes
are $(0,1,1,1)$, $(1,0,1,1)$ and $(1,1,1,1)$: the first two glue to $L_4$
($\cong L_{12}$), the third gives $D_{14}$ (acquires extra roots; checked by exact global
isometry). The explicit glue vector in the SNF basis of $R^*$ is
$$x_0=(\tfrac12,1,\tfrac32,2,\tfrac52,3,\tfrac72,4,\tfrac92,5,\tfrac52,3,\tfrac12,\tfrac12),$$
and in the basis $(x_0,\alpha_1,\dots,\alpha_{12},e)$ the Gram matrix has first row
$$(4,-1,1,-1,1,-1,1,-1,1,-1,1,0,1,1)$$
and remaining $13\times13$ block the Cartan matrix of $D_{12}\oplus A_1$ (the full
$14\times14$ matrix is printed in `.ultramath/smxqn0kls/m2/certify_all.out`). It is even,
positive definite,
determinant $4$, root system $D_{12}\oplus A_1\oplus A_1$, and
$|O(L_4)|=7\,847\,962\,214\,400$, matching §20.

The rank-14 reciprocal-order decomposition is
$$\frac{135+6006+11440+24570}{192\,824\,431\,607\,808\,000}
=\frac{42\,151}{192\,824\,431\,607\,808\,000},$$
and the rank-10 identity is
$\frac1{3\,715\,891\,200}+\frac1{5\,573\,836\,800}=\frac1{2\,229\,534\,720}$; the Conway–Sloane
mass routine gives the same genus masses as in §20 (and the standard mass times the
$2$-adic ratio $1/4$).

### 22.2 Exhaustive $p=3$ neighbor orbits

`neighbor_orbits.sage` computes all $O(L)$-orbits on $L/3L\setminus0$ (via GAP
`OrbitsDomain`), forms one $3$-neighbor per isotropic orbit, and identifies every neighbor
by exact global isometry against the certified classes:

| class | $O(L)$-orbits on $(\mathbb F_3^n\setminus0)$ | isotropic orbits | $3$-neighbor classes (multiplicity) |
|---|---:|---:|---|
| $D_{10}$ | 10 | 3 | $D_{10}$ (2), $E_8\oplus A_1^2$ (1) |
| $E_8\oplus A_1^2$ | 14 | 4 | $E_8\oplus A_1^2$ (3), $D_{10}$ (1) |
| $D_{14}$ | 14 | 4 | $D_{14}$ (2), $E_8\oplus D_6$ (1), $L_4$ (1) |
| $E_8\oplus D_6$ | 34 | 11 | $E_8\oplus D_6$ (7), $E_7\oplus E_7$ (1), $L_4$ (2), $D_{14}$ (1) |
| $E_7\oplus E_7$ | 20 | 7 | $E_7\oplus E_7$ (5), $E_8\oplus D_6$ (1), $L_4$ (1) |
| $L_4$ | 41 | 13 | $L_4$ (9), $E_8\oplus D_6$ (2), $E_7\oplus E_7$ (1), $D_{14}$ (1) |

Thus the $p=3$ neighbor graph is closed and connected on the four rank-$14$ classes, and
separately on the rank-$10$ pair. (The saved `neighbor_orbits.out` omits the $E_8\oplus A_1^2$
run; the coordinator reran it: $14$ orbits, $4$ isotropic, neighbors $E_8\oplus A_1^2$
three times and $D_{10}$ once, so the rank-$10$ pair is connected.) Deterministic neighbor
witnesses:
$$D_{10}\xrightarrow{(0,1,0,1,0,1,0,1,0,2)}E_8\oplus A_1^2,\quad
D_{14}\xrightarrow{(0,0,1,0,1,0,1,0,1,0,1,0,0,1)}L_4,\quad
E_8\oplus D_6\xrightarrow{(0,0,0,0,0,0,1,2,1,0,1,0,0,1)}E_7\oplus E_7.$$
Together with the mass equalities this is a second, independent completeness certificate.

### 22.3 Splitting in m2's bases

For all eight classes, exactly as in §20, one has $|O(L)|=2|W(R(L))|$ (matched by Sage's
`number_of_automorphisms()`), $W(R(L))\subseteq O_\#(L)$, and an explicit integral
involution $M$ with $M^{\mathsf T}GM=G$, $M^2=I$, acting on $A_L$ as the unique nontrivial
isometry $\tau$:

- $A_1^2$: swap the two coordinates.
- $D_6,D_{10},D_{14},E_8\oplus D_6$: swap the two fork-end simple roots (indices
  $4\leftrightarrow5$ for $D_6$, $8\leftrightarrow9$ for $D_{10}$,
  $12\leftrightarrow13$ for $D_{14}$, and $12\leftrightarrow13$ in the $D_6$ block of
  $E_8\oplus D_6$); this is the diagram automorphism induced by the sign change of the
  last standard coordinate.
- $E_8\oplus A_1^2$: swap the two $A_1$ coordinates ($8\leftrightarrow9$).
- $E_7\oplus E_7$: exchange the two $E_7$ blocks, $\begin{pmatrix}0&I_7\\I_7&0\end{pmatrix}$.
- $L_4$: the $14\times14$ identity matrix except rows $13,14$ (1-based) replaced by
  $(-1,0,\dots,0,-1)$ and $(-1,0,\dots,-1,0)$ respectively; it swaps the two
  value-$\frac34$ classes of $A_{L_4}$.

Hence $\pi$ is surjective, the extension splits, and $O_\#(L)=W(R(L))$ for all eight
classes. This agrees with §20 in every particular, and the two reports use different
bases and different involution matrices.

**Files.** `.ultramath/smxqn0kls/m2/report.md`; scripts `certify_all.sage`,
`neighbor_orbits.sage` (and per-class `.out`), auxiliary scripts in `work/`. All checks
exit $0$.

## 23. Addendum: Q1 — the definite $\Delta_3^1/\Delta_3^2$ genera in ranks $7,9,15$ and the first non-surjective definite class (swarm `smxqoiwhk`, m2)

Swarm `smxqoiwhk` (2 members, model `deepseek/deepseek-v4.1-flash`, max reasoning,
100 steps/member, 360 min) addressed the definite $\Delta_3^1/\Delta_3^2$ genera left
open in §21. Accepted report: **m2** (it solves the definite classification in ranks
$7,9,15$ and includes an indefinite comparison; an independent confirmation by m1 and a
determinant-$\le128$ rank-$15$ search are in §25). The coordinator reran `generate_rank15.sage`, `generate_rank9.sage`,
`certify_rank15.sage`, `certify_small_ranks.sage` and `certify_indefinite.sage`: all exit
$0$ and reproduce the tables below.

### 23.1 Ranks $7$ and $9$

**Theorem 1 (minimal definite ranks).**
1. Positive definite even lattices of rank $7$ with $A_L\cong\Delta_3^2$: exactly one
   class, $L=A_1\oplus D_6$.
2. Positive definite even lattices of rank $9$ with $\det=8$ and $A_L\cong\Delta_3^1$:
   exactly two classes,
   $$A_1^2\oplus E_7\quad(130\text{ roots}),\qquad A_1\oplus D_8\quad(114\text{ roots}).$$
3. By negation, the negative definite rank-$7$ class for $\Delta_3^1$ is unique
   ($-(A_1\oplus D_6)$), and the negative definite rank-$9$ classes for $\Delta_3^2$ are
   exactly $-(A_1^2\oplus E_7)$ and $-(A_1\oplus D_8)$. All these classes split.

| lattice $L$ | rank | $\#\,$roots | $|O(L)|$ | $|W(R)|$ | $|O_\#(L)|$ | section |
|---|---:|---:|---:|---:|---:|---|
| $A_1\oplus D_6$ | 7 | 62 | $92\,160$ | $46\,080$ | $46\,080$ | $D_6$ diagram involution |
| $A_1^2\oplus E_7$ | 9 | 130 | $23\,224\,320$ | $11\,612\,160$ | $11\,612\,160$ | swap the two $A_1$ factors |
| $A_1\oplus D_8$ | 9 | 114 | $20\,643\,840$ | $10\,321\,920$ | $10\,321\,920$ | $D_8$ diagram involution |

For rank $7$: the genus mass is $1/92\,160=1/|O(A_1\oplus D_6)|$, and the genus symbol is
$1^4[2^3]_7$, so the class is unique. For rank $9$: the genus mass is
$17/185\,794\,560$ (genus symbol $1^6[2^3]_1$), and
$$\frac1{23\,224\,320}+\frac1{20\,643\,840}=\frac{17}{185\,794\,560};$$
the two root counts $130$ and $114$ are distinct, so the two classes are non-isometric and
exhaust the genus. (The rank-$9$ genus is therefore not a singleton.) In every case
$\operatorname{Out}(R)\cong C_2$ and $H=0$; the displayed involutions are integral
matrices satisfying $M^{\mathsf T}GM=G$, $M^2=I$, acting as the unique nontrivial isometry
on $A_L$. Direct generator checks confirm $\pi(O(L))=C_2$ and
$O_\#(L)=W(R(L))$.

### 23.2 Rank $15$: the complete definite genus

**Theorem 2 (rank $15$).** Positive definite even lattices of rank $15$ with
$A_L\cong\Delta_3^2$ (equivalently determinant $8$) form exactly **nine** isometry
classes. They were reached by $p=3$ Kneser neighbors from the seed
$A_1\oplus D_6\oplus E_8$ (genus symbol $1^{12}[2^3]_7$); the exact mass identity
$$\sum_{i=0}^{8}\frac1{|O(L_i)|}
=\frac{3\,773\,551}{385\,648\,863\,215\,616\,000}
=m_{\text{genus}},$$
where $m_{\text{genus}}$ is Sage's exact `QuadraticForm.conway_mass()` of the seed,
and the pairwise distinct root counts $182,190,270,206,174,366,302,254,238$ prove
completeness and non-isometry.

| $i$ | root system $R(L_i)$ | $\#\,$roots | $|O(L_i)|$ | $|W(R)|$ | $|\operatorname{Out}(R)|$ | $|\mathrm{Stab}|$ | $|O_\#(L)|$ | $\pi(O(L))$ | splitting |
|---:|---|---:|---:|---:|---:|---:|---:|---|---|
| 0 | $A_{13}$ + rank-$2$ $K=\begin{pmatrix}8&-2\\-2&4\end{pmatrix}$, index $7$ | 182 | $348\,713\,164\,800$ | $14!=87\,178\,291\,200$ | 2 (and $O(K)=V_4$) | 4 | $174\,356\,582\,400$ | $C_2$ | split |
| 1 | $E_7\oplus A_1^2\oplus D_6$ | 190 | $535\,088\,332\,800$ | $267\,544\,166\,400$ | 4 | 2 | $267\,544\,166\,400$ | $C_2$ | split |
| 2 | $A_1^3\oplus D_{12}$ | 270 | $15\,695\,924\,428\,800$ | $7\,847\,962\,214\,400$ | 12 | 2 | $7\,847\,962\,214\,400$ | $C_2$ | split |
| 3 | $D_4\oplus A_1\oplus D_{10}$ | 206 | $1\,426\,902\,220\,800$ | $713\,451\,110\,400$ | 12 | 2 | $713\,451\,110\,400$ | $C_2$ | split |
| 4 | $D_8\oplus A_1\oplus D_6$ | 174 | $237\,817\,036\,800$ | $237\,817\,036\,800$ | 4 | 1 | $237\,817\,036\,800$ | $1$ | **non-surjective**, non-split |
| 5 | $D_{14}\oplus A_1$ | 366 | $2\,856\,658\,246\,041\,600$ | $1\,428\,329\,123\,020\,800$ | 2 | 2 | $1\,428\,329\,123\,020\,800$ | $C_2$ | split |
| 6 | $A_1\oplus D_6\oplus E_8$ | 302 | $64\,210\,599\,936\,000$ | $32\,105\,299\,968\,000$ | 2 | 2 | $32\,105\,299\,968\,000$ | $C_2$ | split |
| 7 | $E_7^2\oplus A_1$ | 254 | $33\,710\,564\,966\,400$ | $16\,855\,282\,483\,200$ | 2 | 2 | $16\,855\,282\,483\,200$ | $C_2$ | split |
| 8 | $D_8\oplus E_7$ | 238 | $29\,964\,946\,636\,800$ | $14\,982\,473\,318\,400$ | 2 | 2 | $14\,982\,473\,318\,400$ | $C_2$ | split |

For classes $1$–$8$, $R(L_i)$ has full rank and the table entries follow from the
structural criterion: $|O(L)|=|W(R)|\,|\mathrm{Stab}_{\operatorname{Out}(R)}(H)|$, and
$\pi$ is surjective exactly when the stabiliser acts nontrivially on $A_L=H^\perp/H$.
For class $0$ the full root lattice is $R(L)=A_{13}$ of rank $13$; the orthogonal
complement is the rootless rank-$2$ lattice $K=\begin{pmatrix}8&-2\\-2&4\end{pmatrix}$
($\det K=28$), $L$ is an index-$7$ gluing of $A_{13}\oplus K$, and
$O(L)\cong\mathrm{Stab}_{O(A_{13})\times O(K)}(H)$ has order $14!\cdot4$; an explicit
section is induced by the involution $\begin{pmatrix}1&1\\0&-1\end{pmatrix}\in O(K)$
(row convention) transported to the basis of $L$.

### 23.3 The non-surjective class and splitting

**Class $4$ is non-surjective.** Here $R=D_8\oplus A_1\oplus D_6$ ($\det R=32$), and $L$
is the index-$2$ overlattice determined by the totally isotropic glue subgroup
$H=\langle h\rangle\subset A_R$ of order $2$ with
$$h=(0,\tfrac12,\tfrac12,\tfrac12,0,0,\tfrac12,0,\tfrac12,\tfrac12,0,0,\tfrac12,\tfrac12,0)$$
in simple-root coordinates. One has $|\operatorname{Out}(R)|=4$
($\operatorname{Out}(D_8)\times\operatorname{Out}(D_6)$), and the stabiliser of $H$ in
$\operatorname{Out}(R)$ is **trivial**; hence $O(L)=W(R)$ of order
$(2^7 8!)\cdot2\cdot(2^5 6!)=237\,817\,036\,800$. Since $W(R)\subseteq O_\#(L)$, this
gives $O_\#(L)=O(L)$ and $\pi(O(L))=1$. Sage's generators of $O(L)$ also act trivially
on $A_L$. Thus class $4$ is non-surjective and therefore non-split — the first such
definite class for $\Delta_3^1,\Delta_3^2$ (ranks $7$ and $9$ split completely).

**All other eight classes split.** Explicit integral involution matrices $M$ with
$M^{\mathsf T}GM=G$, $M^2=I$, acting nontrivially on $A_L$, are exhibited in the report
and certified: for classes $1$–$8$ they are the diagram-automorphism involutions or
factor swaps preserving $H$ (simple-root permutations in the certificate), and for
class $0$ the involution on $K$ described above. Hence there is **no surjective
non-split class** in rank $15$: the only obstruction occurring is non-surjectivity of
class $4$.

Taking negatives gives the complete negative definite rank-$15$ list for
$\Delta_3^1$: nine classes $-L_i$ with the same automorphism groups and splitting
behaviour, exactly one non-surjective class $-L_4$.

### 23.4 Contrast with the indefinite range, and what remains open

By §21 every indefinite genus of $\Delta_3^1$ or $\Delta_3^2$ is a singleton and every
indefinite lattice splits (the rank-$3$ base models are re-certified in
`certify_indefinite.sage`). The definite ranks $7$ and $9$ also split completely. The
first failure of surjectivity/splitting occurs in the definite rank-$15$ genus, at the
single class $4$ above; surjective non-split extensions still do not occur for these
forms. The next definite ranks are $17$ ($\Delta_3^1$ positive definite /
$\Delta_3^2$ negative definite) and $23$ ($\Delta_3^2$ positive / $\Delta_3^1$ negative);
rank $23$ already has the infinite non-surjective family of §24 (and six further primitive
rank-$23$ root systems); rank $17$ has the three full-root non-surjective classes of the
determinant-$\le128$ search in §26. The full rank-$17$ and rank-$23$ classifications
remain open.

**Files.** `.ultramath/smxqoiwhk/m2/report.md`; scripts `generate_rank15.sage`,
`generate_rank9.sage`, `certify_rank15.sage`, `certify_small_ranks.sage`,
`certify_indefinite.sage`, `structure_lib.sage`, `rank15_common.sage`, with `.out`
certificates and `gram_matrices.txt` / `sections.txt` (all checks exit $0$).

## 24. Addendum: Q1 — the non-surjective rank-$15$ class generalizes: infinite definite families in ranks $15+8j$ (swarm `smxqpbpg7`, m1)

Swarm `smxqpbpg7` (2 members, model `deepseek/deepseek-v4.1-flash`, max reasoning,
100 steps/member, 360 min) asked whether the non-surjective rank-$15$ class of §23
generalizes. Accepted report: **m1** (direction d1; m2 was still running when this section
was written). The coordinator reran `certify_family.sage`, `variant_search.sage` and
`certify_variant_families.sage`: all exit $0$ and reproduce the certificates.

### 24.1 Main infinite family

**Theorem 1.** For every $j\ge0$ put $n=8+8j$ and
$$R_j=D_n\oplus A_1\oplus D_6\qquad(\operatorname{rank}R_j=15+8j,\ \det R_j=32).$$
Let $\alpha_1,\dots,\alpha_n$ be the simple roots of $D_n$ (the two fork ends
$\alpha_{n-1},\alpha_n$ both attached to $\alpha_{n-2}$), let $\gamma$ be the $A_1$
simple root and $\beta_1,\dots,\beta_6$ those of $D_6$. Then
$$h_j=\frac12(\alpha_1+\alpha_3+\cdots+\alpha_{n-3}+\alpha_{n-1})
      +\frac12\gamma
      +\frac12(\beta_1+\beta_3+\beta_5)\in R_j^\vee$$
has order $2$ and $q(h_j)=0\bmod1$, so $H_j=\langle h_j\rangle\subset A_{R_j}$ is
totally isotropic of order $2$, and
$$L_j:=R_j+\mathbb Z h_j$$
is an even positive definite lattice of rank $15+8j$ and determinant $8$ with:
1. $R(L_j)=R_j$ and $\#\Phi(L_j)=2n(n-1)+2+60=174+240j+128j^2$;
2. $A_{L_j}\cong\Delta_3^2$;
3. $\operatorname{Out}(R_j)=\operatorname{Out}(D_n)\times\operatorname{Out}(D_6)\cong C_2\times C_2$ and
   $\operatorname{Stab}_{\operatorname{Out}(R_j)}(H_j)=1$;
4. $O(L_j)=W(R_j)$ and
   $$|O(L_j)|=(2^{n-1}n!)\cdot2\cdot(2^5 6!),\qquad \pi(O(L_j))=1.$$

Thus $L_j$ is **non-surjective** in every rank $15+8j$; its negative $-L_j$ is a
non-surjective negative definite lattice of the same rank with $A_{-L_j}\cong\Delta_3^1$.

*Proof sketch.* The roots in the three supports are pairwise orthogonal of norm $2$, so
$q(h_j)=\frac n8+\frac14+\frac34=n/8+1\equiv0\pmod1$ for $n\equiv0\pmod8$. The coset
$h_j+R_j$ has squared-norm minimum at least $n/4+1/2+3/2=(n+8)/4\ge4$ (spinor cosets of
$D_n$ and $D_6$, nontrivial coset of $A_1$), so it contains no roots. For $n=8+8j$ the
quadratic module $A_{D_n}$ has $q(s_n)=q(c_n)=n/8\equiv0$, $q(v_n)=1/2$, the same as
$A_{D_8}$, and $h_j$ corresponds to the fixed triple $(s_n,\frac12,s_6)$; hence the
quotient $H_j^\perp/H_j$ is the same $8$-element module as for $j=0$, namely
$\Delta_3^2$. Finally $\operatorname{Out}(D_n)=\langle\sigma_n\rangle$ swaps
$s_n\leftrightarrow c_n$ and fixes $v_n$, and $\operatorname{Out}(D_6)=\langle\sigma_6\rangle$
swaps $s_6\leftrightarrow c_6$; the four outer images
$(s_n,\frac12,s_6),(c_n,\frac12,s_6),(s_n,\frac12,c_6),(c_n,\frac12,c_6)$ are pairwise
distinct, so the stabiliser is trivial, $O(L_j)=W(R_j)\subseteq O_\#(L_j)$ and
$\pi(O(L_j))=1$. $\square$

Explicit certificates for $j=0,1,2$ (`certify_family.sage`, Gram matrices in
`gram_matrices_j012.txt`):

| $j$ | $n$ | rank $L_j$ | $\#\,$roots | $|O(L_j)|=|W(R_j)|$ | $|\operatorname{Out}(R_j)|$ | $|\mathrm{Stab}|$ |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 8 | 15 | 174 | $237\,817\,036\,800$ | 4 | 1 |
| 1 | 16 | 23 | 542 | $31\,592\,354\,874\,623\,262\,720\,000$ | 4 | 1 |
| 2 | 24 | 31 | 1166 | $239\,832\,503\,486\,975\,979\,736\,971\,765\,350\,400\,000$ | 4 | 1 |

For $j=0$ this is the rank-$15$ non-surjective class $4$ of §23 (in a different basis).
The family is **not** $E_8$-stabilization: $\#\Phi(L_j)=174+240j+128j^2$ whereas
$L_k\oplus E_8^{j-k}$ has $174+240j+128k^2<174+240j+128j^2$ for $j>k\ge0$, and
$R(L_j)$ has an irreducible $D_{8+8j}$ summand (no $E_8$ root component).

### 24.2 Variants and exhaustive det-$32$ searches

- **Rank $15$ det-$32$ ADE search** (`variant_search.sage`; all ADE root lattices of rank
  $15$ and determinant $32$, all order-$2$ isotropic glue classes $H$ with
  $A_L\cong\Delta_3^2$ and full root lattice): $13$ root systems, four full-root gluings.
  Only $D_8\oplus A_1\oplus D_6$ has a trivial stabiliser (the $j=0$ class); the other
  three are the split classes $1,2,3$ of §23 ($A_1^3\oplus D_{12}$,
  $A_1^2\oplus D_6\oplus E_7$, $A_1\oplus D_4\oplus D_{10}$, stabiliser size $2$). The
  rank-$15$ det-$8$ ($H=0$) check finds the four root systems
  $A_1\oplus D_6\oplus E_8$, $A_1\oplus E_7^2$, $A_1\oplus D_{14}$, $E_7\oplus D_8$
  (classes $5$–$8$), all with $|\operatorname{Out}|=|\mathrm{Stab}|=2$.
- **Rank $23$ det-$32$ ADE search:** $33$ root systems; exactly seven full-root
  trivial-stabiliser root systems:
  $$A_1\oplus D_6\oplus D_{16},\quad A_1\oplus D_8\oplus D_{14},\quad
    A_1\oplus D_{10}\oplus D_{12},\quad E_7\oplus D_6\oplus D_{10},$$
  $$E_7^2\oplus D_8\oplus A_1,\quad E_7\oplus D_{14}\oplus A_1^2,\quad
    A_1\oplus D_6\oplus D_8\oplus E_8.$$
  The last is the $E_8$-stabilization of the rank-$15$ class; the first six are new
  primitive rank-$23$ examples.
- **Four proved infinite det-$32$ families** (`certify_variant_families.sage`, certified
  examples in ranks $23$–$39$):
  1. all-$D$: $R=D_m\oplus D_n\oplus A_1$ with even $m,n\ge6$, $m+n\equiv6\pmod8$,
     $h=(\mathrm{sp}_m,\mathrm{sp}_n,\frac12)$ (ranks $15+8j$; residue types $(0,6)$ and
     $(2,4)$ mod $8$, certified by $D_6\oplus D_{16}\oplus A_1$ and
     $D_{10}\oplus D_{12}\oplus A_1$);
  2. $E_7+$two-$D$: $R=E_7\oplus D_m\oplus D_n$ with even distinct $m,n\ge6$,
     $m+n\equiv0\pmod8$, $h=(0,\mathrm{sp}_m,\mathrm{sp}_n)$ (ranks $23+8j$; certified by
     $E_7\oplus D_6\oplus D_{10}$, $E_7\oplus D_8\oplus D_{16}$,
     $E_7\oplus D_{12}\oplus D_{20}$);
  3. $E_7^2+D+A_1$: $R=E_7^2\oplus D_n\oplus A_1$, $n=8+8j$, $h=(g_{E_7},0,\mathrm{sp}_n,\frac12)$
     with $g_{E_7}$ the nonzero class of $A_{E_7}$ ($q=3/4$) (ranks $23+8j$; certified
     $n=8,16$);
  4. $A_1^2+E_7+D$: $R=A_1^2\oplus E_7\oplus D_n$, $n=14+8j$,
     $h=(\frac12,0,0,\mathrm{sp}_n)$ (ranks $23+8j$; certified $n=14,22$; at $n=6$ the
     glue coset contains roots, so it does not have full root lattice).
  In each family the glue-coset minimum is at least $4$ (except the excluded $n=6$ case),
  the outer involutions are broken by the asymmetric/glue components, so the stabiliser
  is trivial and $\pi(O(L))=1$; the discriminant form is $\Delta_3^2$ because passing
  from any even rank to $+8$ preserves $A_{D_n}$ and its outer action.
- **Adding $E_8$:** if $L$ has trivial stabiliser and full root lattice $R$, then
  $L\oplus E_8$ again has trivial stabiliser; for $L\oplus E_8^a$ with $a\ge2$ the factor
  permutations $S_a$ fix $H$ and act trivially on $A_L$, so $\pi$ remains trivial (the
  lattice is $E_8$-stabilized, not primitive).

**Search bounds.** Exhaustive: all ADE root lattices and order-$2$ isotropic glues of
determinant $32$ in ranks $15$ and $23$, and det-$8$ rank $15$ with $H=0$. Not searched:
determinant $8m^2$ with $m>2$ in ranks $23+8j$, and complete classifications at ranks
$\ge31$ beyond the proved infinite families.

### 24.3 Consequences

The non-surjective rank-$15$ class is therefore not isolated: it persists in every rank
$15+8j$ in the primitive family $D_{8+8j}\oplus A_1\oplus D_6$ (positive definite
$\Delta_3^2$, and by negation negative definite $\Delta_3^1$), and there are seven
primitive rank-$23$ root systems with trivial stabiliser. All these examples are
non-surjective (no surjective non-split class occurs among them). The full classification
of the definite rank-$23$ genus remains open; for the other residue class, the rank-$17$
full-root search of §26 finds three non-surjective classes (in the range
$\det R\le128$); §27 proves primitive rank-$17$ families in every rank $17+8j$ and
$E_8$-propagation in ranks $15+8j$. The full rank-$17$ classification remains open.

**Files.** `.ultramath/smxqpbpg7/m1/report.md`; scripts `certify_family.sage`,
`variant_search.sage`, `certify_variant_families.sage`, with `.out` certificates and
`gram_matrices_j012.txt`, `variant_glue_examples.txt` (all checks exit $0$).

## 25. Addendum: Q1 — independent confirmation of the definite rank-$7,9,15$ results and a determinant-$\le128$ rank-$15$ search (swarm `smxqoiwhk`, m1)

Swarm `smxqoiwhk` has now ended solved with two accepted solutions: m2 (§23) and **m1**
(this section). m1 independently re-derives the definite rank-$7$, rank-$9$ and rank-$15$
results (with different bases and a different certification script) and adds an
exhaustive root-lattice search in rank $15$ up to determinant $128$. The coordinator
reran `certify_rank7_9.sage`, `neighbor_rank9.sage`, `certify_rank15.sage` and
`search_rank15_det_le_128.sage`: all exit $0$ and reproduce the report.

### 25.1 Independent confirmation of ranks $7,9,15$

- **Rank $7$:** $\Delta_3^2$ positive definite has the unique class $A_1\oplus D_6$,
  mass $1/92\,160=1/|O(L)|$, splitting by the $D_6$ diagram involution; the negative is the
  unique rank-$7$ $\Delta_3^1$ class and splits.
- **Rank $9$:** $\Delta_3^1$ positive definite has exactly the two classes
  $A_1^2\oplus E_7$ ($130$ roots, $|O|=23\,224\,320$) and $A_1\oplus D_8$ ($114$ roots,
  $|O|=20\,643\,840$), with mass equality
  $\frac1{23\,224\,320}+\frac1{20\,643\,840}=\frac{17}{185\,794\,560}$; both split
  (explicit $A_1$-swap and $D_8$ diagram involution). An independent Kneser neighbour
  enumeration for both $p=3$ and $p=5$ from $A_1^2\oplus E_7$ returns the same two classes.
- **Rank $15$:** the non-surjective class is re-certified as $L_0=R+\mathbb Zh$ with
  $R=A_1\oplus D_6\oplus D_8$ and
  $h=(\frac12,\frac12,0,\frac12,0,0,\frac12,\frac12,0,\frac12,0,\frac12,0,\frac12,0)$;
  $R(L_0)=R$ ($174$ roots), $A_{L_0}\cong\Delta_3^2$,
  $|\operatorname{Out}(R)|=4$, $\operatorname{Stab}_{\operatorname{Out}(R)}(H)=1$,
  $|O(L_0)|=|W(R)|=237\,817\,036\,800$, and $\pi(O(L_0))=1$ (all simple reflections act
  trivially on $A_R$). The four split rank-$15$ classes $A_1\oplus D_6\oplus E_8$,
  $A_1\oplus D_{14}$, $A_1\oplus E_7^2$, $D_8\oplus E_7$ are also re-certified with
  explicit integral involution sections.

### 25.2 Rank-$15$ ADE root-lattice search up to determinant $128$

`search_rank15_det_le_128.sage` enumerates all ADE root-system multisets of rank $15$ with
determinant $8m^2\le128$ (i.e. $m\le4$; the script prints `num types 46`, and processes all
$46$; the report prose's "18" is a typo), all totally isotropic subgroups $H\le A_R$ of
order $m$ with $A_L=H^\perp/H\cong\Delta_3^2$, and keeps only full-root cases
$\#\Phi(L)=\#\Phi(R)$; for each it computes $\operatorname{Stab}_{\operatorname{Out}(R)}(H)$,
its action on $A_L$, and the existence of an involutive section.

Findings:
- Among all full-root cases in this range, the only class with trivial stabiliser is the
  $\operatorname{Out}(R)$-orbit of the non-surjective class $L_0$ (four subgroups $H$ in
  one orbit, all giving root system $A_1\oplus D_6\oplus D_8$, $174$ roots);
- every other full-root gluing class found in the range splits (nontrivial involution in
  the stabiliser acting nontrivially on $A_L$);
- no surjective non-split full-root class occurs in determinant $\le128$;
- many gluings produce extra roots (root count larger than that of $R$) and are not
  full-root classes for the chosen $R$; these are not used as counterexamples.

This is a bounded search, not a classification of all rank-$15$ lattices of determinant
$8m^2\le128$: root systems of rank $<15$ (rootless orthogonal complements, as in the
$A_{13}$ class $0$ of §23) and determinants $>128$ are outside it. It is consistent with
the complete determinant-$8$ rank-$15$ classification of §23 (nine classes, eight split
and the single non-surjective class $L_0$).

**Files.** `.ultramath/smxqoiwhk/m1/report.md`; scripts `certify_rank7_9.sage`,
`neighbor_rank9.sage`, `certify_rank15.sage`, `search_rank15_det_le_128.sage`,
`search_lib.sage`, `search_all_small.sage`, `lib_lattice.sage` and `.out` certificates
(all exit $0$).

## 26. Addendum: Q1 — exhaustive rank-$17$ ADE full-root gluing search for $\Delta_3^1$ up to determinant $128$ (swarm `smxqrbyrt`, m1)

Swarm `smxqrbyrt` (2 members, model `deepseek/deepseek-v4.1-flash`, max reasoning,
100 steps/member, 360 min) addresses the rank-$17$ non-surjective $\Delta_3^1/\Delta_3^2$
search. Accepted report: **m1** (direction d1, exhaustive ADE full-root gluing;
direction d2, constructive/Kneser search, was still running when this section was
written). The coordinator reran `verify_out.py`, `validate_rank15.py`,
`search_rank17.py` and `certify_fullroot.py`: all exit $0$ and reproduce the
certificates.

### 26.1 Statement and counts

**Theorem (exhaustive search).** Let $L$ be a positive definite even lattice of rank
$17$ whose full root lattice $R=R(L)$ has rank $17$ (so $R$ is an ADE root lattice) and
$\det R=8m^2\le128$ ($m\le4$), with $A_L\cong\Delta_3^1$. Then:

1. There are exactly $58$ ADE root-system multisets $R$ of rank $17$ with
   $\det R=8m^2\le128$: $4$ with $m=1$, $17$ with $m=2$, $12$ with $m=3$, $25$ with
   $m=4$.
2. Across these $58$ types there are $1088$ totally isotropic subgroups $H\le A_R$ of
   order $m$; $1080$ of them satisfy $H^\perp/H\cong\Delta_3^1$; exactly $75$ are
   full-root ($\#\Phi(L)=\#\Phi(R)$). These $75$ subgroups form exactly $14$
   $\operatorname{Out}(R)$-orbits, i.e. $14$ isometry classes in the searched range.
3. Of the $14$ classes, $11$ are surjective and split (explicit integral involution
   sections), $0$ are surjective non-split, and exactly $3$ are **non-surjective**
   ($\pi(O(L))=1$): two with trivial stabilizer and one with a stabilizer of order $2$
   acting trivially on $A_L$.

By $m$: $m=1$ gives $4$ orbits ($4$ full-root glue classes, all split); $m=2$ gives $8$
orbits ($35$ classes, two non-surjective); $m=3$ gives no full-root class; $m=4$ gives
$2$ orbits ($36$ classes, both split).

### 26.2 The $14$ full-root orbits

| orbit | $R$ | $\det R$ | $m$ | $\#\Phi$ | $|\mathrm{Out}|$ | orbit | $|\mathrm{Stab}|$ | status | $|O(L)|$ |
|---:|---|---:|---:|---:|---:|---:|---:|---|---:|
| 0 | $A_1^2\oplus E_7\oplus E_8$ | 8 | 1 | 370 | 2 | 1 | 2 | split | $16\,181\,071\,183\,872\,000$ |
| 1 | $A_1\oplus D_{16}$ | 8 | 1 | 482 | 2 | 1 | 2 | split | $2\,742\,391\,916\,199\,936\,000$ |
| 2 | $A_1\oplus D_8\oplus E_8$ | 8 | 1 | 354 | 2 | 1 | 2 | split | $14\,383\,174\,385\,664\,000$ |
| 3 | $D_{10}\oplus E_7$ | 8 | 1 | 306 | 2 | 1 | 2 | split | $10\,787\,380\,789\,248\,000$ |
| 4 | $A_1^3\oplus D_{14}$ | 32 | 2 | 370 | 12 | 6 | 2 | split | $11\,426\,632\,984\,166\,400$ |
| 5 | $A_1^3\oplus E_7^2$ | 32 | 2 | 258 | 12 | 3 | 4 | split | $269\,684\,519\,731\,200$ |
| 6 | $A_1^2\oplus D_8\oplus E_7$ | 32 | 2 | 242 | 4 | 4 | 1 | **non-surjective** | $59\,929\,893\,273\,600$ |
| 7 | $A_1\oplus D_4\oplus D_{12}$ | 32 | 2 | 290 | 12 | 6 | 2 | split | $753\,404\,372\,582\,400$ |
| 8 | $A_1\oplus D_6\oplus D_{10}$ | 32 | 2 | 242 | 4 | 4 | 1 | **non-surjective** | $85\,614\,133\,248\,000$ |
| 9 | $A_1\oplus D_6\oplus D_{10}$ | 32 | 2 | 242 | 4 | 2 | 2 | split | $171\,228\,266\,496\,000$ |
| 10 | $A_1\oplus D_8^2$ | 32 | 2 | 226 | 8 | 4 | 2 | **non-surjective** | $106\,542\,032\,486\,400$ |
| 11 | $D_4\oplus D_6\oplus E_7$ | 32 | 2 | 210 | 12 | 6 | 2 | split | $25\,684\,239\,974\,400$ |
| 12 | $A_1^3\oplus D_6\oplus D_8$ | 128 | 4 | 178 | 24 | 12 | 2 | split | $1\,902\,536\,294\,400$ |
| 13 | $A_1\oplus D_4\oplus D_6^2$ | 128 | 4 | 146 | 48 | 24 | 2 | split | $407\,686\,348\,800$ |

The eight determinant-$32$ rows $4$–$11$ are the full-root determinant-$32$ rank-$17$
classes. Rows $8$ and $9$ share $R=A_1\oplus D_6\oplus D_{10}$
but are distinct $\operatorname{Out}(R)$-orbits (sizes $4$ and $2$, stabilizers $1$ and
$2$). The $m=1$ classes are the four rank-$17$ determinant-$8$ root lattices
$A_1^2\oplus E_7\oplus E_8$, $A_1\oplus D_{16}$, $A_1\oplus D_8\oplus E_8$,
$D_{10}\oplus E_7$, all split.

### 26.3 The three non-surjective rank-$17$ classes

All have $m=2$, $\det R=32$, $\det L=8$, no $E_8$ summand, and a glue subgroup
$H=\langle h\rangle$ with $2h\in R$, $q(h)=0$:

- **Orbit 6:** $R=A_1\oplus A_1\oplus D_8\oplus E_7$,
  $$h=(0,\tfrac12\mid\tfrac12,0,\tfrac12,0,\tfrac12,0,0,\tfrac12\mid
  0,0,0,\tfrac12,0,\tfrac12,\tfrac12).$$
  $|\operatorname{Out}(R)|=4$ (swap the two $A_1$'s and the $D_8$ fork swap); both outer
  involutions move $h$, so the stabilizer is trivial, $O(L)=W(R)$,
  $|O(L)|=59\,929\,893\,273\,600$, $\pi(O(L))=1$.
- **Orbit 8:** $R=A_1\oplus D_6\oplus D_{10}$,
  $$h=(0\mid\tfrac12,0,\tfrac12,0,0,\tfrac12\mid
  \tfrac12,0,\tfrac12,0,\tfrac12,0,\tfrac12,0,0,\tfrac12).$$
  $|\operatorname{Out}(R)|=4$; both fork swaps move $h$, so stabilizer trivial,
  $O(L)=W(R)$, $|O(L)|=85\,614\,133\,248\,000$, $\pi(O(L))=1$.
- **Orbit 10:** $R=A_1\oplus D_8^2$,
  $$h=(0\mid\tfrac12,0,\tfrac12,0,\tfrac12,0,0,\tfrac12\mid
  \tfrac12,0,\tfrac12,0,\tfrac12,0,0,\tfrac12).$$
  $|\operatorname{Out}(R)|=8$ (two $D_8$ fork swaps and the $D_8$-factor swap); the
  factor swap fixes $h$ and the individual fork swaps do not, so
  $|\operatorname{Stab}|=2$; the stabilizer acts trivially on $A_L=H^\perp/H$, hence
  $O(L)\cong W(R)\rtimes C_2$ has order $106\,542\,032\,486\,400$ (with
  $O_\#(L)=O(L)$) and still $\pi(O(L))=1$.

Negation gives three non-surjective negative definite rank-$17$ classes with
$A_L\cong\Delta_3^2$ and the same automorphism groups.

### 26.4 Validation and scope

Running the same code in rank $15$ for $\Delta_3^2$ and $\det R\le128$ reproduces the
accepted rank-$15$ determinant-$\le128$ search of §25.2: $46$ root-system types, $22$
full-root isotropic subgroups, $8$ $\operatorname{Out}(R)$-orbits, of which $7$ split,
$0$ are surjective non-split, and exactly one is non-surjective with trivial stabilizer
($R=A_1\oplus D_6\oplus D_8$, orbit size $4$, $174$ roots, the glue vector of
§25.1).

**Scope.** The statement is exhaustive only for rank-$17$ positive definite lattices
whose full root lattice has rank $17$ (ADE) and determinant $\le128$ ($m\le4$). Lattices
with a rootless orthogonal complement (root-system rank $<17$), root lattices of
determinant $>128$, and the full rank-$17$ genus (mass
$642\,332\,179/740\,445\,817\,373\,982\,720\,000$) are outside this search. These
rank-$17$ non-surjective classes do extend to primitive infinite families in ranks
$17+8j$, namely Families I–III of §27.

**Files.** `.ultramath/smxqrbyrt/m1/report.md`; scripts `lib_rank17.py`,
`verify_out.py`, `validate_rank15.py`, `search_rank17.py`, `certify_fullroot.py`,
`enum_types.py`, outputs `search_rank17.json`, `gram_matrices_fullroot.txt`,
`sections_fullroot.txt`, `non_surjective_examples.txt` (all checks exit $0$).

## 27. Addendum: Q1 — rank-$17$ families, $E_8$ propagation, and the corrected order-$4$ bound (swarm `smxqpbpg7`, m2)

Swarm `smxqpbpg7` has ended solved with two accepted solutions: m1 (§24) and **m2**
(this section). m2 was rejected once for an erroneous order-$4$ criterion and resubmitted
the corrected report. The coordinator reran `certify_families.sage`,
`certify_e8_propagation.sage`, `certify_rank17_det32.sage`, `search_order4_bounds.sage`
(2m37s) and `certify_rank17_known15.sage`: all exit $0$ and reproduce the results below.

### 27.1 $E_8$-propagation

**Theorem 1.** Let $L$ be positive definite even with full root lattice $R=R(L)$
containing no $E_8$ irreducible component, and let $M_a=L\oplus E_8^a$ ($a\ge0$). Then
$$R(M_a)=R(L)\oplus E_8^a,\qquad O(M_a)\cong O(L)\times O(E_8^a),\qquad
|O(M_a)|=|O(L)|\,|W(E_8)|^a\,a!,$$
$A_{M_a}\cong A_L$, and $\pi(O(M_a))$ is the image of $\pi(O(L))$. In particular, if $L$
is non-surjective then every $M_a$ is non-surjective.

The proof is immediate from the uniqueness of the $E_8$ root components and unimodularity
of $E_8$. Checked for $a=0,1,2$ on $L_0$ (rank $15$), Family I and Family II
representatives. Consequences: non-surjective positive definite $\Delta_3^2$ classes in
every rank $15+8a$ (from $L_0$), non-surjective positive definite $\Delta_3^1$ classes in
every rank $17+8a$ (from the families below), and all negatives. For $a\ge2$ the factor
permutations $S_a$ fix $H$ and act trivially on $A_L$, so the stabilizer is $S_a$ and
$\pi$ remains trivial, but these are $E_8$-stabilized (not primitive).

### 27.2 Three primitive infinite families in ranks $17+8j$

All are index-$2$ even overlattices $L=R+\mathbb Zh$ with full root lattice $R$,
$\operatorname{Stab}_{\operatorname{Out}(R)}(H)=1$, $O(L)=W(R)$, and $\pi(O(L))=1$:

1. **Family I:** $R_j=D_{10+8j}\oplus A_1\oplus D_6$, $h=(s_{10+8j},0,s_6)$,
   rank $17+8j$, roots $242+304j+128j^2$,
   $|O(L_j)|=|W(R_j)|=2^{n+5}n!\,6!$ with $n=10+8j$.
2. **Family II:** $R_j=E_7\oplus A_1^2\oplus D_{8+8j}$,
   $h=(g_{E_7},\frac12,0,s_{8+8j})$, rank $17+8j$, roots $242+240j+128j^2$,
   $|O(L_j)|=2\,903\,040\cdot4\cdot2^{n-1}n!$ with $n=8+8j$.
3. **Family III:** $R=E_7\oplus D_m\oplus D_n$ with even $m,n\ge6$, $m\ne n$,
   $m+n\equiv2\pmod8$ ($m+n=10+8j$, $j\ge1$), $h=(g_{E_7},s_m,s_n)$,
   rank $17+8j$, roots $126+2m(m-1)+2n(n-1)$.

In each case $q(h)=0$, the glue-coset minimum squared norm is at least $4$ (so no extra
roots), $A_L\cong\Delta_3^1$ (the quotient depends only on the relevant ranks mod $8$),
and the two outer involutions (or the $A_1$-swap and the $D_n$ involution in Family II)
break the stabilizer. The families are primitive (no $E_8$ root component), pairwise
non-isometric across and within ranks; rank $25$ has the four primitive classes with root
counts $674,610,450,418$ and rank $33$ six with root counts
$1362,1234,946,850,786,754$. Certificates check $j=0,1,2$ (and all residue pairs of
Family III for $j=1,2$); the formulas prove all $j$.

### 27.3 Rank-$17$ determinant $32$ and the Kneser sample

The exhaustive rank-$17$ determinant-$32$ full-root search gives the same eight classes as
rows $4$–$11$ of §26: three non-surjective ($A_1^2\oplus D_8\oplus E_7$ and
$A_1\oplus D_{10}\oplus D_6$ with trivial stabilizer; $A_1\oplus D_8^2$ with stabilizer
$C_2$ acting trivially on $A_L$), five split, and no surjective non-split class.

A $p=3$ Kneser exploration from $A_1^2\oplus E_7\oplus E_8$ supplies $12$ further
rank-$17$ classes; with the three det-$32$ classes this gives $15$ classes:
$5$ non-surjective (the three full-root det-$32$ ones, plus the non-full-root classes
$A_1\oplus A_{15}$ with $K=[16]$ and $A_7\oplus A_9$ with $K=[40]$, each with stabilizer
$C_2$ acting trivially), $10$ split, and $0$ surjective non-split. Their reciprocal
automorphism sum is $3\,229\,747/377\,778\,478\,252\,032\,000$, which is
$98.55187591\%$ of the rank-$17$ genus mass
$642\,332\,179/740\,445\,817\,373\,982\,720\,000$; the remaining $1.45\%$ is not reached
by the stopping search.

### 27.4 Corrected order-$4$ bound for surjective non-split classes

For a full-root ADE lattice, surjective non-split requires an order-$4$ element of
$\operatorname{Stab}_{\operatorname{Out}(R)}(H)$ and no involution acting nontrivially
outside the kernel. Writing
$\operatorname{Out}(R)=\prod_F(\operatorname{Out}(F)\wr S_{c_F})$, an order-$4$ element
exists exactly when $c_F\ge4$, **or** $c_F\ge2$ and $\operatorname{Out}(F)\ne1$ (the
wreath product $C_2\wr S_2\cong D_8$ phenomenon: $(a,1,\dots,1)\sigma$ with $a^2=1$,
$a\ne1$, has square $(a,a,1,\dots)\ne1$). The earlier claim that $c_F\ge4$ is necessary
was wrong and has been corrected.

Enumerating all E8-free rank-$17$ ADE root systems of determinant $8m^2\le800$
satisfying this criterion gives **65** root systems (determinant distribution
$32^2,72^4,128^{10},200^2,288^{15},392^1,512^{19},648^7,800^5$; the $15$ with at least
four isomorphic factors are a proper subset). For each, all totally isotropic subgroups
$H$ of order $m$ with $H^\perp/H\cong\Delta_3^1$ were enumerated and tested for full root
lattice. Exactly two root systems admit full-root glue:
$A_1\oplus D_4\oplus D_6^2$ ($\det=128$, split, stabilizer $C_2$ containing an
involution acting nontrivially) and $A_1\oplus D_8^2$ ($\det=32$, non-surjective). All
other $63$ have full-root count $0$. Hence no surjective non-split full-root class arises
in this range; the search is bounded (determinants $>800$ and non-ADE complement
mechanisms remain open).

### 27.5 Definite rank/form pattern

Combining §23, §24, §26 and the above:

| definite signature | allowed ranks | minimal rank | non-surjective ranks proved |
|---|---|---|---|
| $\Delta_3^1$ positive | $9,17,25,33,\dots$ | rank $9$: two classes, both split | every $17+8j$ (Families I–III, primitive) |
| $\Delta_3^2$ positive | $7,15,23,31,\dots$ | rank $7$: unique class, split | every $15+8j$ (rank-$15$ class $4$; $L_0\oplus E_8^j$ via Theorem 1) |
| $\Delta_3^1$ negative | $7,15,23,31,\dots$ | rank $7$: split | every $15+8j$ (negatives of positive $\Delta_3^2$) |
| $\Delta_3^2$ negative | $9,17,25,33,\dots$ | rank $9$: both split | every $17+8j$ (negatives of Families I–III) |

Thus the minimal definite ranks $7$ and $9$ split completely, while every larger allowed
definite rank contains non-surjective classes; for the residue class $17+8j$ these are
primitive with trivial stabilizer, not merely $E_8$-stabilizations. Surjective non-split
definite classes have still not been observed (none in rank $15$, in the exhaustive
det-$32$ rank-$17$ search, in the $15$ Kneser classes, or in the corrected order-$4$
search below determinant $800$), but no general theorem excludes them.

**Files.** `.ultramath/smxqpbpg7/m2/report.md`; scripts `lattice_lib.sage`,
`certify_families.sage`, `certify_e8_propagation.sage`, `certify_rank17_det32.sage`,
`search_order4_bounds.sage`, `certify_rank17_known15.sage` and `.out` certificates
(all exit $0$).

## 28. Addendum: Q1 — the definite rank-$23$ $\Delta_3^2$ genus: the full-root $\det R\le512$ layer and the $E_8$-containing classes (swarm `smxqyjrcp`)

Swarm `smxqyjrcp` ended exhausted: both members (m2, Kneser $p$-neighbour enumeration;
m1, structural root-lattice/gluing classification) ended without submitting a report.
m1 left one partial finding and an unsubmitted draft report
(`.ultramath/smxqyjrcp/m1/report.md`). The coordinator reran `certify.py` (196 s, wall $3\mathrm{m}17\mathrm{s}$,
output `certify.out`): it exits $0$, prints `CERTIFICATE OK`, and reproduces
`certify_prev.out` verbatim except for the timing line. The statements below are therefore verified by the coordinator's
rerun; they carry no member verdict.

### 28.1 Genus mass

With the seed $G_{\rm seed}=\operatorname{diag}(2,C(D_6),C(E_8),C(E_8))$, Sage's exact
`QuadraticForm(ZZ,G_seed).conway_mass()` is
$$m_{\rm gen}=\frac{90400907392342867835907019}{57279969094524451682254848000000}\approx 1.5782289833844295\times 10^{-6}.$$
(The fraction stated in the swarm task had a 29-digit denominator, smaller by a factor
$10^3$ than the correct 32-digit denominator above; its decimal $1.578\times10^{-6}$
was nevertheless the correct one.) The coordinator reran `sage mass_check.sage`
(1.1 s, exit $0$); it prints this exact `conway_mass`, and also the rank-$15$ mass
$3773551/385648863215616000$ and rank-$7$ mass $1/92160$ of §23.

### 28.2 The $92$ full-root classes with $\det R\le512$

Enumerating all $329$ rank-$23$ ADE root lattices $R$ with $\det R=8m^2\le512$
($m\le8$) — $138$ types for $m\le4$, $191$ for $m\ge5$ — all totally isotropic subgroups
$H\le A_R$ of order $m$ with $H^\perp/H\cong\Delta_3^2$, and retaining those with full
root lattice $R(L)=R$, gives exactly **92** isometry classes. Of these **62 split**
(explicit integral involution sections $M$ with $M^{\mathsf T}G_LM=G_L$, $M^2=I$,
acting nontrivially on $A_L$), **30 are non-surjective** ($\pi(O(L))=1$; 24 have
trivial stabiliser and 6 have stabiliser $C_2$ acting trivially on $A_L$), and **0 are
surjective non-split**.

| $m$ | $\det R$ | ADE types | full-root $H$ | classes | split | non-surj |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 8 | 7 | 6 | 6 | 6 | 0 |
| 2 | 32 | 33 | 82 | 23 | 15 | 8 |
| 3 | 72 | 24 | 1 | 1 | 1 | 0 |
| 4 | 128 | 74 | 455 | 32 | 19 | 13 |
| 5 | 200 | 7 | 0 | 0 | 0 | 0 |
| 6 | 288 | 83 | 10 | 3 | 3 | 0 |
| 7 | 392 | 4 | 0 | 0 | 0 | 0 |
| 8 | 512 | 97 | 3084 | 27 | 18 | 9 |
| **total** | | **329** | **3638** | **92** | **62** | **30** |

Their reciprocal-automorphism sum is
$$m_{{\rm fullroot},\le512}=\frac{4316059147606501}{3818664606301630112150323200000}\approx 1.130253529069838\times10^{-15},$$
which is $7.161530683881299\times10^{-10}$ of $m_{\rm gen}$ (checked orbit-by-orbit
against $\sum |\mathcal H_R|/|O(R)|$).

### 28.3 The $9$ $E_8$-containing classes

A rank-$23$ definite $\Delta_3^2$ lattice whose root system contains an $E_8$ component
is $E_8\oplus M$ with $M$ one of the nine rank-$15$ classes of §23 (since $E_8$ is
unimodular); hence there are exactly $9$ such classes, with root counts
$414,422,430,446,478,494,510,542,606$, eight split and exactly one non-surjective
($E_8\oplus(D_8\oplus A_1\oplus D_6)$). Eight are full-root; the ninth,
$E_8\oplus(A_{13}+K)$ ($K=\binom{8\ -2}{-2\ 4}$), has root rank $21$ and is split by
the rank-$15$ class-$0$ section.

### 28.4 What is not covered, and the $227$ versus $329$ count

The $93$ distinct explicit classes (the $92$ full-root ones plus the non-full-root
$E_8\oplus(A_{13}+K)$ class) have reciprocal-automorphism mass
$$m_{\rm expl}=\frac{332005758841657}{293743431253971547088486400000}\approx 1.1302576449942934\times10^{-15},$$
i.e. $7.161556763268375\times10^{-10}$ of $m_{\rm gen}$. The remaining mass lies in
rank-$23$ lattices with root rank $<23$ or with $\det R>512$; the whole rank-$23$
genus is not classified.

**The $227$ vs $329$ count.** The number $227$ printed by `assemble_results.py`
(`types 227 records 92`) is the length of the `types` array in
`fullroot_det_le_512.json`: it contains the $36$ types with full-root glue among the
$138$ types with $m\le4$ (the others were not carried into `fullroot_m1234.json`), plus
all $191$ types with $m\ge5$. The total number of rank-$23$ ADE types with
$\det R\le512$ is $329=138+191$ (`types_summary_det_le_512.csv`), of which
$50=36+14$ carry full-root glue (the $14$ among $m\ge5$ contribute the $30$ records
there). So the finding's "227 types" is the JSON types-array length under a mixed
convention, not the number of ADE types; $329$ is the correct total.

**Files.** `.ultramath/smxqyjrcp/m1/report.md` (draft, not submitted); `lib17.py`,
`analyze_lib.py`, `isotropic_general.py`, `mass_m1234.py`, `analyze_fullroot.py`,
`analyze_m5678.py`, `finish_m8_mass.py`, `verify_counts_m5678.py`,
`assemble_results.py`, `export_tables.py`, `certify.py`, `mass_check.sage`; `certify.out`,
`mass_check.out`,
`fullroot_det_le_512.json`, `e8_classes.json`, `classes_fullroot_det_le_512.csv`,
`types_summary_det_le_512.csv`, `gram_matrices_fullroot_det_le_512.txt`,
`sections_fullroot_det_le_512.txt`. `certify.py` was rerun by the coordinator
(exit $0$, 196 s); `verify_counts_m5678.out` records `VERIFY COUNTS OK` (1197.72 s)
from the member run.
