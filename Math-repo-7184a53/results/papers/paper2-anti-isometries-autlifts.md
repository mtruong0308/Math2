# Anti-isometries, anti-involutions and Aut-lifts: finite metric groups and lattices

M. Truong

## Abstract

We collect results on the arithmetic of finite metric groups and even lattices. A finite metric group $(A,q)$ is real if $(A,q)\cong(A,-q)$; anti-isometries extend from non-degenerate subgroups iff the orthogonal complement is real, the minimal failure order is $128$, and the realification index $m(C)=\min\{|B|:B\text{ real},\,B\oplus C\text{ real}\}$ has a closed form in the run geometry of the occupied exponents. For $2$-primary groups the anti-involution censuses are complete through order $2^{16}$ ($137$ and $249$ canonical real classes at $2^{12}$ and $2^{14}$ after correcting an earlier bucket count; $442$ at $2^{16}$), with a complete two-block classification, a homogeneous four-block criterion, and criteria for arbitrary $E_1/F_1$ sums plus two cyclic blocks. Every real $2$-primary metric group of order $\le 2^{16}$ with a Lagrangian has an anti-isometry-stable Lagrangian; anti-involution-stable and pointwise-fixed variants are compared, and $\operatorname{Aut}(A,q)$-transitivity on Lagrangians of fixed element-order type fails at order $4096$. The graded Gauss-sum invariants $\theta_n$ together with the group type $A$ are complete, the value distribution $N_q$ alone is complete iff $32\nmid|A|$, and the block criterion (BC′) is a theorem modulo the Kawauchi–Kojima/Miranda completeness statement. For even lattices we describe the splitting sets $S_k$ of $pU\oplus U^k$ up to $k=19$ (including $67\in S_9$ and $59\notin S_{13}$), the equivalence of outer-action lifting with splitting in the Kneser–GHS range, the minimal definite rank (at most $8$, via $L=2E_8$; in $[14,16]$ among lattices with roots), and the definite rank-23 $\Delta_3^2$ genus, where no rootless lattice exists.

## 1. Introduction

A finite metric group is a pair $(A,q)$ with $A$ finite abelian and $q\colon A\to\mathbb Q/\mathbb Z$ a quadratic form whose polar form $b(x,y)=q(x+y)-q(x)-q(y)$ is non-degenerate. Finite metric groups are the boundary objects of even lattices — $A_L=L^\vee/L$ with $q_L(x)=\tfrac12x^2\bmod1$ — and by the Milgram–Nikulin–Wall–Zhu theorem every finite metric group arises as $(A_L,q_L)$ of an even lattice, positive definite if desired. Two symmetry questions organise the finite theory. First, **reality**: when is $(A,q)$ isometric to $(A,-q)$, and when does an anti-isometry of a non-degenerate subgroup extend to all of $A$? Second, **anti-involutions**: when is there an anti-isometry $\sigma$ with $\sigma^2=\mathrm{id}$, and when does a metric group with a Lagrangian admit an anti-isometry-stable one? For even lattices the corresponding question concerns the **Aut-lift** $1\to O_\#(L)\to O(L)\to\operatorname{Aut}(A_L,q_L)\to1$: when does it split, how large must the positive-definite rank be for a surjective non-split lift, and which definite lattices of rank 23 realise the discriminant form $\Delta_3^2$?

The paper is a consolidated account of results on these questions, with the corrections of source §§27–31 incorporated. Sections 2–4 treat finite metric groups (extension and realification, anti-involutions, stable Lagrangians); §5 the graded Gauss-sum invariants and the value distribution $N_q$; §6 the Aut-lift splitting for $pU\oplus U^k$ and the minimal definite rank; §7 the definite rank-23 $\Delta_3^2$ genus; §8 lists open problems and §9 concludes.

**Main results.**

* **Extension and realification (§2).** An anti-isometry of a non-degenerate subgroup $B$ extends to $A=B\oplus C$ iff $C$ is real (Theorem 2.1); the minimal failure order is $128$, with exactly four isometry types (Theorem 2.2); a finite metric group $C$ admits a real $B$ with $B\oplus C$ real iff $C_{\mathrm{odd}}$ is real and $c(C_2)\in\{0,4\}$ (Theorem 2.3); the realification index has the closed form $m(C)=2^{D(C)}$ in terms of forced gap costs (Theorem 2.4), its minimisers have a canonical minimal support (Corollary 2.5), and it attains the sharp extremal value $2^{\binom{e-1}{2}}$ or $2^{\binom{e-1}{2}-1}$ at order $2^e$ (Theorem 2.6); the mixed-prime case factors as $m(C)=\prod_p m_p(C_p)$ (source §29).

* **Anti-involutions (§3).** Single blocks and pairs; the complete two-block classification (Theorems 3.1–3.2, Corollary 3.3, with clamping invalid, Remark 3.4); the exact censuses through order $2^{16}$ with the earlier bucket counts corrected ($137$ real classes at $2^{12}$, $249$ at $2^{14}$, $442$ at $2^{16}$; §3.3); criteria beyond two blocks (Theorems 3.5–3.7, Corollary 3.8), the overlap calculus (Theorem 3.9), the parity observation (Observation 3.10), and the homogeneous four-block criterion (Theorem 3.11).

* **Stable Lagrangians (§4).** Every real finite metric group of odd order with a Lagrangian admits an anti-isometry-stable Lagrangian (Theorem 4.1); the same holds for $2$-primary groups of order $\le2^{16}$ (Theorem 4.2); anti-involution-stable and pointwise-fixed variants are compared (Theorem 4.3); $\operatorname{Aut}(A,q)$-transitivity on Lagrangians of fixed element-order type fails at order $4096$ (Theorem 4.4); infinite separation and odd test cases (Theorem 4.5).

* **Graded invariants and $N_q$ (§5).** The all-prime quotient forms $\theta_n$ and their condensation criterion (Theorems 5.1–5.6); completeness of the graded invariants and the value distribution: $N_q$ alone is complete iff $32\nmid|A|$ (Theorems 5.7–5.9), and the carry-defect census at orders $2^{12}$–$2^{16}$ (Theorem 5.10). The block criterion (BC′) is a theorem modulo the $2$-primary classification (§5.3).

* **Aut-lift splitting and minimal rank (§6).** The splitting sets $S_k$ for $L_{p,k}=pU\oplus U^k$ through $k=19$, including the correction $67\in S_9$ and $59\notin S_{13}$ (Theorems 6.1–6.5); outer-action lifting versus splitting in the Kneser–GHS range (Theorem 6.8: lifting implies splitting, and splitting implies lifting when the section normalises the reflection subgroup $V_4$) and the index-$2$ correction $G\ne P\cdot O(L_{16})$ (Theorem 6.9); the minimal positive-definite rank of a surjective non-split Aut-lift is at most $8$ ($L=2E_8$, Proposition 6.12) and lies in $[14,16]$ among lattices with roots (Theorems 6.10–6.11).

* **The rank-23 $\Delta_3^2$ genus (§7).** No rootless lattice exists (source §27); det-2 Niemeier reduction and parameterisation; 192 candidate pairs, 75 realised, 17 new root-system types at $m=16$ and $m\ge32$ (plus 3 at $m=18,20,24$); the $m=1024$ layer consists of the three shortened-Golay classes.

Pointers "§k" refer to `results/​reality-quantum-connections.md`; results marked with a later source number (§27–§31) were obtained after the drafts and are included for consistency.

### 1.1 Conventions

The $2$-primary part is described by Wall–Durfee blocks
$$C_r(t)=(\mathbb Z/2^r,\ tx^2/2^{r+1})\ (t\text{ odd}),\qquad E_r=((\mathbb Z/2^r)^2,\ xy/2^r),\qquad F_r=((\mathbb Z/2^r)^2,\ (x^2+xy+y^2)/2^r).$$
$(A,q)$ is **real** if $(A,q)\cong(A,-q)$; an **anti-isometry** is $\sigma\in\operatorname{Aut}(A)$ with $q\circ\sigma=-q$; an **anti-involution** is an anti-isometry with $\sigma^2=\mathrm{id}$; a **Lagrangian** is a subgroup $L\le A$ with $q|_L=0$ and $|L|^2=|A|$; an anti-isometry-**stable** Lagrangian is one preserved by some anti-isometry. For an even lattice $L$: $A_L=L^\vee/L$, $q_L(x)=\tfrac12x^2\bmod1$, and the **Aut-lift** is the extension $1\to O_\#(L)\to O(L)\to\operatorname{Aut}(A_L,q_L)\to1$.

## 2. Anti-isometry extension and the realification index

### 2.1 Definitions and the extension criterion

Let $(A,q)$ be a finite metric group. Write $A=B\oplus C$ for an orthogonal decomposition ($C=B^\perp$), with $B$ non-degenerate for the polar form. For an anti-isometry $\varphi$ of $B$, say $\varphi$ **extends** to $A$ if there is an anti-isometry $\tilde\varphi$ of $A$ with $\tilde\varphi|_B=\varphi$.

**Theorem 2.1 (criterion; §8.1, re-proving `reality.tex` Theorem `thm:q5crit` in the finite metric group form; proved in Lean as `PaperA.q5crit`).** *For $A=B\oplus C$ with $B$ non-degenerate:*

1. *$\varphi$ extends to an anti-isometry of $A$ iff $C$ is real;*

2. *if $C$ is real then every anti-isometry of $B$ extends;*

3. *if $B$ is non-degenerate and characteristic in $A$ and $A$ is real, then $C$ is real and every anti-isometry of $B$ extends;*

4. *the criterion is prime-by-prime on Sylow components.*

The proof is elementary: an anti-isometry extending $\varphi$ preserves $B$ and hence $C=B^\perp$; conversely $\varphi\oplus\tau$ with $\tau$ an anti-isometry of $C$ extends $\varphi$; anti-isometries preserve Sylow subgroups.

**Proof details.** Let $(A,q)$ be a finite metric group, $B\le A$ a subgroup non-degenerate for $b$, and $C=B^\perp$.
  First, $A=B\oplus C$ orthogonally. The homomorphism $\Phi\colon A\to B^*$, $a\mapsto b(a,\cdot)|_B$, is surjective because $b|_B$ is non-degenerate (so $B\to B^*$, $x\mapsto b(x,\cdot)$, is an isomorphism), and $\ker\Phi=B^\perp=C$. Hence $|A|=|B|\,|C|$. Moreover $B\cap C=\operatorname{rad}(b|_B)=0$, so the sum $B+C$ is direct and equals $A$; by definition of $C=B^\perp$, $b(B,C)=0$.
  For $\varphi\in\operatorname{Aut}(B)$ denote by $q|_B\circ\varphi=-q|_B$ the condition that $\varphi$ is an anti-isometry of $B$. In the steps below, (i) denotes “$\varphi$ extends to an anti-isometry of $A$”, (ii) denotes “$C$ is real” and (iii) denotes “every anti-isometry of $B$ extends”; thus (i)$\Leftrightarrow$(ii) is statement 1 and (ii)$\Rightarrow$(iii) is statement 2.

  1. **(i)$\Rightarrow$(ii).** Let $\sigma\in\operatorname{Aut}(A)$ be an anti-isometry with $\sigma|_B=\varphi$. Then $\sigma(B)=\varphi(B)=B$. For $x\in B$ and $y\in C$,
     $$b(\sigma y,\sigma x)=-b(y,x)=0,$$
     since $b$ is anti-invariant under $\sigma$ and $y\in B^\perp$, $x\in B$. As $x$ runs through $B$, $\sigma x$ runs through $\sigma(B)=B$; hence $\sigma y\in B^\perp=C$. Thus $\sigma(C)\subseteq C$. Since $\sigma$ is injective and $C$ is finite, $|\sigma(C)|=|C|$, so $\sigma(C)=C$, and $\sigma|_C$ is an anti-isometry of $C$. Hence $C$ is real.

  2. **(ii)$\Rightarrow$(i) and (ii)$\Rightarrow$(iii).** Let $\tau\in\operatorname{Aut}(C)$ satisfy $q(\tau y)=-q(y)$ for $y\in C$. Since $A=B\oplus C$ is orthogonal, $\sigma:=\varphi\oplus\tau$ is an automorphism of $A$ and
     $$q(\sigma(x,y))=q(\varphi x)+q(\tau y)=-q(x)-q(y)=-q(x+y),$$
     so $\sigma$ is an anti-isometry of $A$ extending $\varphi$. Because $\tau$ does not depend on $\varphi$, the same construction extends every anti-isometry of $B$, giving (iii).

  3. **(iii)$\Rightarrow$(i)** is immediate (take the given $\varphi$).

  4. **Independence of $\varphi$.** By (i)$\Rightarrow$(ii) an anti-isometry $\varphi$ of $B$ extends only if $C$ is real, and by (ii)$\Rightarrow$(i) every $\varphi$ extends if $C$ is real. So the obstruction is independent of $\varphi$.

  5. **Characteristic $B$ (part 3).** Assume $B$ is non-degenerate and characteristic in $A$ and $A$ is real. Let $\sigma$ be an anti-isometry of $A$. Since $B$ is characteristic, $\sigma(B)=B$, so $\sigma|_B$ is an anti-isometry of $B$; applying (i)$\Rightarrow$(ii) to $\sigma$ (with $\varphi=\sigma|_B$) gives $\sigma(C)=C$ and $\sigma|_C$ anti-isometric, so $C$ is real. By (ii)$\Rightarrow$(iii) every anti-isometry of $B$ extends.

  6. **Prime-by-prime (part 4).** Write $A=\bigoplus_p A_p$, $B=\bigoplus_p B_p$, $C=\bigoplus_p C_p$ into Sylow subgroups. Since $b(A_p,A_q)=0$ for $p\ne q$ (a bilinear value has order dividing both $p^m$ and $q^n$), $b|_B$ is non-degenerate iff each $b|_{B_p}$ is, and then $C_p=B_p^{\perp_{A_p}}$; also $A,B,C$ are real iff all their Sylow components are. An automorphism $\sigma$ of $A$ preserves each $A_p$ (characteristic), and $\sigma$ is an anti-isometry extending $\varphi=(\varphi_p)$ iff every $\sigma_p$ is an anti-isometry extending $\varphi_p$. By (i)$\Leftrightarrow$(ii) applied to $A_p=B_p\oplus C_p$, $\varphi_p$ extends iff $C_p$ is real; hence $\varphi$ extends iff $C_p$ is real for every $p$. $\square$

**Theorem 2.2 (minimal failure order $128$; §8.1).** *The minimal order of a triple $(A,B)$ with $B\le A$ non-degenerate, $A$ real, $B$ real and $C=B^\perp$ chiral is $128$. At order $128$ there are exactly four ordered isometry types:*
$$B\in\{B_1=C_1(1)\oplus C_2(3),\ B_2=C_1(1)\oplus C_2(7)\},\qquad C\in\{C_1(1)\oplus C_3(3),\ C_1(3)\oplus C_3(1)\},$$
*with ambient classes $A_+=C_1(1)^2\oplus C_2(1)\oplus C_3(1)$ ($c=4$) and $A_-=C_1(1)^2\oplus C_2(5)\oplus C_3(1)$ ($c=0$). The classification is extended from the $2$-primary case to all finite metric groups; the minimal defects are $|A|=128$, $|B|=8$, $|C|=16$.*

**Proof.** A *failure* is a triple $(A,B)$ with $B\le A$ non-degenerate, $A$ real, $B$ real and $C=B^\perp$ chiral; by Theorem 2.1 this is equivalent to $A=B\oplus C$ with $A,B$ real and $C$ chiral.
  **Step 1 (reduction to $2$-primary).** Write Sylow components $A=\bigoplus_p A_p$, $B=\bigoplus_p B_p$, $C=\bigoplus_p C_p$. By Theorem 2.1(4), $A_p$ and $B_p$ are real for every $p$ and some $C_p$ is chiral. For an odd prime $p$, the odd-order theorem (`thm:odd`(2): for $p\equiv3\pmod4$ a $p$-primary form is real iff all layer multiplicities $m_k$ are even, and for $p\equiv1\pmod4$ every $p$-primary form is real) and additivity $m_k(A_p)=m_k(B_p)+m_k(C_p)$ show that $A_p,B_p$ real forces $C_p$ real (for $p\equiv3\pmod4$: even = even + $m_k(C_p)$ gives $m_k(C_p)$ even; for $p\equiv1\pmod4$: automatic). Hence $C_2$ is chiral and $(A_2,B_2,C_2)$ is a failure with $|A_2|\le |A|$. So it suffices to treat $2$-primary $A$, and $|A|\ge |B_2|\,|C_2|$.
  **Step 2 (lower bound $|C|\ge16$).** Let $C$ be chiral $2$-primary. Since $C$ is the complement in the real form $A_2$ of the real form $B_2$, Theorem 2.3 (proved below; its direction (i)$\Rightarrow$(ii) is unconditional) gives $c(C)\in\{0,4\}$, so by Lemma 3.2 of `.ultramath/​smxshs6e8/​m3/​report.md` (the block Gauss sums give $c(C_r(t))\equiv t+4r\varepsilon(t)$, $c(E_r)=0$, $c(F_r)\equiv4r\pmod8$), $\sum_i t_i\equiv0\pmod4$ over all cyclic blocks of $C$. If $\operatorname{occ}(C)$ were empty, $C$ would be an orthogonal sum of $E$-, $F$-blocks, which are real (explicit anti-isometries: $E_r$: $(x,y)\mapsto(x,-y)$; $F_r$: $(x,y)\mapsto(x-y_0y,\;y_0x+(1+y_0)y)$ with $y_0^2+y_0+2\equiv0\pmod{2^{r+1}}$, see the proof of Theorem 3.2), contradiction. If $\operatorname{occ}(C)$ had a single run, its run sum would equal the total sum $\equiv0\pmod4$, so $C$ would be real by (BC′), contradiction. Hence $C$ has at least two runs; choose occupied exponents $r<s$ in two different runs. Then $s\ge r+2$, and $C$ contains one cyclic block at $r$ and one at $s$, so
  $$|C|\ge 2^r\cdot 2^s\ge 2^{1+3}=16.$$
  Equality $|C|=16$ forces $\operatorname{occ}(C)=\{1,3\}$ with exactly one cyclic block at each exponent and no $E/F$-blocks, i.e. $C\cong C_1(a)\oplus C_3(b)$ with $a,b$ odd and $a+b\equiv0\pmod4$. Since $C_1(a)$ depends on $a\bmod4$ and $C_3(b)$ on $b\bmod8$, the four block multisets are
  $$C_1(1)\oplus C_3(3),\quad C_1(1)\oplus C_3(7),\quad C_1(3)\oplus C_3(1),\quad C_1(3)\oplus C_3(5).$$
  Exact isometry search (all elements of the 16-element groups; `verify/​verify_​certificates_​explicit.py`) gives
  $$C_1(1)\oplus C_3(3)\cong C_1(1)\oplus C_3(7)\quad(\sigma(e)=e'+4f',\ \sigma(f)=e'+3f'),$$
  $$C_1(3)\oplus C_3(1)\cong C_1(3)\oplus C_3(5)\quad(\sigma(e)=e'+4f',\ \sigma(f)=e'+f'),$$
  where $e$ has order $2$ and $f$ order $8$. The resulting two classes
  $$C:=C_1(1)\oplus C_3(3),\qquad C':=C_1(3)\oplus C_3(1)$$
  are non-isometric (their value distributions differ: $C$ has $N_q(0)=4$ and support $\{0,\tfrac3{16},\tfrac14,\tfrac7{16},\tfrac{11}{16},\tfrac34,\tfrac{15}{16}\}$, $C'$ has support $\{0,\tfrac1{16},\tfrac14,\tfrac5{16},\tfrac9{16},\tfrac34,\tfrac{13}{16}\}$), and both are chiral: an exhaustive check over all $16^2=256$ candidate maps on generators (64 endomorphisms) shows no anti-isometry exists (`verify/​verify_​sec2.py`).
  **Step 3 (lower bound $|B|\ge8$).** Let $B$ be real $2$-primary with $B\oplus C$ real and $C$ chiral. If $\operatorname{occ}(B)=\varnothing$, then $B$ is a sum of $E/F$-blocks and (BC′) for $B\oplus C$ coincides with (BC′) for $C$, so $C$ would be real by (BC′), contradiction. So $\operatorname{occ}(B)\ne\varnothing$. Every run of $B$ has sum $0\bmod4$ (elementary direction of (BC′), since $B$ is real). A one-exponent run $\{r\}$ needs at least two cyclic blocks at $r$ (a single odd $t$ is $\not\equiv0\bmod4$), so it contributes exponent sum $\ge 2r$. The case $r=1$ cannot occur: if $\operatorname{occ}(B)=\{1\}$ then $B=C_1(a)\oplus C_1(b)$ with $a+b\equiv0\pmod4$, and adding $B$ changes no run sum of $C$ (the run of $C$ through exponent $1$ either acquires the labels $a,b$, whose sum is $0\bmod4$, or is untouched), so $B\oplus C$ real would force $C$ real by (BC′), a contradiction. Hence a one-exponent run has $r\ge2$ and exponent sum $\ge 2r\ge4$; a run of length $\ge2$ contains consecutive exponents $r,r+1$ and contributes exponent sum $\ge r+(r+1)\ge3$, i.e. order $\ge8$. Thus $|B|\ge8$ in all cases, with equality only for the run $\{1,2\}$ with one block at each exponent:
  $$B\cong C_1(a)\oplus C_2(b),\qquad a,b\ \text{odd},\quad a+b\equiv0\pmod4.$$
  The four multisets $C_1(1)\oplus C_2(3)$, $C_1(1)\oplus C_2(7)$, $C_1(3)\oplus C_2(1)$, $C_1(3)\oplus C_2(5)$ collapse under the explicit isometries ($e$ order $2$, $f$ order $4$, $\sigma(e)=e'+2f'$, $\sigma(f)=e'+f'$) to
  $$B_1:=C_1(1)\oplus C_2(3)\cong C_1(3)\oplus C_2(5),\qquad B_2:=C_1(1)\oplus C_2(7)\cong C_1(3)\oplus C_2(1).$$
  Both $B_1,B_2$ are real (exhaustive search over all $8^2=64$ candidate maps on generators (32 endomorphisms) gives explicit anti-isometries), and they are non-isometric (their value distributions differ).
  **Step 4 (gluing and equality).** We have $|A|=|B|\,|C|\ge8\cdot16=128$. Equality forces $|B|=8$, $|C|=16$ and $(B,C)\in\{B_1,B_2\}\times\{C,C'\}$. For each of these four pairs the union of cyclic supports is $\{1,2\}\cup\{1,3\}=\{1,2,3\}$, a single run, and its sum is $(a+b)+(a'+b')\equiv0+0\pmod4$ by the defining congruences of $B_i$ and $C,C'$; hence $B\oplus C$ is real by (BC′). Conversely the four pairs are failures: $B_i$ real, $C$ or $C'$ chiral, $A$ real. Explicit isometries (checked on all 128 elements; `verify/​verify_​certificates_​explicit.py`) give
  $$B_1\oplus C\cong B_1\oplus C'\cong A_+:=C_1(1)^2\oplus C_2(1)\oplus C_3(1),$$
  $$B_2\oplus C\cong B_2\oplus C'\cong A_-:=C_1(1)^2\oplus C_2(5)\oplus C_3(1),$$
  namely, in the basis $(e_1,e_2,f,g)$ of orders $(2,2,4,8)$:

  - $B_1\oplus C=(C_1(1),C_1(1),C_2(3),C_3(3))\to A_+$: $e_1\mapsto e_2'$, $e_2\mapsto e_1'$, $f\mapsto f'+2g'$, $g\mapsto f'+7g'$;

  - $B_1\oplus C'=(C_1(1),C_1(3),C_2(3),C_3(1))\to A_+$: $e_1\mapsto e_2'$, $e_2\mapsto e_1'+2f'$, $f\mapsto e_1'+f'$, $g\mapsto g'$;

  - $B_2\oplus C=(C_1(1),C_1(1),C_2(7),C_3(3))\to A_-$: $e_1\mapsto e_2'$, $e_2\mapsto e_1'$, $f\mapsto f'+2g'$, $g\mapsto f'+3g'$;

  - $B_2\oplus C'=(C_1(1),C_1(3),C_2(7),C_3(1))\to A_-$: same matrix as the second line.
  Hence there are exactly four ordered isometry types $(B,C)$ (two choices of $B$, two of $C$) and two ambient isometry classes $A_+,A_-$. The Gauss phases computed from the block formula (and confirmed by direct Gauss sums in `verify/​verify_​gauss_​and_​examples.py`) are $c(A_+)=4$, $c(A_-)=0$, $c(B_1)=4$, $c(B_2)=c(C)=c(C')=0$. Direct anti-isometries of $A_\pm$ (found by exact search and verified on all 128 elements) are
  $$A_+:\ (e_1,e_2,f,g)\mapsto(e_2+2f,\ e_1+2f+4g,\ e_1+e_2+f+2g,\ e_2+f+5g),$$
  $$A_-:\ (e_1,e_2,f,g)\mapsto(e_2+2f,\ e_1+2f+4g,\ e_1+e_2+f+2g,\ e_2+f+g).$$
  This yields the four ordered types and the two ambient classes, so the minimal defects are $|A|=128$, $|B|=8$, $|C|=16$. $\square$

### 2.2 Realification

**Theorem 2.3 (realification theorem; §8.1).** *A finite metric group $C$ admits a real $B$ with $B\oplus C$ real iff $C_{\mathrm{odd}}$ is real and $c(C_2)\in\{0,4\}$. For $2$-primary $C$ this holds iff $c(C)\in\{0,4\}$, iff $2[C]=0$ in $W_{\mathrm{pt}}(2)$.*

**Proof.** Let $C$ be a finite metric group and write $C=\bigoplus_p C_p$ for its Sylow decomposition. The following are equivalent:
  (i) $C$ is realifiable: there is a real finite metric group $B$ with $B\oplus C$ real;
  (ii) $C_{\mathrm{odd}}$ is real and $c(C_2)\in\{0,4\}\pmod 8$;
  (iii) $C_{\mathrm{odd}}$ is real and $c(C)\in\{0,4\}\pmod 8$.
  For $2$-primary $C$: $C$ is realifiable iff $c(C)\in\{0,4\}$ iff $2[C]=0$ in $W_{\mathrm{pt}}(2)$.
  **(i)$\Rightarrow$(ii).** Let $B$ be real and $A=B\oplus C$ real. For each prime $p$, $A_p=B_p\oplus C_p$ with $A_p,B_p$ real (Theorem 2.1(4)). For an odd prime $p$: if $p\equiv1\pmod4$ then $C_p$ is real by `thm:odd`(2); if $p\equiv3\pmod4$, the layer multiplicities satisfy $m_k(A_p)=m_k(B_p)+m_k(C_p)$, and $m_k(A_p),m_k(B_p)$ are even, so $m_k(C_p)$ is even and $C_p$ is real by `thm:odd`(2). Hence $C_{\mathrm{odd}}$ is real. Since $A$ and $B$ are real, $c(-A)=c(A)$, so $c(A)=-c(A)$ and $c(A)\in\{0,4\}$; likewise $c(B)\in\{0,4\}$. Additivity of $c$ under orthogonal sums gives $c(C)=c(A)-c(B)\in\{0,4\}$. Since $C_{\mathrm{odd}}$ is real, $c(C_{\mathrm{odd}})\in\{0,4\}$, hence $c(C_2)=c(C)-c(C_{\mathrm{odd}})\in\{0,4\}$.
  **(ii)$\Leftrightarrow$(iii).** If $C_{\mathrm{odd}}$ is real then $c(C_{\mathrm{odd}})\in\{0,4\}$, so $c(C_2)\in\{0,4\}$ iff $c(C)=c(C_2)+c(C_{\mathrm{odd}})\in\{0,4\}$.
  **(ii)$\Rightarrow$(i).** Let $C_2=\bigoplus_i C_{r_i}(t_i)\oplus\bigoplus_j E_{s_j}\oplus\bigoplus_k F_{u_k}$ be a Wall–Durfee decomposition. By Lemma 3.2 of `.ultramath/​smxshs6e8/​m3/​report.md`, $\sum_i t_i\equiv c(C_2)\equiv0\pmod4$. Let $\operatorname{occ}=\{r_i\}$; if $\operatorname{occ}=\varnothing$ then $C_2$ is a sum of $E$-, $F$-blocks, which are real (explicit anti-isometries as in Theorem 2.2), and $C=C_2\oplus C_{\mathrm{odd}}$ is a sum of two real forms, so $B=0$ works. If $\operatorname{occ}\ne\varnothing$, let $G$ be the union of all gaps: the integers $r$ strictly between $\min\operatorname{occ}$ and $\max\operatorname{occ}$ with $r\notin\operatorname{occ}$. Put
  $$B:=\bigoplus_{r\in G}\bigl(C_r(1)\oplus C_r(3)\bigr).$$
  The cyclic support of $B$ is exactly $G$, whose runs are the individual gaps between consecutive runs of $C_2$; every such run contains $C_r(1)\oplus C_r(3)$ at each of its exponents, so its run sum is $4|{\rm gap}|\equiv0\pmod4$. Hence $B$ is real by (BC′). In $B\oplus C_2$ the cyclic support is the full interval $[\min\operatorname{occ},\max\operatorname{occ}]$, a single run, whose run sum is $\sum_i t_i+\sum_{r\in G}(1+3)\equiv0+0\pmod4$, so $B\oplus C_2$ is real by (BC′). Finally $B\oplus C=(B\oplus C_2)\oplus C_{\mathrm{odd}}$ is an orthogonal sum of two real forms, hence real. Thus $C$ is realifiable.
  **$2$-primary equivalence.** For $2$-primary $C$, $C_{\mathrm{odd}}=0$ is real, so (ii)$\Leftrightarrow c(C)\in\{0,4\}$. The equality with $2[C]=0$ in $W_{\mathrm{pt}}(2)$ uses the structural input $W_{\mathrm{pt}}(2)\cong\mathbb Z/8\oplus\mathbb Z/2$ with $c$ the projection to $\mathbb Z/8$: writing $[C]=(a,b)$ one has $2[C]=(2a,0)$, which vanishes iff $a\in\{0,4\}\bmod8$, i.e. iff $c(C)\in\{0,4\}$. $\square$
  **The Witt condition $2[C]=0$ is not sufficient in general.** For $C=O(3,1,1)\oplus O(3,3,1)$ (order $3\cdot27=81$) one has $m_1=m_3=1$ odd, so $C$ is chiral by `thm:odd`(2); its Gauss phase is $c=2+2\equiv4\pmod8$. Since $W_{\mathrm{pt}}(3)\cong\mathbb Z/4$ and $c\colon W_{\mathrm{pt}}(3)\to2\mathbb Z/8$ is an isomorphism, $2[C]=0$, yet $C$ is not realifiable because its odd part $C_{\mathrm{odd}}=C$ is chiral, violating (ii). (Direct check in `verify/​verify_​gauss_​and_​examples.py`: the Gauss sum is $-1$, i.e. $c=4$, and exhaustive search over all $3^6$ endomorphisms finds no anti-isometry.)

The Witt condition $2[C]=0$ is **not** sufficient in general: $C=O(3,1,1)\oplus O(3,3,1)$ (order $81$, $c=4$) is chiral, hence not realifiable. Here $c$ is the Gauss-sum phase $\tau(q)=|A|^{-1/2}\sum_a e^{2\pi i q(a)}=e^{2\pi i c(A,q)/8}$.

**Restricted classes (§8.1).** There is no failure when $B$ or $C$ is cyclic, when $C$ is homogeneous, or when $B_2$ or $C_2$ has at most one cyclic block. Minimal defect orders: homogeneous $B$: $256$; $|\mathrm{occ}(B)|\le1$: $256$; metabolic $B$: $256$; metabolic $C$: $128$; same abstract group type $B\cong C$: $2^{16}$. The two-run case gives $m(C)=2^\sigma$ (gap length even) and $2^{\sigma+b}$ (gap length odd).

**Lagrangian case (§8.1).** The minimal odd order of a Lagrangian failure is $25$ ($(\mathbb Z_{25},a^2/25)$); order $9$ does not fail; the order-$16$ example $E_2$ is re-verified (order $16$ is minimal for characteristic Lagrangians).

### 2.3 The realification index $m(C)$: closed form for arbitrary runs

For a finite metric group $C$ put $m(C)=\min\{|B|: B\text{ real},\ B\oplus C\text{ real}\}$, with $m(C)=\infty$ if none. By Theorem 2.1, $m(C)=1$ for real $C$; by Theorem 2.3, for chiral $C$ the index is finite iff $C_{\mathrm{odd}}$ is real and $c(C_2)\in\{0,4\}$, and then $m(C)=m(C_2)$.

Let $C$ be $2$-primary, chiral and realifiable, with cyclic runs $I_j=[a_j,b_j]$ ($j=1,\dots,k$) of the occupied exponent set (a block $C_{r}(t)$ occupies exponent $r$, $t$ odd; runs are maximal consecutive integers). Put
$$s_j\equiv\sum_{r_i\in I_j}t_i\pmod 4,\qquad P_j=s_1+\cdots+s_j\pmod4\ \ (P_k\equiv0),$$
and the gap costs
$$E_j=\sum_{r=b_j+1}^{a_{j+1}-1}r+\mathbf 1_{\{a_{j+1}-b_j\text{ even}\}}\,b_j .$$

**Theorem 2.4 (closed form; §19 Theorem 1, extending §8.1).**
$$m(C)=2^{D(C)},\qquad D(C)=\sum_{\substack{1\le j\le k-1\\ P_j\not\equiv0\ (4)}}E_j .$$
*So forced gaps ($P_j\not\equiv0\bmod4$) each contribute their own cost and optional gaps ($P_j\equiv0$) contribute zero: for $k\ge3$ no gluing of gaps is ever strictly better. The index depends only on the run geometry and the run sums mod $4$ (not on multiplicities, $E/F$ blocks or individual labels).*

**Proof ingredients.** (BC′) block criterion of `reality.tex` (`blockcrit`), for $B$ real: $B\oplus C$ real iff the sum of the $C$-labels in every run of $\operatorname{occ}(B)\cup\operatorname{occ}(C)$ is $0\bmod4$; (i) exactly the gaps completely filled by $B$ disappear; (ii) a real $B$-run containing a gap hull $H(p,q)$ has exponent sum $\ge E(p,q)$; (iii) $E(p,q)\ge E(p,m)+E(m+1,q)$ with equality only in the degenerate cases described in §19. The canonical minimal realifier uses one block at each exponent of the extended hull $\widetilde H_j$ with half the labels $1$ and half $3$.

**Proof.** Let $C$ be $2$-primary, chiral and realifiable, with cyclic runs $I_j=[a_j,b_j]$ ($1\le j\le k$) of $\operatorname{occ}(C)$, run sums $s_j\equiv\sum_{r_i\in I_j}t_i\pmod4$, prefix sums $P_j=s_1+\cdots+s_j\pmod4$ ($P_0=0$, $P_k\equiv0$ since $C$ is realifiable, by Theorem 2.3 and Lemma 3.2 of `.ultramath/​smxshs6e8/​m3/​report.md`). For $1\le j\le k-1$ put
  $$G_j=\{b_j+1,\dots,a_{j+1}-1\},\qquad E_j=\sum_{r=b_j+1}^{a_{j+1}-1}r+\mathbf 1_{\{a_{j+1}-b_j\ \mathrm{even}\}}\,b_j.$$
  Note that $|G_j|=a_{j+1}-b_j-1$, so $a_{j+1}-b_j$ is even iff $|G_j|$ is odd. We prove
  $$m(C)=2^{D(C)},\qquad D(C)=\sum_{\substack{1\le j\le k-1\\ P_j\not\equiv0\ (4)}}E_j.$$
  For $1\le p\le q\le k-1$ abbreviate
  $$H(p,q):=[b_p+1,a_{q+1}-1]\ \supseteq\ \bigcup_{j=p}^{q}G_j,\qquad L(p,q)=|H(p,q)|=a_{q+1}-b_p-1,$$
  the interval hull of the gaps $G_p,\dots,G_q$ (it also contains the intermediate runs $I_{p+1},\dots,I_q$).
  $$E(p,q)=\sum_{r\in H(p,q)}r+\mathbf 1_{\{L(p,q)\ \mathrm{odd}\}}\,b_p .$$
  Thus $E(j,j)=E_j$. Call the gap $G_j$ **forced** if $P_j\not\equiv0\pmod4$ and **optional** otherwise.

  **Lemma 2.1 (reduction).** *If $C$ is chiral realifiable then $C_{\mathrm{odd}}$ is real, $C_2$ is chiral realifiable, and $m(C)=m(C_2)$. A minimal realifying $B$ may be taken cyclic $2$-primary (no odd part, no $E/F$-blocks).*
  *Proof.* Write $B=\bigoplus_pB_p$, $C=\bigoplus_pC_p$. Reality is prime-by-prime (Theorem 2.1(4)), so $B_p$ and $B_p\oplus C_p$ are real for every $p$. For odd $p$, $C_p$ is real by Theorem 2.3 (i)$\Rightarrow$(ii); for $p=2$, $B_2$ is real and $B_2\oplus C_2$ is real, so $|B|\ge|B_2|\ge m(C_2)$. Conversely, if $B_2$ is real with $B_2\oplus C_2$ real, then $B_2\oplus C=B_2\oplus C_2\oplus C_{\mathrm{odd}}$ is an orthogonal sum of real forms, hence real; so $m(C)\le m(C_2)$. Finally, removing $E/F$-blocks from a $2$-primary $B$ does not change (BC′) (they are invisible), hence preserves reality of $B$ and of $B\oplus C$ (completeness direction of (BC′) in both cases) while strictly decreasing the order. $\square$

  **Lemma 2.2 (gap-filling criterion).** *Let $C$ be $2$-primary realifiable with runs $I_1,\dots,I_k$ and gaps $G_j$, and let $B$ be a real $2$-primary form. Then*
  $$B\oplus C\ \text{is real}\iff G_j\subseteq\operatorname{occ}(B)\ \text{for every}\ j\ \text{with}\ P_j\not\equiv0\pmod4.$$
  *Proof.* Put $U=\operatorname{occ}(B)\cup\operatorname{occ}(C)$. The runs of $U$ are maximal intervals in $U$. For a run $W$ of $U$, the sum of the $t$-labels of the cyclic blocks of $B\oplus C$ in $W$ is the sum of the $C$-labels in $W$ plus the sum of the $B$-labels in $W$. Every run of $B$ meeting $W$ is contained in $W$, hence the $B$-contribution is a sum of complete $B$-runs, each $0\bmod4$ because $B$ is real. Therefore, by (BC′), $B\oplus C$ is real iff the sum of the $C$-labels in every run $W$ of $U$ is $0\bmod4$. The $C$-runs contained in a given $W$ are consecutive runs $I_p,\dots,I_q$ glued exactly across those gaps $G_p,\dots,G_{q-1}$ that are completely contained in $\operatorname{occ}(B)$; a gap not completely contained separates runs. Thus the runs of $U$ cut $\{1,\dots,k\}$ into consecutive blocks $0=j_0<j_1<\cdots<j_m=k$ whose sums are $P_{j_t}-P_{j_{t-1}}$; all are $0\bmod4$ iff $P_{j_t}=P_{j_{t-1}}=\cdots=P_0=0$ for every $t$, i.e. iff every boundary $j_t$ with $t<m$ (an unfilled gap) satisfies $P_{j_t}\equiv0\pmod4$. $\square$

  **Lemma 2.3 (cost of one $B$-run).** *Let $J$ be a run of a real $2$-primary form $B$ whose support contains the hull $H(p,q)$ (e.g. $J$ contains the gaps $G_p,\dots,G_q$); write $m_r$ for the number of cyclic blocks of $B$ at exponent $r$. Then the exponent sum of $J$ satisfies $\sum_{r\in J}r\,m_r\ge E(p,q)$. Equality holds iff $J=H(p,q)$ with $m_r=1$ for all $r\in J$ (when $L(p,q)$ is even), respectively $J=H(p,q)\cup\{b_p\}$ with $m_r=1$ for all $r\in J$ (when $L(p,q)$ is odd).*
  *Proof.* Let $J\supseteq H(p,q)$ be an interval (the support of the run). Since every label is odd and the run sum is $0\bmod4$, the total number $M=\sum_{r\in J}m_r$ of blocks in the run is even. Hence $\sum_{r\in J}r\,m_r\ge\sum_{r\in J}r$ if $|J|$ is even, and $\sum_{r\in J}r\,m_r\ge\sum_{r\in J}r+\min J$ if $|J|$ is odd (an extra block is cheapest at the smallest exponent). If $L(p,q)=|H|$ is even, then $\sum_{r\in J}r\ge\sum_{r\in H}r$, so the bound $E(p,q)=\sum_Hr$ holds and equality forces $J=H$ and $m_r=1$. If $L(p,q)$ is odd, then $J=H$ with one block per exponent is forbidden (odd $M$); the cheapest possibilities are to extend left by one exponent $b_p$ (support $[b_p,a_{q+1}-1]$ of even length, cost $\sum_Hr+b_p$, one block per exponent), or to keep $H$ and add one extra block at its smallest exponent $b_p+1$ (cost $\sum_Hr+b_p+1$). Extending right adds $a_{q+1}>b_p$; extending left by $\ge2$ exponents adds positive exponents and, because $|J|$ stays odd, also a parity correction at least $\min J$: if $b_p\ge2$ this costs at least $\sum_Hr+(b_p-1)+b_p+(b_p-1)=\sum_Hr+3b_p-2>\sum_Hr+b_p$, and if $b_p=1$ only one exponent can be added on the left. Hence the minimum is $E(p,q)=\sum_Hr+b_p$, attained exactly by $J=H\cup\{b_p\}$ with one block per exponent. $\square$

  **Lemma 2.4 (superadditivity of gap costs).** *For all $1\le p\le m<q\le k-1$,*
  $$E(p,q)\ge E(p,m)+E(m+1,q).$$
  *If $E(p,q)=\sum_{j=p}^qE(j,j)$ and $p<q$, then every intermediate run $I_{m+1}$ ($p\le m<q$) has length $1$ and the parity conditions of the case analysis hold; in particular the extended hulls $\widetilde H_j$ are adjacent and their union is unchanged by merging.*
  *Proof.* Put $L_1=a_{m+1}-b_p-1=L(p,m)$, $\ell=b_{m+1}-a_{m+1}+1=|I_{m+1}|\ge1$, $L_2=a_{q+1}-b_{m+1}-1=L(m+1,q)$, so $L(p,q)=L_1+\ell+L_2$, and $S=\sum_{r=a_{m+1}}^{b_{m+1}}r\ge b_{m+1}$. Using the definition of $E(\cdot,\cdot)$,
  $$E(p,q)-E(p,m)-E(m+1,q)=S+b_p\bigl(\mathbf 1_{\{L_1+\ell+L_2\ \mathrm{odd}\}}-\mathbf 1_{\{L_1\ \mathrm{odd}\}}\bigr)-b_{m+1}\mathbf 1_{\{L_2\ \mathrm{odd}\}}.$$
  Write $a=\mathbf 1_{\{L_1\ \mathrm{odd}\}}$, $b=\mathbf 1_{\{L_2\ \mathrm{odd}\}}$, $c=\ell\bmod2$; then $\mathbf 1_{\{L_1+\ell+L_2\ \mathrm{odd}\}}=a\oplus b\oplus c$ and the difference equals $\Delta=S+b_p(a\oplus b\oplus c-a)-b_{m+1}b$. The four cases are:

  - $a=0,b=0$: $\Delta=S+b_pc>0$.

  - $a=1,b=0$: $\Delta=S-b_pc>0$, since $S\ge b_{m+1}>b_p$.

  - $a=0,b=1$: $\Delta=S+b_p(1-c)-b_{m+1}\ge0$, with equality only when $c=1$ and $S=b_{m+1}$ (i.e. $\ell=1$).

  - $a=1,b=1$: $\Delta=S-b_p(1-c)-b_{m+1}$; if $c=1$ this is $S-b_{m+1}\ge0$ (equality only if $\ell=1$); if $c=0$ then $\ell\ge2$ and $S\ge2b_{m+1}-1$, while $2b_{m+1}-1-(b_p+b_{m+1})=b_{m+1}-b_p-1>0$ because $b_{m+1}\ge b_p+2(m+1-p)\ge b_p+2$; hence $\Delta>0$.
  This proves the inequality; equality at the split $m$ forces $b=1$ and $c=1$, i.e. $\ell(I_{m+1})=1$ and $L(m+1,q)$ odd (and then $a\oplus b\oplus c=a$, so $L(p,q)$ and $L_1$ have the same parity). If $E(p,q)=\sum_{j=p}^qE(j,j)$, apply the equality case at every split: for $m<q-1$, the split at $m+1$ gives $\ell(I_{m+2})=1$ and $L(m+2,q)$ odd, while $L(m+1,q)=|G_{m+1}|+\ell(I_{m+2})+L(m+2,q)$ is odd, so $|G_{m+1}|$ is odd; for $m=q-1$, the split at $q-1$ gives $|G_q|=L_2$ odd. Hence every intermediate run $I_{m+1}$ is a singleton and every gap $G_{m+1}$ has odd length. The extended hulls are therefore adjacent: $\widetilde H_t$ ends at $a_{t+1}-1$, while $\widetilde H_{t+1}=[b_{t+1},a_{t+2}-1]$ with $b_{t+1}=a_{t+1}$ starts at $a_{t+1}$, so $\widetilde H_t\cup\widetilde H_{t+1}$ is an interval and the union is unchanged by merging. Iterating gives $E(p,q)\ge\sum_{j=p}^qE(j,j)$. $\square$

  **Lower bound.** Let $B$ be a real $2$-primary form with $B\oplus C$ real; by Lemma 2.1 we may assume $B$ cyclic $2$-primary. By Lemma 2.2 every forced gap $G_j$ is contained in $\operatorname{occ}(B)$ and hence in a unique $B$-run $J$. Suppose $J$ contains the forced gaps $j_1<\cdots<j_r$; its support contains $H(j_1,j_r)$, so by Lemmas 2.3 and 2.4 its exponent sum is at least
  $$\sum_{i=1}^r E(j_i,j_i).$$
  Summing over the runs of $B$ (the forced gaps are partitioned among them) gives
  $$\log_2|B|=\sum_{r\in\operatorname{occ}(B)}r\,m_r\ \ge\ \sum_{\substack{1\le j\le k-1\\ P_j\not\equiv0}}E_j=D(C),$$
  so $m(C)\ge2^{D(C)}$.

  **Upper bound and canonical minimal realifier.** For each forced gap $j$ define the extended hull
  $$\widetilde H_j=\begin{cases}[b_j+1,a_{j+1}-1],&|G_j|\ \text{even},\\ [b_j,a_{j+1}-1],&|G_j|\ \text{odd}.\end{cases}$$
  Each $\widetilde H_j$ has even cardinality and $\sum_{r\in\widetilde H_j}r=E_j$. The intervals $\widetilde H_j$ are pairwise disjoint: $\widetilde H_j$ ends at $a_{j+1}-1$, while any later $\widetilde H_{j'}$ starts at $\ge b_{j'}\ge a_{j'}>a_{j+1}-1$. Let $H=\bigcup_{j\ \mathrm{forced}}\widetilde H_j$ with multiplicity $1$ at every exponent $r\in H$. Each connected component of $H$ is a union of consecutive $\widetilde H_j$'s, hence has even cardinality $2n$. For each component choose $n$ cyclic blocks with $t=1$ and $n$ blocks with $t=3$, and put $B=\bigoplus_{r\in H}C_r(t_r)$. Every run of $B$ is a component of $H$; it has $2n$ blocks and run sum $n\cdot1+n\cdot3=4n\equiv0\pmod4$, so $B$ is real by (BC′). Its support contains every forced gap $G_j\subseteq\widetilde H_j$, so $B\oplus C$ is real by Lemma 2.2. Its order is
  $$|B|=2^{\sum_{r\in H}r}=2^{\sum_{j\ \mathrm{forced}}\sum_{r\in\widetilde H_j}r}=2^{\sum_{j\ \mathrm{forced}}E_j}=2^{D(C)},$$
  proving $m(C)\le2^{D(C)}$ and hence the theorem. $\square$

**Corollary 2.5 (minimal support; §19 Corollary 1.1).** *Every minimiser has cyclic support $\bigcup_{j\ \mathrm{forced}}\widetilde H_j$, multiplicity one, labels free subject to run sum $0\bmod4$; optional gaps are never filled; ties occur only in the degenerate configurations of Lemma 2.4.*

**Proof.** Let $C$ be chiral realifiable $2$-primary and let $B$ be a minimiser of $m(C)$, i.e. a real $2$-primary form with $B\oplus C$ real and $|B|=2^{D(C)}$ (by Lemma 2.1 we may take $B$ cyclic). Let $H=\bigcup_{j\ \mathrm{forced}}\widetilde H_j$ be the canonical support of the proof of Theorem 2.4. Trace equality through the lower bound of the proof of Theorem 2.4:

  - Every run $J$ of $B$ must contain at least one forced gap, because a run containing no forced gap contributes a strictly positive exponent sum $\sum_{r\in J}r\,m_r\ge1$ to $\log_2|B|$ but is not needed in the lower bound $\sum_{\mathrm{forced}}E(j,j)$.

  - For a run $J$ containing forced gaps $j_1<\cdots<j_r$, equality requires both $\sum_{r\in J}r\,m_r=E(j_1,j_r)$ and $E(j_1,j_r)=\sum_{i=1}^rE(j_i,j_i)$.
  By the equality clause of Lemma 2.3, $\sum_{r\in J}r\,m_r=E(j_1,j_r)$ forces $J=\widetilde H(j_1,j_r)$ with multiplicity $1$ at every exponent, where $\widetilde H(p,q)=H(p,q)$ if $L(p,q)$ is even and $\widetilde H(p,q)=H(p,q)\cup\{b_p\}$ if $L(p,q)$ is odd. By the equality clause of Lemma 2.4, $E(j_1,j_r)=\sum_{j=j_1}^{j_r}E(j,j)$ forces every intermediate run $I_{m+1}$ ($j_1\le m<j_r$) to be a singleton and every gap $G_{m+1}$ to have odd length; in particular no gap between $j_1$ and $j_r$ is optional (an optional gap $G_m$ contributes $E(m,m)>0$ to $\sum_{j=j_1}^{j_r}E(j,j)$ but not to $D(C)$), so the forced gaps in $J$ form a consecutive string $j_1,j_1+1,\dots,j_r$ and the individual extended hulls $\widetilde H_{j_i}$ are adjacent with $\bigcup_{i=1}^r\widetilde H_{j_i}=\widetilde H(j_1,j_r)$. Hence the cyclic support of $B$ is exactly $H=\bigcup_{j\ \mathrm{forced}}\widetilde H_j$, with multiplicity $1$ at every exponent. Since every exponent of $H$ carries one cyclic block, the only remaining freedom is the choice of the odd labels $t_r$; the run condition is precisely that the sum of the labels on each connected component (run) of $H$ is $0\bmod4$, and any such choice makes $B$ real by (BC′). Optional gaps are never filled: a run consisting only of optional gaps is excluded above, and a run containing a forced gap and an optional gap would violate the equality just analysed (or, equivalently, Lemma 2.4 with a strict inequality unless degenerate, in which case the extended hulls are adjacent and the union is unchanged by merging). Ties occur only in the degenerate configurations of Lemma 2.4. $\square$

**Mixed-prime factorisation (source §29 Theorem 2).** For $C=\bigoplus_p C_p$ one has $m(C)=\prod_p m_p(C_p)$, where $m_p=1$ if $C_p$ is real, $m_p=\infty$ if $p$ is odd and $C_p$ chiral, and $m_2=m(C_2)$ is given by Theorem 2.4. So the $2$-primary closed form is the only non-trivial input.

**Proof.** For a finite metric group $C=\bigoplus_pC_p$, put $m(C)=\min\{|B|:B\ \text{real},\ B\oplus C\ \text{real}\}\in\mathbb N\cup\{\infty\}$. We claim
  $$m(C)=\prod_pm_p(C_p),\qquad m_p(C_p)=\begin{cases}1,&C_p\ \text{real},\\ \infty,&p\ \text{odd and }C_p\ \text{chiral},\\ m(C_2),&p=2.\end{cases}$$
  Reality is prime-by-prime: an anti-isometry preserves each Sylow subgroup (characteristic), and a direct sum of anti-isometries is an anti-isometry. Hence $B=\bigoplus_pB_p$ is real and $B\oplus C$ is real iff $B_p$ is real and $B_p\oplus C_p$ is real for every $p$. The minimisation over $B$ therefore factorises: $m(C)=\prod_p m_p(C_p)$ with $m_p(C_p)=\min\{|B_p|:B_p\ \text{real},\ B_p\oplus C_p\ \text{real}\}$ (the empty product being $1$). For odd $p$: if $C_p$ is real, $B_p=0$ works and $m_p=1$; if $C_p$ is chiral, then $p\equiv3\pmod4$ and some layer multiplicity $m_k(C_p)$ is odd (`thm:odd`(2)), while every real $B_p$ has all $m_k(B_p)$ even, so $m_k(B_p\oplus C_p)=m_k(B_p)+m_k(C_p)$ is odd and $B_p\oplus C_p$ is chiral by `thm:odd`(2); hence no real $B_p$ works and $m_p=\infty$. For $p=2$ this is the definition of $m(C_2)$, which by Theorem 2.4 equals $2^{D(C_2)}$ when $C_2$ is chiral realifiable and $1$ when $C_2$ is real. $\square$

**Theorem 2.6 (sharp extremal index; §19 Theorem 2).** *For $C$ chiral realifiable $2$-primary of order $2^e$, $e\ge4$:*
$$D(C)\le\begin{cases}\frac{(e-2)(e-1)}{2},&e\text{ even},\\[2pt]\frac{(e-2)(e-1)}{2}-1,&e\text{ odd},\end{cases}$$
*attained by $C=C_1(1)\oplus C_{e-1}(3)$, so $m(C)=2^{\binom{e-1}{2}}$ respectively $2^{\binom{e-1}{2}-1}$.*

**Proof.** Let $C$ be chiral realifiable $2$-primary of order $2^e$, $e\ge4$, and let $H=\bigcup_{j\ \mathrm{forced}}\widetilde H_j$ be as in the proof of Theorem 2.4. Then $D(C)=\sum_{r\in H}r$, and $H$ is an even-cardinality subset of $\{1,\dots,M\}$ where $M=\max H$ (each $\widetilde H_j$ has even cardinality). The maximal sum of an even-cardinality subset of $\{1,\dots,M\}$ is
  $$\sum_{r=1}^{M}r=\binom{M+1}{2}\quad(M\ \text{even}),\qquad \binom{M+1}{2}-1\quad(M\ \text{odd})$$
  (for $M$ odd, $\{1,\dots,M\}$ has odd cardinality, so the largest even-cardinality subset is $\{2,\dots,M\}$). Thus
  $$D(C)\le\begin{cases}\binom{M+1}{2},&M\ \text{even},\\[2pt] \binom{M+1}{2}-1,&M\ \text{odd}.\end{cases}\tag{10}$$
  Let $j_*$ be a forced gap whose extended hull reaches $M$; then $a_{j_*+1}-1=M$, so $M+1=a_{j_*+1}$ is an occupied exponent of $C$. Let $j_{\min}$ be the first forced gap; then $b_{j_{\min}}$ is an occupied exponent with $1\le b_{j_{\min}}\le M$ (if $G_{j_{\min}}$ is odd it is included in $\widetilde H_{j_{\min}}$; if even it is one less than its start). These two occupied exponents $M+1$ and $b_{j_{\min}}$ are distinct, so
  $$e=\log_2|C|=\sum_{\text{cyclic blocks}}r+2\sum_{E/F\text{ blocks}}r\ \ge\ (M+1)+b_{j_{\min}}\ \ge\ M+2.$$
  Now let $e$ be even: then $M\le e-2$. If $M$ is even, (10) gives $D(C)\le\binom{M+1}{2}\le\binom{e-1}{2}$; if $M$ is odd, (10) gives $D(C)\le\binom{M+1}{2}-1<\binom{M+1}{2}\le\binom{e-1}{2}$. Let $e$ be odd (so $e\ge5$): if $M$ is odd then $M\le e-2$ and (10) gives $D(C)\le\binom{e-1}{2}-1$; if $M$ is even then $M\le e-3$ and $D(C)\le\binom{e-2}{2}\le\binom{e-1}{2}-1$. This proves
  $$D(C)\le\begin{cases}\dfrac{(e-2)(e-1)}2,&e\ \text{even},\\[4pt]\dfrac{(e-2)(e-1)}2-1,&e\ \text{odd}.\end{cases}$$
  For $C=C_1(1)\oplus C_{e-1}(3)$ (order $2^{1+(e-1)}=2^e$), the runs are $I_1=[1,1]$ with sum $1$ and $I_2=[e-1,e-1]$ with sum $3$; the only gap is $G_1=\{2,\dots,e-2\}$ of length $e-3$, and $P_1=1\not\equiv0$, so it is forced. The formula of Theorem 2.4 gives
  $$D=\sum_{r=2}^{e-2}r+\mathbf 1_{\{e-3\ \text{odd}\}}\cdot1=\begin{cases}\binom{e-1}{2},&e\ \text{even},\\[2pt]\binom{e-1}{2}-1,&e\ \text{odd},\end{cases}$$
  which attains the bound; hence $m(C)=2^{\binom{e-1}{2}}$ respectively $2^{\binom{e-1}{2}-1}$. $\square$

![The realification index on an illustrative chiral realifiable form $C_2(1)\oplus C_3(1)\oplus C_6(1)^2\oplus C_{10}(1)\oplus C_{11}(3)$. Runs $I_1=[2,3]$ ($s_1=2$), $I_2=[6]$ ($s_2=2$), $I_3=[10,11]$ ($s_3\equiv0\bmod4$). The forced gap ($P_1=s_1\not\equiv0$) costs $E_1=4+5=9$; the optional gap ($P_2=s_1+s_2\equiv0$) costs $E_2=7+8+9+6=30$ but contributes $0$. Hence $D(C)=9$ and $m(C)=2^9=512$ (Theorem 2.4).](figs/p2_fig1_realification.pdf){width=95%}

**Certificates (§19).** `verify_all.py` (~13 s, `ALL CERTIFICATES PASSED`): Part A — all $131\,680$ $2$-primary multisets of exponent $\le14$: closed formula $=$ shortest-path DP $=$ explicit minimiser ($14\,960$ chiral realifiable, max $D=78$ at $e=14$); Part B — brute force over all $1800$ chiral realifiable $C$ and $2175$ real cyclic $B$; Part C — $E/F$ blocks never help; Part D — $351$-class census through order $128$ ($51$ real, $38$ chiral realifiable, all two-run; $m$-distribution $2^3\!:\!6$, $2^5\!:\!16$, $2^7\!:\!8$, $2^{10}\!:\!4$, $2^{14}\!:\!4$); Part E — extremal $D$ for $e=4,\dots,14$: $3,5,10,14,21,27,36,44,55,65,78$; Part F — three- and four-run examples. Scripts: `.ultramath/​smxt17dko/​m8/​realindex.py`, `verify_all.py`.

**Scope and open.** §19 is conditional on the block criterion (BC′) (likewise §8, §15, §16); §5.3 records that (BC′) is a theorem modulo the $2$-primary classification (Kawauchi–Kojima/Miranda). Open: a self-contained proof of this input; anti-involution-stable and pointwise-fixed Lagrangians (see §4).

## 3. Anti-involutions for $2$-primary finite metric groups

### 3.1 Single blocks and pairs

* **Single blocks and pairs (§8.3).** $E_r$ has an anti-involution for all $r$; $F_r$ iff $r\le2$; for $r\ge3$, $C_r(a)\oplus C_r(b)$ is real iff $a+b\equiv0\pmod4$ and admits an anti-involution iff $a+b\equiv0\pmod8$. Hence $F_r$ ($r\ge3$) and $C_r(1)\oplus C_r(3)$ ($r\ge3$) are infinite families of real square-order $2$-primary forms with no anti-involution.

* **Positive criterion (§8.3).** Every real square-order $2$-primary form whose blocks all have exponent $\le2$ (group exponent dividing $4$) admits an anti-involution (zero-sum atom decomposition, 23 certified square atoms, doubling lemma).

* **Failure of truncation (§8.3).** $F_2\oplus F_5$ has no anti-involution although its clamp-to-4 form $F_2\oplus F_4$ does.

### 3.2 The complete two-block classification

**Theorem 3.1 (consecutive cyclic exponents; §15 Theorem 2).** *For every $r\ge2$ and all odd $a,b$, $C_r(a)\oplus C_{r-1}(b)$ admits no anti-involution.* (Hand proof from the involution and anti-isometry congruences; covers the infinite mixed-exponent family containing the order-$8$ minimal example $C_2(3)\oplus C_1(1)$.)

**Proof.** Let $r\ge2$ and let $a,b$ be odd. Put $A=\mathbb Z/2^r e\oplus\mathbb Z/2^{r-1}f$ with
  $$q(xe+yf)=\frac{a x^2}{2^{r+1}}+\frac{b y^2}{2^r},\qquad\text{so}\quad b_A((x,y),(x',y'))=\frac{a\,xx'}{2^r}+\frac{2b\,yy'}{2^r}.$$
  Suppose $\sigma\in\operatorname{Aut}(A)$ is an anti-involution. Write $\sigma(e)=\alpha e+\beta f$, $\sigma(f)=\gamma e+\delta f$. Since $f$ has order $2^{r-1}$, $2^{r-1}\sigma(f)=0$ gives $2^{r-1}\gamma\equiv0\pmod{2^r}$, i.e. $\gamma=2\gamma'$; invertibility of $\sigma$ forces $\alpha,\delta$ odd.
  The relation $\sigma^2=\mathrm{id}$ on the two generators gives
  $$\alpha^2+2\beta\gamma'\equiv1\pmod{2^r},\qquad \beta(\alpha+\delta)\equiv0\pmod{2^{r-1}},$$
  $$2\gamma'(\alpha+\delta)\equiv0\pmod{2^r},\qquad 2\beta\gamma'+\delta^2\equiv1\pmod{2^{r-1}}.\tag{S}$$
  The anti-isometry conditions $q(\sigma e)=-q(e)$, $q(\sigma f)=-q(f)$ and $b_A(\sigma e,\sigma f)=-b_A(e,f)=0$ give
  $$a(\alpha^2+1)+2b\beta^2\equiv0\pmod{2^{r+1}},\qquad 2a\gamma'^2+b(\delta^2+1)\equiv0\pmod{2^r},\qquad a\alpha\gamma'+b\beta\delta\equiv0\pmod{2^{r-1}}.\tag{A}$$
  Since $\alpha,\delta$ are odd, $\alpha^2\equiv\delta^2\equiv1\pmod 8$.

  - If $\beta$ were even, reducing the first congruence of (A) modulo $8$ (valid for $r\ge2$) would give $2a\equiv0\pmod8$, impossible as $a$ is odd. Hence $\beta$ is odd.

  - If $r\ge3$, reducing the second congruence of (A) modulo $8$ gives $2a\gamma'^2+2b\equiv0\pmod8$, i.e. $a\gamma'^2+b\equiv0\pmod4$; if $\gamma'$ were even this would give $b\equiv0\pmod4$, impossible. Hence $\gamma'$ is odd. If $r=2$, the third congruence of (A) modulo $2$ is $a\alpha\gamma'+b\beta\delta\equiv\gamma'+1\equiv0\pmod2$ (all of $a,\alpha,b,\beta,\delta$ are odd), so again $\gamma'$ is odd.

  - Now reduce the first congruence of (S) modulo $4$ (valid for $r\ge2$): using $\alpha^2\equiv1\pmod4$ we get $2\beta\gamma'\equiv0\pmod4$, contradicting $\beta,\gamma'$ both odd.
  Hence no anti-involution exists. (The proof did not use $a+b\equiv0\pmod4$; the statement holds for all odd $a,b$.) $\square$

**Theorem 3.2 ($E$–$F$ and $F$–$F$ pairs; §15 Theorem 3).** *For $s,r\ge1$:*

1. *$E_s\oplus F_r$ admits an anti-involution iff $r\le2$ or $(s,r)=(1,3)$;*

2. *$F_s\oplus F_r$ ($s\le r$) admits one iff $r=s$, $r=s+2$, or $(s,r)=(1,2)$.*

**Proof.** For $s,r\ge1$ we prove: (1) $E_s\oplus F_r$ admits an anti-involution iff $r\le2$ or $(s,r)=(1,3)$; (2) $F_s\oplus F_r$ ($s\le r$) admits one iff $r=s$, $r=s+2$, or $(s,r)=(1,2)$.
  We use the block forms $q_{E_s}(x)=\frac{x_1x_2}{2^s}$, $q_{F_r}(y)=\frac{N(y)}{2^r}$ with $N(y)=y_1^2+y_1y_2+y_2^2=\frac12y^{\mathsf T}Gy$, $G=\begin{pmatrix}2&1\\1&2\end{pmatrix}$, and polar forms $\beta_E(x,x')/2^s$, $\beta_F(y,y')/2^r$ with $\beta_E(x,x')=x_1x_2'+x_2x_1'$ and $\beta_F(y,y')=y^{\mathsf T}Gy$. Note $\beta_E(e_1,e_1)=\beta_E(e_2,e_2)=0$, $\beta_E(e_1,e_2)=1$, $\beta_F(e_1,e_1)=\beta_F(e_2,e_2)=2$, $\beta_F(e_1,e_2)=1$.

  **Lemma 3.1 (D-system).** *There is no matrix $D\in M_2(\mathbb Z/8)$ satisfying*
  $$D^2\equiv I,\qquad D^{\mathsf T}GD\equiv-G\pmod8.\tag{D}$$
  *Proof.* Direct exhaustive check over all $8^4=4096$ matrices (`verify/​verify_​sec3.py`; source `limit_​systems.check_​D_​mod8()`): no solution. $\square$

  **Sufficiency (both statements).** The following explicit anti-involutions are verified on all elements of the respective groups in `verify/​verify_​certificates_​explicit.py` and basis-checked in `verify/​verify_​sec3.py`:

  - $E_s$: $\sigma(x,y)=(x,-y)$ for every $s\ge1$ ($q(x,-y)=-q(x,y)$, $\sigma^2=\mathrm{id}$).

  - $F_1$: the identity ($q$ takes values in $\{0,\tfrac12\}$ on $(\mathbb Z/2)^2$, so $q=-q$). $F_2$: the matrix $M=\begin{pmatrix}1&2\\2&3\end{pmatrix}\bmod4$, checked over all $16$ elements.

  - $E_1\oplus F_3$: in the basis $(e_1,e_2,f_1,f_2)$ of orders $(2,2,8,8)$,
    $$\sigma(e_1)=e_1+4f_1,\quad \sigma(e_2)=e_2+4f_2,\quad \sigma(f_1)=e_1+f_1+2f_2,\quad \sigma(f_2)=e_2+6f_1+7f_2,$$
    checked exhaustively over all $256$ elements.

  - $r\le2$: $E_s\oplus F_r$ is the direct sum of the anti-involutions of $E_s$ and $F_1$ or $F_2$.

  - $F_s\oplus F_s$: the doubling/swap lemma (M6 report §3.1, lines 150–163): if $\varphi\colon(F_s,q)\to(F_s,-q)$ is an anti-isometry, then $\sigma(x,y)=(\varphi^{-1}y,\varphi x)$ is an anti-involution of $F_s\oplus F_s$. Here $F_s$ is real for every $s$: the matrix $\begin{pmatrix}1&-y_0\\ y_0&1+y_0\end{pmatrix}$ with $y_0^2+y_0+2\equiv0\pmod{2^{s+1}}$ (a Hensel lift of $y_0=1\bmod4$, derivative $2y_0+1$ odd) is an anti-isometry, because
    $$N(x-y_0y,\ y_0x+(1+y_0)y)+N(x,y)=(y_0^2+y_0+2)N(x,y)\equiv0\pmod{2^{s+1}}$$
    (symbolic identity checked in `verify/​verify_​sec3.py` via `sympy`; explicit basis checks for $s\le10$). Note the matrix is not required to be an involution.

  - $(s,r)=(1,2)$: direct sum of the anti-involutions of $F_1$ and $F_2$.

  - $F_s\oplus F_{s+2}$: put $G=\begin{pmatrix}2&1\\1&2\end{pmatrix}$, $M=\begin{pmatrix}1&2\\-2&-1\end{pmatrix}$, $C=-5/3\in\mathbb Z_2^\times$. Since $C\equiv1\pmod8$, $C$ is a square in $\mathbb Z_2^\times$; choose $w\in\mathbb Z_2^\times$ with $w^2=C$, and set $u_s=w\bmod2^s$, $v_s=-w\bmod2^{s+2}$. On the basis $e$ of $F_s$ and $f$ of $F_{s+2}$ define
    $$\sigma(e)=u_sMe+4f,\qquad \sigma(f)=-e+v_sMf.$$
    The identities $M^2=-3I$, $M^{\mathsf T}G+GM=0$, $M^{\mathsf T}GM=3G$ hold (symbolic check), whence
    $$\sigma^2(e)=u_sM\sigma(e)+4\sigma(f)=(-3u_s^2-4)e+4(u_s+v_s)Mf\equiv e,$$
    $$\sigma^2(f)=-\sigma(e)+v_sM\sigma(f)=-(u_s+v_s)Me+(-4-3v_s^2)f\equiv f$$
    (using $u_s^2\equiv v_s^2\equiv C=-5/3$, $u_s+v_s\equiv0\bmod2^s$), and the block matrix $M_{\mathrm{big}}=\begin{pmatrix}u_sM&-I\\4I&v_sM\end{pmatrix}$ satisfies $M_{\mathrm{big}}^{\mathsf T}\operatorname{diag}(4G,G)M_{\mathrm{big}}=-\operatorname{diag}(4G,G)$ modulo $2^{s+3}$ on the moduli $(2^s,2^s,2^{s+2},2^{s+2})$ (symbolic check: $x^{\mathsf T}(M_{\mathrm{big}}^{\mathsf T}\operatorname{diag}(4G,G)M_{\mathrm{big}}+\operatorname{diag}(4G,G))x=24(u_s^2+\tfrac53)N(e)+6(v_s^2+\tfrac53)N(f)+24(u_s+v_s)(e_1f_2-e_2f_1)$, divisible by $2^{s+3}$ because $u_s+v_s\equiv0\pmod{2^s}$, $u_s^2\equiv-\tfrac53\pmod{2^s}$ and $v_s^2\equiv-\tfrac53\pmod{2^{s+2}}$), which is exactly $q_{F_s\oplus F_{s+2}}(\sigma x)=-q_{F_s\oplus F_{s+2}}(x)$. Basis checks pass for $s=1,\dots,12$ and exhaustive checks for $s\le2$ (`verify/​verify_​sec3.py`; source `family_FsFs2.py` verifies $s\le20$).

  **Necessity for $E_s\oplus F_r$.** Suppose $\sigma$ is an anti-involution of $E_s\oplus F_r$ with basis $e_1,e_2$ of order $2^s$ and $f_1,f_2$ of order $2^r$. We distinguish cases.

  - **Case (A): $r\ge s+3$.** Write
    $$\sigma(e_j)=\sum_iA_{ij}e_i+2^{r-s}\sum_iB_{ij}f_i,\qquad \sigma(f_j)=\sum_iC_{ij}e_i+\sum_iD_{ij}f_i$$
    with $A,B,C\in M_2(\mathbb Z/2^s)$ and $D\in M_2(\mathbb Z/2^r)$ (the factor $2^{r-s}$ is forced by $2^s\sigma(e_j)=0$ in the $f$-part). The $F_r$-parts of $q(\sigma f_j)=-q(f_j)$, $b(\sigma f_i,\sigma f_j)=-b(f_i,f_j)$ and $\sigma^2=\mathrm{id}$ give modulo $2^r$:
    $$2^{r-s}C_{1j}C_{2j}+N(D_j)+1\equiv0,\qquad 2^{r-s}\beta_E(C_i,C_j)+\beta_F(D_i,D_j)+G_{ij}\equiv0,\qquad 2^{r-s}BC+D^2\equiv I.$$
    Reducing modulo $8$ (valid as $r\ge3$ and $r-s\ge3$) yields $N(D_j)+1\equiv0$, $D^{\mathsf T}GD\equiv-G$ and $D^2\equiv I\pmod8$, so $D\bmod8$ satisfies (D), contradicting Lemma 3.1.

  - **Case (B): $s\ge r\ge3$.** Put $d=s-r\ge0$ and write
    $$\sigma(e_j)=\sum_iA_{ij}e_i+\sum_iB_{ij}f_i,\qquad \sigma(f_j)=2^d\sum_iC_{ij}e_i+\sum_iD_{ij}f_i,$$
    with $A\in M_2(\mathbb Z/2^s)$ and $B,C,D\in M_2(\mathbb Z/2^r)$. The conditions $q\circ\sigma=-q$ on generators, $b(\sigma\cdot,\sigma\cdot)=-b$ on pairs of generators, and $\sigma^2=\mathrm{id}$ are equivalent to the following system (the $A$-equations are modulo $2^s$, the $C,D$-equations modulo $2^r$):
    $$\begin{aligned}
    &A_{1j}A_{2j}+2^dN(B_{\cdot j})\equiv0, && 2^dC_{1j}C_{2j}+N(D_{\cdot j})+1\equiv0 &&(j=1,2),\\
    &\beta_E(A_{\cdot i},A_{\cdot j})+2^d\beta_F(B_{\cdot i},B_{\cdot j})+\beta_E(e_i,e_j)\equiv0, && \beta_E(A_{\cdot i},C_{\cdot j})+\beta_F(B_{\cdot i},D_{\cdot j})\equiv0,\\
    &2^d\beta_E(C_{\cdot i},C_{\cdot j})+\beta_F(D_{\cdot i},D_{\cdot j})+G_{ij}\equiv0 &&(i,j=1,2),
    \end{aligned}$$
    together with the four blocks of $\begin{pmatrix}A&2^dC\\ B&D\end{pmatrix}^2=I$ (i.e. $A^2+2^dCB\equiv I$, $2^d(AC+CD)\equiv0$, $BA+DB\equiv0$, $2^dB C+D^2\equiv I$). Reducing modulo $8$ (valid as $r\ge3$) leaves a finite system depending on $d$ only through $2^d\bmod8$, i.e. through $d\in\{0,1,2,\ge3\}$. All four resulting systems over $M_2(\mathbb Z/8)^4$ are UNSAT (Glucose4 and Cadical195; `verify/​limit_​systems_​fixed2.py::limit_​d_​cnf(d,3)` and `verify/verify_sat.py`). Hence no solution exists.

  - **Case (C): $r=s+e$, $e\in\{1,2\}$, $s\ge3$.** Write
    $$\sigma(e_j)=\sum_iA_{ij}e_i+2^e\sum_iB'_{ij}f_i,\qquad \sigma(f_j)=\sum_iC_{ij}e_i+\sum_iD_{ij}f_i$$
    with $A,B',C\in M_2(\mathbb Z/2^s)$ and $D\in M_2(\mathbb Z/2^{s+e})$. The defining conditions are equivalent to
    $$\begin{aligned}
    &A_{1j}A_{2j}+2^eN(B'_{\cdot j})\equiv0\ (2^s), && 2^eC_{1j}C_{2j}+N(D_{\cdot j})+1\equiv0\ (2^{s+e}),\\
    &\beta_E(A_{\cdot i},A_{\cdot j})+2^e\beta_F(B'_{\cdot i},B'_{\cdot j})+\beta_E(e_i,e_j)\equiv0\ (2^s), && \beta_E(A_{\cdot i},C_{\cdot j})+\beta_F(B'_{\cdot i},D_{\cdot j})\equiv0\ (2^s),\\
    &2^e\beta_E(C_{\cdot i},C_{\cdot j})+\beta_F(D_{\cdot i},D_{\cdot j})+G_{ij}\equiv0\ (2^{s+e}),
    \end{aligned}$$
    together with the blocks of $\begin{pmatrix}A&C\\2^eB'&D\end{pmatrix}^2=I$: $A^2+2^eCB'\equiv I\ (2^s)$, $AC+CD\equiv0\ (2^s)$, $B'A+DB'\equiv0\ (2^s)$, $2^eB'C+D^2\equiv I\ (2^{s+e})$. Reducing modulo $8$ (valid as $s\ge3$) gives a finite system depending on $e\in\{1,2\}$ only, which is UNSAT for $e=1$ and $e=2$ (Glucose4 and Cadical195; `verify/​limit_​systems_​fixed2.py::limit_​e_​cnf(e,3)` and `verify/verify_sat.py`).

  - **Remaining finite cases.** The pairs not covered by (A)–(C) are $E_1\oplus F_2$ and $E_2\oplus F_2$ ($r\le2$, **yes** above), $E_1\oplus F_3$ (**yes** above), and $E_2\oplus F_3$, $E_2\oplus F_4$, which are **UNSAT** by the exact bit-blasted encoding (`verify/verify_sat.py`, Glucose4 and Cadical195) and independently by the backtracking solver `smxshs6e8/m6/solve` (`NOTFOUND` for both; `E_2\oplus F_4` is also M6's order-4096 failure index 708 and $E_2\oplus F_3$ is index 713 at order 1024).
  These cases exhaust all $s,r\ge1$: if $r\le2$ we are in the first case; if $r\ge3$ and $s\ge3$, then either $r\ge s+3$ (A), or $r\le s$ (B), or $r=s+1$ or $s+2$ (C); if $s\le2$ and $r\ge3$, then either $(s,r)=(1,3)$ or $E_2\oplus F_3$, $E_2\oplus F_4$. This proves (1).

  **Necessity for $F_s\oplus F_r$ ($s\le r$).**

  - **$r\ge s+3$.** Write $\sigma(e_j)=\sum_iA_{ij}e_i+2^{r-s}\sum_iB_{ij}f_i$, $\sigma(f_j)=\sum_iC_{ij}e_i+\sum_iD_{ij}f_i$ with $A,B,C\in M_2(\mathbb Z/2^s)$ and $D\in M_2(\mathbb Z/2^r)$. The $F_r$-parts of $q(\sigma f_j)=-q(f_j)$, $b(\sigma f_i,\sigma f_j)=-b(f_i,f_j)$ and $\sigma^2=\mathrm{id}$ give modulo $2^r$:
    $$2^{r-s}N(C_j)+N(D_j)+1\equiv0,\qquad 2^{r-s}\beta_F(C_i,C_j)+\beta_F(D_i,D_j)+G_{ij}\equiv0,\qquad 2^{r-s}BC+D^2\equiv I.$$
    Reducing modulo $8$ (as $r\ge3$, $r-s\ge3$) shows that $D\bmod8$ satisfies (D), contradicting Lemma 3.1.

  - **$r=s+1$, $s\ge2$ (reduction to $F_2\oplus F_3$).** Write
    $$\sigma(e_j)=\sum_iA_{ij}e_i+2\sum_iB_{ij}f_i,\qquad \sigma(f_j)=\sum_iC_{ij}e_i+\sum_iD_{ij}f_i,$$
    with $A,B,C\in M_2(\mathbb Z/2^s)$ and $D\in M_2(\mathbb Z/2^{s+1})$ (the factor $2$ is forced by $2^s\gamma\equiv0\pmod{2^{s+1}}$). Put $A'=A\bmod4$, $B'=B\bmod4$, $C'=C\bmod4$, $D'=D\bmod8$. Multiplying the defining congruences of $F_s\oplus F_{s+1}$ by $2^{s+1}$ and reducing modulo $8$ shows term by term that $(A',B',C',D')$ satisfies the defining congruences of $F_2\oplus F_3$ (matrix $\begin{pmatrix}A'&C'\\2B'&D'\end{pmatrix}$): the $(e,e)$-quadratic equation becomes $2N(A')+4N(B')+2\equiv0\pmod8$, the $(f,f)$-equation becomes $2N(C')+N(D')+1\equiv0\pmod8$, the cross equation becomes $2\beta_F(A'_i,C'_j)+2\beta_F(B'_i,D'_j)\equiv0\pmod8$, the $(e,e)$-polar equation becomes $2\beta_F(A'_i,A'_j)+4\beta_F(B'_i,B'_j)+2G_{ij}\equiv0\pmod8$, the $(f,f)$-polar equation becomes $2\beta_F(C'_i,C'_j)+\beta_F(D'_i,D'_j)+G_{ij}\equiv0\pmod8$, and the square blocks become the blocks of $\begin{pmatrix}A'&C'\\2B'&D'\end{pmatrix}^2=I$ modulo $4,4,4,8$ (all valid since $s\ge2$). Thus any solution of $F_s\oplus F_{s+1}$ would give one of $F_2\oplus F_3$, which is UNSAT (Glucose4 and Cadical195 in `verify/verify_sat.py`; M6's backtracking solver `solve` returns `NOTFOUND`).

  - The remaining cases are $r=s$ (**yes**, doubling), $r=s+2$ (**yes**, explicit family), $(s,r)=(1,2)$ (**yes**), and $r=s+1$ with $s=1$, i.e. $(1,2)$ already covered. This proves (2). $\square$

**Corollary 3.3 (two-block classification; §15 Corollary 4).** *Every $2$-primary form with a Wall–Durfee decomposition into at most two blocks is classified:* single $E_r$ all, $F_r$ iff $r\le2$, $C_r(a)$ never; $C_r(a)\oplus C_r(b)$ yes iff $r\le2$ and $a+b\equiv0\ (4)$, or $r\ge3$ and $a+b\equiv0\ (8)$; $C_r(a)\oplus C_{r-1}(b)$ never; $|r-s|\ge2$ cyclic pairs and $C\oplus E$, $C\oplus F$ never; $E_s\oplus E_r$ always; $E_s\oplus F_r$ and $F_s\oplus F_r$ as in Theorem 3.2.

**Proof.** We go through all block multisets with at most two Wall–Durfee blocks. Recall the elementary direction of (BC′): if a $2$-primary form is real then the sum of the $t$-labels over every run is $0\bmod4$ (this direction needs no completeness input; it follows from Fourier inversion and the explicit block Gauss sums, see the block formulas recalled in §5.3). We use it only to certify non-reality (hence non-existence of an anti-involution, since an anti-involution is an anti-isometry).

  1. **Single blocks.** $E_r$: yes for all $r$ via $(x,y)\mapsto(x,-y)$ (M6 Theorem 2(a)). $F_r$: yes iff $r\le2$; for $r=1$ the identity, for $r=2$ the matrix $\begin{pmatrix}1&2\\2&3\end{pmatrix}\bmod4$, for $r\ge3$ none. The last assertion is M6 Theorem 2(b): an anti-involution $M$ over $\mathbb Z/2^r$ reduces mod $8$ to a matrix $\bar M\in M_2(\mathbb Z/8)$ with $\bar M^2\equiv I$ and $N(\bar Mv)\equiv-N(v)$ for all $v\in(\mathbb Z/8)^2$ (squares mod $16$ depend only on entries mod $8$); exhaustive check over $8^4=4096$ matrices gives $0$ solutions for $F_3$ (`verify/​verify_​sec3.py`). $C_r(a)$: never, because it is not real: an anti-isometry $x\mapsto ux$ ($u$ odd) would need $a u^2\equiv-a\pmod{2^{r+1}}$, i.e. $u^2\equiv-1\pmod{2^{r+1}}$, impossible since $u^2\equiv1\pmod8$ for $r\ge2$ and $u^2\equiv1\pmod4$ for $r=1$ (equivalently, the single run has odd sum $a$).

  2. **$C_r(a)\oplus C_r(b)$.** Anti-involution exists iff $r\le2$ and $a+b\equiv0\ (4)$, or $r\ge3$ and $a+b\equiv0\ (8)$.

     - For $r=1$: the only real pair is $\{1,3\}$ ($a+b\equiv0\bmod4$), with the swap $(x,y)\mapsto(y,x)$.

     - For $r=2$: the real pairs are $\{1,3\},\{1,7\},\{3,5\},\{5,7\}$, falling into two isometry classes $C_2(1)\oplus C_2(3)\cong C_2(5)\oplus C_2(7)$ with anti-involution $\begin{pmatrix}2&1\\1&2\end{pmatrix}\bmod4$, and $C_2(1)\oplus C_2(7)\cong C_2(3)\oplus C_2(5)$ with the swap (all checked over all $16$ elements; `verify/​verify_​certificates_​explicit.py`). For $r\ge3$ this is M6 Theorem 2(c):

     - Sufficiency: if $a+b\equiv0\pmod8$, then $-b/a\equiv1\pmod8$; every unit $\equiv1\pmod8$ is a square in $(\mathbb Z/2^{r+1})^\times$ (Hensel), so choose odd $u$ with $au^2\equiv-b\pmod{2^{r+1}}$. Then $x\mapsto ux$ is an isometry $(C_r(a),q_a)\to(C_r(b),-q_b)$, and the doubling/swap lemma gives the anti-involution $(x,y)\mapsto(u^{-1}y,ux)$ on $C_r(a)\oplus C_r(b)$.

     - Necessity: suppose $a+b\equiv4\pmod8$ (the other reality-compatible case; if $a+b\not\equiv0\bmod4$ the form is not real by (BC)). An anti-involution over $\mathbb Z/2^r$ reduces modulo $8$ to a matrix $M$ with $M^2\equiv I\pmod8$ and $aX^2+bY^2\equiv-(ax^2+by^2)\pmod{16}$ for all $x,y$, where $(X,Y)=M(x,y)\bmod8$; exhaustive search over all $8^4$ matrices gives $0$ solutions for $(a,b)\equiv(1,3)$ and $(5,7)\pmod8$, the two cases up to exchange and scaling by an odd unit (`verify/​verify_​sec3.py`).

  3. **$C_r(a)\oplus C_{r-1}(b)$:** never, for all $r\ge2$ and all odd $a,b$, by Theorem 3.1.

  4. **$C_r(a)\oplus C_s(b)$ with $|r-s|\ge2$:** never. The cyclic support consists of two isolated runs $\{r\}$ and $\{s\}$ with sums $a$ and $b$, both odd; (BC) fails, so the form is not real (elementary direction).

  5. **$C_r(a)\oplus E_s$ and $C_r(a)\oplus F_s$:** never. The cyclic support is the single run $\{r\}$ with sum $a\not\equiv0\bmod4$; (BC) fails, so the form is not real.

  6. **$E_s\oplus E_r$:** always, via $(x,y)\mapsto(x,-y)$ on each $E$-block (direct sum).

  7. **$E_s\oplus F_r$:** iff $r\le2$ or $(s,r)=(1,3)$, by Theorem 3.2(1).

  8. **$F_s\oplus F_r$ ($s\le r$):** iff $r=s$, $r=s+2$, or $(s,r)=(1,2)$, by Theorem 3.2(2).
  This list covers every Wall–Durfee decomposition into at most two blocks (single blocks; cyclic–cyclic equal/consecutive/gapped; cyclic–rank-$2$; rank-$2$–rank-$2$). $\square$

**Remark 3.4 (clamping is invalid; §15 Remark 5).** Clamping exponents to $3$ is invalid for mixed exponents: the order-$4096$ class $C_2(1)\oplus C_2(3)\oplus C_4(1)\oplus C_4(3)$ (index 116) admits an anti-involution while its clamp-to-$3$ form $C_2(1)\oplus C_2(3)\oplus C_3(1)\oplus C_3(3)$ does not; likewise $F_2\oplus F_4$ admits while $F_2\oplus F_3$ does not. Only scaling-matched reductions are valid.

**Proof.** Two counterexamples to clamping exponents to $3$.

  1. **Cyclic-block example.** Let $A=C_2(1)\oplus C_2(3)\oplus C_4(1)\oplus C_4(3)$ (basis orders $(4,4,16,16)$, $|A|=2^{12}=4096$; census index 116 of `.ultramath/​smxskszle/​m3/​census4096_​bitsat.json`, which records `tokens = C 2 1 C 2 3 C 4 1 C 4 3`, `sat = True`). An anti-involution is given by the matrix (columns $=$ images of the basis vectors, rows reduced modulo $2^{r_i}$):
     $$a=\begin{pmatrix}0&3&2&3\\ 3&0&1&2\\ 8&4&0&3\\ 12&8&15&0\end{pmatrix},$$
     i.e. in the notation $a_{ij}=2^{\max(0,r_i-r_j)}b_{ij}$ of `bitsolve.py`, $b=\begin{pmatrix}0&3&2&3\\3&0&1&2\\2&1&0&3\\3&2&15&0\end{pmatrix}$. It satisfies $a^2\equiv I\pmod{\operatorname{diag}(4,4,16,16)}$ and $q(ax)=-q(x)$ for all $4096$ elements of $A$ (exhaustive verification in `verify/​verify_​certificates_​explicit.py` and `verify/verify_sat.py`). Its clamp-to-$3$ form is $A_3=C_2(1)\oplus C_2(3)\oplus C_3(1)\oplus C_3(3)$ (order $2^{10}=1024$); the exact bit-blasted encoding is UNSAT (Glucose4 and Cadical195; `verify/verify_sat.py`), and independently M6's backtracking solver `solve` returns `NOTFOUND` (nodes $=1535$). Hence $A$ admits an anti-involution while $A_3$ does not.

  2. **$F$--$F$ example.** $F_2\oplus F_4$ (basis orders $(4,4,16,16)$, order $4096$) admits the anti-involution
     $$a=\begin{pmatrix}3&2&2&1\\ 2&1&1&1\\ 12&4&13&2\\ 4&8&14&3\end{pmatrix},\qquad b=\begin{pmatrix}3&2&2&1\\2&1&1&1\\3&1&13&2\\1&2&14&3\end{pmatrix},$$
     verified over all $4096$ elements (`verify/​verify_​certificates_​explicit.py`, `verify/verify_sat.py`), while its clamp-to-$3$ form $F_2\oplus F_3$ is UNSAT (Glucose4, Cadical195, and `solve` `NOTFOUND`).
  Thus reducing all exponents to $\min(r,3)$ does not preserve the existence of an anti-involution, and the same holds for the clamp-to-$4$ of $F_2\oplus F_5$ noted in M6 §6 (not in this batch).

### 3.3 Exact censuses

The number of real $2$-primary isometry classes and the anti-involution verdicts are known exactly through order $2^{16}$:

| order | all classes | real classes | admit anti-involution | do not | source |
|---|---:|---:|---:|---:|---|
| $2^{10}=1024$ | 715 | 71 | 53 | 18 | §8.3 |
| $2^{12}=4096$ | 1703 | 137 | 93 | 44 | §28 (corrected) |
| $2^{14}=16384$ | 3847 | 249 | 154 | 95 | §28 (corrected) |
| $2^{16}=65536$ | 8274 | 442 | 253 | 189 | §28 |

*Erratum (source §28).* The earlier bucket counts $159$ ($107$ YES / $52$ NO) at $2^{12}$ and $307$ ($190/117$) at $2^{14}$ listed the group-type moduli in block-generation order, so isometric forms with different block decompositions were separated (e.g. $C_1(3)^8\oplus C_2(1)\oplus C_2(3)\cong C_1(3)^6\oplus E_1\oplus C_2(1)^2$, explicit isometry checked on all $4096$ elements). De-duplicating by (sorted group type, $N_q$), a complete invariant by §10 Theorem A, gives the corrected canonical numbers above; verdicts agree inside every collision group. Order $2^{15}$ is non-square, so no form there admits an anti-involution.

At order $2^{16}$ the $442$ canonical real classes split as $253$ YES ($44$ by the exponent-$\le4$ criterion, $209$ with explicit matrices verified over all $65536$ elements) and $189$ NO ($187$ UNSAT, $2$ by the criterion of Theorem 3.5). At order $1024$: $715$ classes, $71$ real, $53$ admit, $18$ do not (reproduces $64$: $15/17$ and $256$: $30/37$).

**Proof of the census table and the erratum.** The enumerations and solver runs are in `.ultramath/​smxtlhid8/​m7/​`, `.ultramath/​smxshs6e8/​m6/​`, `.ultramath/​smxt17dko/​m2/​` and `.ultramath/​smxtlhid8/​m4/​` (re-run during the audit). Block multisets of total exponent $e\le16$ satisfying the reality criterion (BC) are enumerated (`census4096.cpp`, `census16384.cpp`, `census16.cpp`), bucketed by (sorted modulus multiset, $N_q$) — a complete invariant by Theorem 5.7 — and solved for an anti-involution by backtracking (`solve.cpp`, order $1024$), bit-blasted CNF (`census4096_​bitsat.json`, `census16384_​final.json`) or `solve16.py` (order $65536$). YES witnesses are integer matrices verified over all elements (`certify_all.py`, `verify_yes_numpy.py`, `verify_full.cpp`); NOs are UNSAT certificates unless a criterion applies. The counts reproduce the table: $64$: $17=15+2$; $256$: $37=30+7$; $1024$: $71=53+18$; $4096$: $137=93+44$; $16384$: $249=154+95$; $65536$: $442=253+189$. The erratum is the bucket-key defect: `census4096.cpp` and `census16384.cpp` concatenated the group-type moduli in block-generation order, so isometric forms with different block decompositions fell into different buckets. Example: $C_1(3)^8\oplus C_2(1)\oplus C_2(3)\cong C_1(3)^6\oplus E_1\oplus C_2(1)^2$ (explicit $10\times10$ isometry matrix in `.ultramath/​smxtlhid8/​m7/​REPORT.md`, verified on all $4096$ elements); re-bucketing by (sorted modulus multiset, $N_q$) collapses $159\to137$ classes at $2^{12}$ and $307\to249$ at $2^{14}$, with `correction.py` checking that the verdict is constant on every collision group (`CORRECTION VERIFIED`). At $2^{16}$, $253=44+209$ YES ($44$ by the exponent-$\le4$ criterion, $209$ explicit matrices) and $189=187+2$ NO ($187$ UNSAT; the two classes $E_1^5\oplus C_3(5)\oplus C_3(7)$ and $E_1^4\oplus F_1\oplus C_3(5)\oplus C_3(7)$ by Theorem 3.5). Order $2^{15}$ is not a square: an anti-involution $\sigma$ forces $|A|$ to be a square — for a $p$-primary group $L=\ker(\sigma-1)$ satisfies $L^\perp\subseteq L$ because $b(x,(\sigma+1)y)=b((1-\sigma)x,y)$, so $L=(\operatorname{im}(\sigma+1))^\perp$ and $L^\perp=\operatorname{im}(\sigma+1)\subseteq\ker(\sigma-1)=L$ as $(\sigma-1)(\sigma+1)=0$; and $b|_L$ is alternating for $p=2$ (so $|A_2|=|L/R|\,|R|^2$ with $R=L\cap L^\perp$ and $L/R$ symplectic), while $L=L^\perp$ for odd $p$ — so no form of order $2^{15}$ admits one.

![Real $2$-primary isometry classes and anti-involution verdicts through order $2^{16}$ (canonical counts of §28; table above). Stacked bars on a logarithmic scale: green = admits an anti-involution, red = does not, totals labelled. The upper end ($2^{12},2^{14},2^{16}$) supersedes the earlier bucket counts corrected in the erratum.](figs/p2_fig2_census.pdf){width=84%}

### 3.4 Criteria beyond two blocks

**Theorem 3.5 (arbitrary $E_1/F_1$ sum plus two $C_R$ blocks; §23 Theorem 2).** *If $B$ is an orthogonal sum of $E_1,F_1$ blocks (arbitrary rank), $R\ge3$ and $a,b$ are odd, then $B\oplus C_R(a)\oplus C_R(b)$ admits an anti-involution iff $a+b\equiv0\pmod8$.* For $a+b\equiv4\pmod8$ this gives an infinite family with arbitrarily many blocks. Proof: reduce to congruences $P\in O(Q_B)$, $P^2=I$, $P\widetilde Q=\widetilde Q\bar S$, $S^2+2^{R-1}\widetilde R\widetilde Q=I\bmod 2^R$ and $g_S(v)=q_C(Sv)+q_C(v)=-q_B(Qv)$; a mod-4 check over $M_2(\mathbb F_2)$ forces $\bar S=J=\bigl(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\bigr)$; base check at $R=3$ (all 64 matrices with $g_S\in\{0,\frac12\}$ have $\bar S=J$, none of the 32 isometries satisfies the congruence, the 8 with $g\equiv0$ have $S^2=I+4J$ or $-I$) plus descent $R\to R-1$.

**Proof.** Let $A=B\oplus C$, $C=C_R(a)\oplus C_R(b)$, $R\ge3$, $B$ an orthogonal sum of $E_1,F_1$ blocks.  Then $B$ is an $\mathbb F_2$-space with nondegenerate quadratic form $Q_B=2q_B$ taking values in $\{0,1\}$; write $q_B=\tfrac12Q_B$ and polar $b_B=\tfrac12\beta_B$ with matrix $J_B$.  By (BC), $A$ is real iff $a+b\equiv0\pmod4$; in particular the case to exclude is $a+b\equiv4\pmod8$.

  Suppose $\sigma$ is an anti-involution.  Write
  $$
  \sigma(u,v)=(Pu+Qv,\ Ru+Sv),\qquad P\in\operatorname{End}(B),\quad S\in\operatorname{End}(C).
  $$
  Since $B$ has exponent $2$, $Q$ kills $2C$, so $Q=\widetilde Q\circ\pi$ with $\pi:C\to C/2C=V\cong\mathbb F_2^2$; $R(B)\subset C[2]=2^{R-1}C$, so $R=2^{R-1}\widetilde R$.  For $R\ge3$, $q_C$ vanishes on $C[2]$ and $b_C$ vanishes on $C[2]\times C[2]$ (while $b_C$ pairs $C[2]$ with $C/2C$ unimodularly, with $\operatorname{diag}(a,b)\equiv I\bmod2$).  Evaluating $q(\sigma e)=-q(e)$, $b(\sigma e,\sigma e')=-b(e,e')$ on the block basis, and $\sigma^2=\mathrm{id}$, gives
  $$
  P\in O(Q_B),\qquad P^2=I, \tag{1}
  $$
  $$
  P\widetilde Q=\widetilde Q\,\bar S,\qquad \widetilde R P=\bar S\,\widetilde R,\qquad
  S^2+2^{R-1}\widetilde R\widetilde Q=I\pmod{2^R}, \tag{2}
  $$
  $$
  P^{\mathsf T}J_B\widetilde Q=\widetilde R^{\mathsf T}\bar S, \tag{3}
  $$
  $$
  g_S(v):=q_C(Sv)+q_C(v)=-q_B(Qv)\in\{0,\tfrac12\},\qquad g_S\text{ factors through }V. \tag{4}
  $$
  Here $\bar S$ is the reduction of $S$ modulo $2$ on $V$.  Put $N(v):=2^{R+1}\bigl(q_C(Sv)+q_C(v)\bigr)=2^{R+1}g_S(v)=a((Sv)_1^2+x^2)+b((Sv)_2^2+y^2)$ for $v=(x,y)\in C$.  From $g_S(v)\in\{0,\tfrac12\}$ we get $N(v)\equiv0\pmod{2^R}$; modulo $4$, $N(v)$ depends only on $v\bmod2$ and $\bar S$.  Checking the $16$ matrices over $\mathbb F_2$ (verified in `theorems234_​check.out`) gives: if $a+b\equiv4\pmod8$ then $\bar S=J:=\bigl(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\bigr)$ (and $a+b\equiv0\pmod4$, which is already reality).

  Since $P\in O(J_B)$ and $P^2=I$, $P^{\mathsf T}J_B=J_BP$.  Then $P^{\mathsf T}J_B\widetilde Q=\widetilde R^{\mathsf T}\bar S$ and $P\widetilde Q=\widetilde Q\bar S$ give $\widetilde R^{\mathsf T}=J_B\widetilde Q$, i.e. $\widetilde R=\widetilde Q^{\mathsf T}J_B$.  Consequently
  $$
  \widetilde R\widetilde Q=\widetilde Q^{\mathsf T}J_B\widetilde Q=\gamma J,\qquad
  \gamma=\beta_B(\widetilde Qe_1,\widetilde Qe_2)\in\mathbb F_2,
  $$
  because the diagonal entries of the alternating form $\beta_B$ vanish.  The third congruence becomes
  $$
  S^2+2^{R-1}\gamma J\equiv I\pmod{2^R}. \tag{5}
  $$
  **Base check $R=3$** (`theorems234_check.py`, re-run here): among all $S\in M_2(\mathbb Z/8)$ there are $64$ matrices with $g_S\in\{0,\tfrac12\}$, all with $\bar S=J$; $32$ have $\bar S$ an isometry of $2g_S|_V$, and none satisfies (5); the $8$ matrices with $g_S\equiv0$ have $S^2=I+4J$ or $-I$, never $I\bmod8$.  **Descent $R\ge4$:** from (5), $S^2\equiv I\pmod{2^{R-1}}$.  Put $S'=S\bmod2^{R-1}$, $v'=v\bmod2^{R-1}$.  Squares modulo $2^R$ depend only on the input modulo $2^{R-1}$, so the level-$R$ numerator satisfies $N_R(Sv)+N_R(v)\equiv N_{R-1}(S'v')+N_{R-1}(v')\pmod{2^R}$; on the other hand $g_S\in\{0,\tfrac12\}$ gives $N_R(Sv)+N_R(v)\in\{0,2^R\}\pmod{2^{R+1}}$, so it is $0\pmod{2^R}$.  Hence $g_{S'}\equiv0\pmod1$ at level $R-1$ and $(S')^2\equiv I\pmod{2^{R-1}}$.  Iterating would produce a level-$3$ matrix with $g\equiv0$ and $S^2\equiv I\pmod8$, contradicting the base check.  Therefore no anti-involution exists when $a+b\equiv4\pmod8$.  Conversely, if $a+b\equiv0\pmod8$, then $C_R(a)\oplus C_R(b)$ admits an anti-involution by Corollary 3.3 (the two-block criterion), and $B$ admits the identity anti-involution because $q_B=-q_B$; the direct sum works.

**Theorems 3.6–3.7 and Corollary 3.8 (exponent-$2$ low part; §23).** *Let $B$ be a real finite $2$-group with $2B=0$. For $R\ge3$ and $a+b\equiv4\pmod8$: $B\oplus C_R(a)\oplus C_R(b)$ admits an anti-involution iff $R=3$ and $B$ has a $C_1$ block (Theorem 3.6; sufficiency via the atoms $A_1=C_1(1)\oplus C_1(3)$, $A_2=C_1(1)^4$, $A_3\cong A_2$), while for $R\ge4$ it never does (Theorem 3.7; base check $R=4$: 512 matrices, none with $S^2\equiv I$ or $I-8J\bmod16$).* Combined: *for real $B$ with $2B=0$, $B\oplus C_R(a)\oplus C_R(b)$ admits an anti-involution iff $a+b\equiv0\pmod8$, or $R=3$, $a+b\equiv4\pmod8$ and $B$ has a $C_1$ block.*

**Proof of Theorem 3.6.** The source report states the theorem for *real* $B$ (`.ultramath/​smxt17dko/​m2/​report.md`, lines 37–41, 258–260), and “real” is part of the statement above.  With $B$ real, the claim is: for $2B=0$, $R=3$, $a+b\equiv4\pmod8$, $B\oplus C_3(a)\oplus C_3(b)$ admits an anti-involution iff $B$ contains a $C_1$ block.

  *Necessity.* If $B$ has no $C_1$ block, then $B$ is an orthogonal sum of $E_1,F_1$ blocks (as $2B=0$), so Theorem 3.5 excludes an anti-involution (and $B\oplus C$ is not even real when $B$ is not real).  *Sufficiency.* Reality of $B$ means that the sum of the $t$'s of its $C_1$ blocks is $0\bmod4$; in particular the number of $C_1$ blocks is even, so $|B|$ is a square (the $E_1,F_1$ blocks have order $4$).  Decomposing the multiset of odd residues $t\bmod4\in\{1,3\}$ into minimal zero-sum sequences gives
  $$
  B\cong A_1^{\oplus r}\oplus A_2^{\oplus s}\oplus A_3^{\oplus u}\oplus E_1^{\oplus p}\oplus F_1^{\oplus q},
  $$
  with $A_1=C_1(1)\oplus C_1(3)$, $A_2=C_1(1)^4$, $A_3=C_1(3)^4\cong A_2$.  (The minimal zero-sum sequences in $\mathbb Z/4$ of odd residues are $(1,3)$ of length $2$ and $(1,1,1,1),(3,3,3,3)$ of length $4$.)  If $B$ has a $C_1$ block, at least one of $r,s,u$ is nonzero.  The following explicit anti-involutions (in the $b$-notation of Remark 3.4, $a_{ij}=2^{\max(0,r_i-r_j)}b_{ij}$) are given in `atoms_C3_certs.json` and checked exhaustively in `theorems234_​check.out` (re-run here: all five atoms `sat=True verified=True`):
  $$
  A_1\oplus C_3(5)\oplus C_3(7):\quad
  \begin{pmatrix}0&1&0&1\\1&0&1&0\\0&1&0&7\\1&0&3&0\end{pmatrix},
  \qquad
  A_1\oplus C_3(1)\oplus C_3(3):\quad
  \begin{pmatrix}0&1&0&1\\1&0&1&0\\0&1&4&5\\1&0&1&4\end{pmatrix},
  $$
  with analogous $6\times6$ matrices for $A_2\oplus C_3(5)\oplus C_3(7)$, $A_2\oplus C_3(1)\oplus C_3(3)$ and $A_3\oplus C_3(5)\oplus C_3(7)$ in the JSON.  Since
  $C_3(1)\oplus C_3(3)\cong C_3(5)\oplus C_3(7)$ via $\begin{pmatrix}1&2\\2&5\end{pmatrix}$ (check: $5(x+2y)^2+7(2x+5y)^2=33x^2+160xy+195y^2\equiv x^2+3y^2\pmod{16}$), one pair of atom matrices suffices; moreover $A_3\cong A_2$, so the $A_3$ case reduces to the $A_2$ case.  On the remaining summand $B'$ (a real exponent-$2$ form) use the exponent-$\le4$ criterion of §3.1, and on each $E_1,F_1$ block use the identity anti-involution ($q=-q$).  Orthogonal sums give the required anti-involution.

**Proof of Theorem 3.7.** Let $2B=0$, $R\ge4$, $a+b\equiv4\pmod8$, and suppose $\sigma$ is an anti-involution of $B\oplus C_R(a)\oplus C_R(b)$.  The setup of Theorem 3.5 applies verbatim except that now $q_B$ takes values in $\tfrac14\mathbb Z/\mathbb Z$; the congruences (1)–(3) of the proof of Theorem 3.5 still hold and (4) is replaced by
  $$
  g_S(v):=q_C(Sv)+q_C(v)\in\tfrac14\mathbb Z/\mathbb Z,\qquad g_S\text{ factors through }V.
  $$
  From $N_R(Sv)+N_R(v)=-2^{R+1}q_B(Qv)$ and $2^{R+1}q_B\in2^{R-1}\mathbb Z$ we get $N_R(Sv)+N_R(v)\equiv0\pmod{2^{R-1}}$ (and mod $4$, since $R\ge4$), so the mod-$4$ lemma still forces $\bar S=J$.  Then (5) holds, hence $S^2\equiv I\pmod{2^{R-1}}$.

  **Base $R=4$** (`theorems234_check.py`, re-run here): writing $S=J+2T$ with $T\in M_2(\mathbb Z/8)$ ($4096$ matrices), there are exactly $512$ matrices with $g_S\in\tfrac14\mathbb Z/\mathbb Z$ factoring through $V$, and none satisfies $S^2\equiv I\pmod{16}$ or $S^2\equiv I-8J\pmod{16}$ (the two possibilities in (5)); among them $16$ have $g\equiv0$, none with $S^2=I$.  **Descent $R\ge5$:** put $S'=S\bmod2^{R-2}$.  Since $N_R(Sv)+N_R(v)\equiv0\pmod{2^{R-1}}$ and squares modulo $2^{R-1}$ depend on the input modulo $2^{R-2}$, we get $g_{S'}\equiv0\pmod1$ at level $R-2$ and $(S')^2\equiv I\pmod{2^{R-2}}$.  Iterating lands at level $3$ or $4$ (depending on the parity of $R$), contradicting the $R=3$ base check of Theorem 3.5 ($g\equiv0$ at level $3$ never has $S^2=I\bmod8$) and the $R=4$ base check above.  Hence no anti-involution exists.

**Proof of Corollary 3.8.** Let $B$ be a **real** finite $2$-group with $2B=0$, $R\ge3$ and $a,b$ odd.  If $a+b\equiv0\pmod8$, write $B=B_0\oplus B_1$ with $B_0$ a sum of $E_1,F_1$ blocks and $B_1$ a sum of $C_1$ blocks: $B_0\oplus C_R(a)\oplus C_R(b)$ admits an anti-involution by Theorem 3.5, $B_1$ admits one by the exponent-$\le4$ criterion of §3.1 (Theorem 3.6), and the direct sum of the two is an anti-involution of $B\oplus C_R(a)\oplus C_R(b)$.  If $a+b\equiv2\pmod4$, then $B\oplus C_R(a)\oplus C_R(b)$ is not real by (BC) (the cyclic run at exponent $R$ has label sum $a+b\not\equiv0\pmod4$), so it admits no anti-involution.  If $a+b\equiv0\pmod8$, the form admits an anti-involution by Theorem 3.5.  If $a+b\equiv4\pmod8$ and $R=3$, Theorem 3.6 says the form admits one iff $B$ has a $C_1$ block.  If $a+b\equiv4\pmod8$ and $R\ge4$, Theorem 3.7 says it never does.  These cases exhaust the possibilities.

**Theorem 3.9 (overlap calculus; §23 Theorem 6).** *The $764$ block multisets with at most two blocks and total exponent $\le12$ fall into $647$ isometry classes; all $117$ overlap relations are certified by explicit integer isometry matrices (`overlap_​certs_​cost12.json`).*

**Proof.** Enumerating all block multisets with at most two blocks and total exponent $\le12$ gives $764$ multisets.  Grouping by (sorted group type, $N_q$) (a complete invariant by Theorem 5.7) gives $647$ isometry classes and $117$ relation classes/edges, i.e. every overlap class has exactly two decompositions.  For every edge an explicit integer isometry matrix is stored in `.ultramath/​smxt17dko/​m2/​overlap_​certs_​cost12.json` and checked by exact substitution in `overlap_certs.py` (`max cost 12 multisets 764 classes 647 relation classes 117 edges 117 bad 0`).  I independently re-checked all $117$ matrices over all group elements with exact rational arithmetic (script `.ultramath/​smxttenm9/​m2/​.scratch/​check_​overlap.py`): `multisets 764 classes 647 relation classes 117`, `cert entries 117 all verified flags True`, `cyclic-cyclic 92 other 25 bad 0`.

  Moreover, $92$ of the $117$ edges (the cyclic–cyclic ones) are proved by two parametric families (`.ultramath/​smxtlhid8/​m7/​REPORT.md` §5, lines 218–240; `.ultramath/​smxtlhid8/​m7/​work/​overlap_​families.py`, re-run: `92/92 matched`):

  * **(F0)** For $d=0$ (equal exponents) with $c\equiv-ab^{-1}\pmod{2^r}$ and $M=\bigl(\begin{smallmatrix}1&2\\2&c\end{smallmatrix}\bigr)$,
    $$
    C_r(a)\oplus C_r(b)\cong C_r(a+4b)\oplus C_r(4a+bc^2).
    $$
    Indeed $\det M=c-4$ is odd and
    $a(x+2y)^2+b(2x+cy)^2=(a+4b)x^2+(4a+bc^2)y^2+4(a+bc)xy$, with $2^{r+1}\mid4(a+bc)$.

  * **(Fd)** For $d=s-r\ge1$, $c\equiv-ab^{-1}\pmod{2^r}$ and $M=\bigl(\begin{smallmatrix}1&1\\2^d&c\end{smallmatrix}\bigr)$,
    $$
    C_r(a)\oplus C_s(b)\cong C_r(a+2^db)\oplus C_s(2^da+bc^2).
    $$
    Indeed $\det M=c-2^d$ is odd and
    $2^da(x+y)^2+b(2^dx+cy)^2=2^d(a+2^db)x^2+(2^da+bc^2)y^2+2^{d+1}(a+bc)xy$, with $2^{s+1}=2^{r+d+1}\mid2^{d+1}(a+bc)$.

  The remaining $25$ edges are $22$ adjacent $C$–$E/F$ relations $C_r(a)\oplus E_s\leftrightarrow C_r(a')\oplus F_s$ with $|r-s|=1$ ($(r,s)\in\{(1,2),(2,1),(2,3),(3,2),(3,4),(4,3)\}$ and both directions) and $3$ relations $F_r\oplus F_r\leftrightarrow E_r\oplus E_r$ for $r=1,2,3$; these remain matrix-certified.

**Observation 3.10 (§23 Observation 7, verified not proved).** *In the $523$ canonical real isometry classes of square order $\le2^{14}$ (§3.3), every YES class has an even number of cyclic factors of maximal order, and all $52$ classes with odd top count are NO. At order $2^{16}$: $253$ YES (all even-top) and $189$ NO, of which $66$ are odd-top and $123$ even-top.* No proof is known: the statement is a finite-census observation, verified on the canonical datasets `dataset_canon.json` and `census16_​results.json` (the raw bucket counts $603/82$ quoted in the source are superseded by the §3.3 erratum).

**Complexity.** The decision problem is in NP; Theorems 3.5–3.7 and Corollary 3.8 give polynomial criteria on the families above; no NP-hardness is known.

**Open.** A general criterion for $\ge3$ blocks; the next census ($2^{18}$); complexity (NP-hardness or a polynomial algorithm); a hand proof of the overlap identities.

### 3.5 Four-block forms, overlap identities and parity

**Theorem 3.11 (homogeneous four-block cyclic forms; source §28 Theorem 4.1).** *For $r\ge3$ and odd $t_1,\dots,t_4$, the form $C_r(t_1)\oplus C_r(t_2)\oplus C_r(t_3)\oplus C_r(t_4)$ admits an anti-involution iff $\#\{i:t_i\equiv1\pmod4\}=2$ and $t_1t_2t_3t_4\equiv1\pmod8$; equivalently $\{t_i\bmod8\}\in\{(1,1,3,3),(1,1,7,7),(1,3,5,7),(3,3,5,5),(5,5,7,7)\}$. In particular $C_r(t)^{\oplus4}$ admits none.* Necessity: the reduction mod $8$ of an anti-involution solves $M^2\equiv I$, $M^{\mathsf T}TM\equiv-T\pmod8$, feasible for exactly those five multisets (exact $\mathbb F_2$ Hensel lifting: 20 matrices mod 2, lifted mod 4 and 8). Sufficiency by the doubling/swap lemma: the five patterns are $B\oplus B$ or $B\oplus(-B)$ with $B$ a real two-block cyclic form.

**Proof.** Let $r\ge3$, $t_1,\dots,t_4$ odd, $T=\operatorname{diag}(t_1,\dots,t_4)$, and $A=C_r(t_1)\oplus\cdots\oplus C_r(t_4)$.

  *Necessity.* Suppose $\sigma$ is an anti-involution, represented by $M\in M_4(\mathbb Z/2^r)$ in the standard basis.  Then $\sigma^2=\mathrm{id}$ gives $M^2\equiv I\pmod{2^r}$, hence modulo $8$.  The quadratic identity $q(\sigma x)=-q(x)$ reads
  $$
  \sum_i t_i\Bigl(\sum_j M_{ij}x_j\Bigr)^2\equiv-\sum_i t_ix_i^2\pmod{2^{r+1}}\quad\text{for all }x.
  $$
  Testing $x=e_i$ and $x=e_i+e_j$ shows that $M^{\mathsf T}TM\equiv-T\pmod8$ entrywise: diagonal congruences hold modulo $2^{r+1}$, off-diagonal ones modulo $2^r$, and $r\ge3$ implies both modulo $8$.  Thus $\bar M=M\bmod8$ solves the weak mod-$8$ system
  $$
  M^2\equiv I\pmod8,\qquad M^{\mathsf T}TM\equiv-T\pmod8. \tag{$W_T$}
  $$
  The finite lemma (`weak8_4blocks.py`, re-run here) computes the solution set of $(W_T)$ for all $35$ multisets $1\le t_1\le\cdots\le t_4\le7$ from $\{1,3,5,7\}$ by exact $\mathbb F_2$ Hensel lifting: solutions mod $2$ are the $20$ matrices in $\mathrm{GL}_4(\mathbb F_2)$ with $M_0^2=I$ and $M_0^{\mathsf T}M_0=I$; each is lifted to mod $4$ and mod $8$ by solving affine linear systems over $\mathbb F_2$ (RREF).  Output: $20$ matrices mod $2$, and $(W_T)$ is feasible for exactly the five multisets
  $$
  (1,1,3,3),\quad(1,1,7,7),\quad(1,3,5,7),\quad(3,3,5,5),\quad(5,5,7,7).
  $$

  *Sufficiency.* Each of the five patterns is isometric to a form $B\oplus B$ or $B\oplus(-B)$ with $B$ a real two-block cyclic form, so the doubling/swap lemma applies:

  * $(1,1,3,3)=B\oplus B$ with $B=C_r(1)\oplus C_r(3)$, real since $1+3\equiv0\pmod4$;

  * $(1,1,7,7)$: $B=C_r(1)\oplus C_r(7)$; $(3,3,5,5)$: $B=C_r(3)\oplus C_r(5)$; $(5,5,7,7)$: $B=C_r(5)\oplus C_r(7)$;

  * $(1,3,5,7)=B\oplus(-B)$ with $B=C_r(1)\oplus C_r(3)$, because $-C_r(1)=C_r(7)$ and $-C_r(3)=C_r(5)$ modulo $8$.

  The equivalence of the two printed forms follows by listing the five multisets mod $8$: exactly two entries are $\equiv1\pmod4$ in each and the product is $\equiv1\pmod8$ (check: $1\cdot1\cdot3\cdot3=9\equiv1$, $1\cdot1\cdot7\cdot7=49\equiv1$, $1\cdot3\cdot5\cdot7=105\equiv1$, $3\cdot3\cdot5\cdot5=225\equiv1$, $5\cdot5\cdot7\cdot7=1225\equiv1$).  In particular $C_r(t)^{\oplus4}$ admits none.  Cross-check (`theorem_C4.py`, re-run): the criterion agrees with the certified census verdicts on all $38$ real representatives at $r=3,4$ (`real multisets checked 38 mismatches 0`).

**Overlap identities (source §23 Theorem 6, §28).** The $117$ certified overlap relations among block multisets of exponent sum $\le12$ reduce to two parametric families for the $92$ cyclic--cyclic edges: $C_r(a)\oplus C_r(b)\cong C_r(a+4b)\oplus C_r(4a+bc^2)$ with $c\equiv-ab^{-1}\pmod{2^r}$, and $C_r(a)\oplus C_s(b)\cong C_r(a+2^db)\oplus C_s(2^da+bc^2)$ with $d=s-r\ge1$. The remaining $25$ ($22$ adjacent $C$--$E/F$ relations and $3$ relations $F_r\oplus F_r\leftrightarrow E_r\oplus E_r$) stay matrix-certified.

**Parity (source §23 Observation 7, §28).** Verified through order $2^{16}$: every anti-involution-admitting class has an even number of cyclic factors of maximal order; the $66$ odd-top real classes at $2^{16}$ are all NO.

## 4. Anti-isometry-stable Lagrangians

Conjecture `conj:lstab` of `reality.tex` (item 6): every real finite metric group with a Lagrangian admits an anti-isometry stabilising some Lagrangian.

**Theorem 4.1 (all odd order; source §16 Theorem A).** *Every real finite metric group of odd order with a Lagrangian admits an anti-isometry-stable Lagrangian.* For $p\equiv3\pmod4$ the Wall decomposition into $O(p,k,u)$ blocks (multiplicities $2r_k$) satisfies $[O(p,k,u)]=0$ in $W_p\cong\mathbb Z/4$ for $k$ even and $[O(p,k,u)]=[O(p,1,u)]$ for $k$ odd; pairing blocks into hyperbolic $H_k=O(p,k,1)\oplus O(p,k,-1)$ and non-hyperbolic $N_k=O(p,k,1)^2$ gives $c_p/2\equiv2N\pmod4$, and explicit stable Lagrangians are built from the characteristic $p^{k/2}\mathbb Z/p^k$, diagonals in $H_k$, and a norm-form construction in $\mathbb Q_p(\zeta)$.

**Proof.** **Reduction to $p$-groups.**  Write $(A,q)=\bigoplus_p(A_p,q_p)$ orthogonally.  An anti-isometry preserves every $A_p$ (it preserves $p$-power torsion), and $L\le A$ is Lagrangian iff every $L_p:=L\cap A_p$ is Lagrangian in $A_p$: the $L_p$ are isotropic and $\prod_p|L_p|^2=|A|=\prod_p|A_p|$ forces $|L_p|^2=|A_p|$.  Similarly $\sigma(L)=L$ iff $\sigma_p(L_p)=L_p$ for all $p$, and reality is prime-by-prime.  Thus it suffices to treat $p$-groups.

  **$p\equiv1\pmod4$.**  Choose $r$ with $r^2\equiv-1\pmod{p^e}$, where $p^e$ is the exponent of $A$.  Multiplication by $r$ is an automorphism $\rho$ of $A$; on every cyclic block $O(p,k,u)$, $q(rx)=r^2ux^2/p^k=-q(x)\pmod1$, so $\rho$ is an anti-isometry.  Every subgroup is closed under integer scalars, so $\rho(L)=L$ for every Lagrangian $L$.

  **$p\equiv3\pmod4$.**  Use the Wall decomposition
  $$
  (A,q)\cong\perp_{k\ge1}\ \perp_{i=1}^{m_k} O(p,k,u_{k,i}),\qquad O(p,k,u)=(\mathbb Z/p^k,\ ux^2/p^k),
  $$
  with $u\in(\mathbb Z/p^k)^\times$ modulo squares; the isometry class is determined by $(m_k,\delta_k)$ with $\delta_k=\prod_i u_{k,i}\in\mathbb F_p^\times/(\mathbb F_p^\times)^2$, and $(A,q)$ is real iff every $m_k$ is even (`thm:odd`(2)).  Write $m_k=2r_k$.  Let $W_p\cong\mathbb Z/4$ be the pointed Witt group, generated by $[O(p,1,1)]$; the Gauss-sum phase $c_p\in\mathbb Z/8$ defines an isomorphism $c_p/2:W_p\to\mathbb Z/4$ sending $[O(p,1,1)]\mapsto1$ (since the Gauss sum of $O(p,1,1)$ is $i\sqrt p$ for $p\equiv3\pmod4$).  By the accepted metabolic criterion, $(A,q)$ is metabolic iff $c_p=0$ (all $|A_p|$ are squares here because all $m_k$ are even).

  *Lemma 1.* For $k\ge1$, $[O(p,k,u)]=0$ in $W_p$ if $k$ is even, and $[O(p,k,u)]=[O(p,1,u)]$ if $k$ is odd.
  *Proof.*  If $k=2m$, $L=p^m\mathbb Z/p^k$ has order $p^m=\sqrt{p^k}$ and $q(p^mx)=u p^{2m}x^2/p^{2m}=ux^2\equiv0\pmod1$; so $O(p,2m,u)$ is metabolic and its class is $0$.  If $k$ is odd, on $O(p,k,u)\perp O(p,1,-u)$ the cyclic subgroup generated by $g=(p^{(k-1)/2},1)$ has order $p^{(k+1)/2}=\sqrt{p^{k+1}}$ and $q(g)=u p^{k-1}/p^k-u/p=0$, so $\langle g\rangle$ is Lagrangian; hence $[O(p,k,u)]+[O(p,1,-u)]=0$, i.e. $[O(p,k,u)]=[O(p,1,u)]$. $\square$

  For each odd $k$, pair the $2r_k$ blocks $O(p,k,u_1),\dots,O(p,k,u_{2r_k})$ arbitrarily.  A pair $(u,u')$ is *hyperbolic* if $uu'$ is a non-square in $\mathbb F_p^\times$, and *non-hyperbolic* if $uu'$ is a square.  A hyperbolic pair is isometric to $H_k:=O(p,k,1)\perp O(p,k,-1)$; a non-hyperbolic pair is isometric to $N_k:=O(p,k,1)\perp O(p,k,1)$.  By Lemma 1 the class of the $k$-th layer is $\sum_i\langle u_i\rangle$ in $\mathbb Z/4$, where $\langle u\rangle=\pm1$ is the square class; a hyperbolic pair contributes $0$ and a non-hyperbolic pair contributes $2$.  Hence, with $N$ the number of non-hyperbolic pairs over all odd $k$,
  $$
  c_p(A,q)/2\equiv2N\pmod4,\qquad c_p(A,q)\equiv4N\pmod8.
  $$
  Since $|A|$ is a square, metabolicity is equivalent to $N$ even.

  It remains to construct stable Lagrangians on each piece.

  * **Even $k$.**  For $k=2m$, $L_k=p^m\mathbb Z/p^k$ is isotropic of order $p^m$ in each block; in the direct sum over all even $k$, $L_{\rm even}=\bigoplus_{k\ {\rm even},i}p^{k/2}\mathbb Z/p^k$ is a Lagrangian.  It is characteristic in $A_{\rm even}$: any homomorphism $\varphi:\mathbb Z/p^{k'}\to\mathbb Z/p^k$ maps $p^{k'/2}\mathbb Z/p^{k'}$ into $p^{k/2}\mathbb Z/p^k$ (if $k'\le k$ then $\operatorname{im}\varphi\subset p^{k-k'}\mathbb Z/p^k$ and $k-k'/2\ge k/2$; if $k'>k$ then $p^{k'/2}\in p^{k/2}\mathbb Z/p^k$).  Hence every automorphism preserves $L_{\rm even}$.  The even-$k$ subform is real because all $m_k$ are even; choose any anti-isometry $\sigma_{\rm even}$.

  * **Hyperbolic pairs.**  On $H_k$, $q(x,y)=(x^2-y^2)/p^k$; the diagonal $L=\{(x,x)\}$ is isotropic of order $p^k=\sqrt{p^{2k}}$, and the swap $\tau(x,y)=(y,x)$ satisfies $q\circ\tau=-q$ and $\tau(L)=L$ pointwise.

  * **Non-hyperbolic pairs.**  Group the $N$ (even) non-hyperbolic pairs into pairs at odd levels $k\le k'$, and put $m=(k'-k)/2\ge0$.  On $N_k\perp N_{k'}\cong\mathcal O_K/p^k\times\mathcal O_K/p^{k'}$ with $K=\mathbb Q_p(\zeta)$, $\zeta^2=-1$, $\mathcal O_K=\mathbb Z_p[\zeta]$, the norm is $N(x+y\zeta)=x^2+y^2$, the extension is unramified and the norm map $\mathcal O_K^\times\to\mathbb Z_p^\times$ is surjective; choose $\alpha,\beta\in\mathcal O_K^\times$ with $N(\alpha)\equiv-1\pmod{p^k}$ and $N(\beta)=-1$.  Define
    $$
    L=\{(z,\ p^m\alpha z+p^{k+m}v): z\in\mathcal O_K/p^k,\ v\in\mathcal O_K/p^m\},\qquad
    \sigma(z,w)=(\beta z,\beta w),
    $$
    with the second coordinate modulo $p^{k'}=p^{k+2m}$ and the $v$-term omitted when $m=0$.  Then $|L|=p^{2k}p^{2m}=p^{k+k'}=\sqrt{|N_k\perp N_{k'}|}$.  For isotropy write $w=p^m\alpha z+p^{k+m}v$; the unramified expansion $N(\alpha z+p^kv)=N(\alpha z)+p^k\operatorname{Tr}(\alpha z\bar v)+p^{2k}N(v)$ (with $\operatorname{Tr}=\mathrm{id}+\bar{\ }$ integral) gives
    $$
    q(z,w)\equiv\frac{N(z)(1+N(\alpha))}{p^k}+\operatorname{Tr}(\alpha z\bar v)+p^kN(v)\equiv0\pmod1
    $$
    because $1+N(\alpha)\equiv0\pmod{p^k}$.  Anti-isometry: $q(\sigma(z,w))=N(\beta)q(z,w)=-q(z,w)$.  Stability: $\sigma(z,p^m\alpha z+p^{k+m}v)=(\beta z,p^m\alpha(\beta z)+p^{k+m}\beta v)\in L$.  Taking orthogonal sums over the even layers, hyperbolic pairs and paired non-hyperbolic pairs gives a Lagrangian $L$ and an anti-isometry $\sigma$ with $\sigma(L)=L$.  $\square$

  `normcheck.py` checks the norm-form construction in exact integer arithmetic for $p\in\{3,7,11\}$ and $(k,k')\in\{(1,1),(1,3),(3,3),(1,5),(3,5)\}$ (re-run: all True).

**Theorem 4.2 ($2$-primary, through order $2^{16}$; source §16 Theorem B, §31 Theorem 1).** *Every real finite $2$-primary metric group of order $\le2^{16}=65536$ with a Lagrangian admits an anti-isometry-stable Lagrangian; the same holds for every finite metric group whose $2$-primary part has order $\le2^{16}$ (odd part arbitrary).* Certified atom decomposition: at order $2^{16}$ there are $188\,340$ block multisets, $22\,856$ real, $11\,458$ passing, $54$ reduced-empty and, in total through order $2^{16}$, $2421$ atoms ($1340$ of them at order $2^{16}$; incremental counts by order $4,16,64,256,1024,4096,16384,65536$: $1,3,14,41,116,260,646,1340$); all $2421$ atoms carry an explicit Lagrangian and anti-isometry verified over all elements (`verify_​all_​atom_​certs.py`: `2421 bad: 0`). (The earlier range was $\le2^{12}=4096$: $18\,258$ multisets, $2462$ real, $1240$ passing, $435$ atoms.)

**Proof.** **Primary reduction.**  Anti-isometries and Lagrangians split over Sylow components; hence a finite metric group whose $2$-primary part has order $\le2^{16}$ has a stable Lagrangian as soon as its $2$-primary part does (the odd part is handled by Theorem 4.1).  **Split-off blocks.**  $E_s$: the Lagrangian $L=\{y=0\}$ is preserved pointwise by the anti-involution $\sigma(x,y)=(x,-y)$.  $F_u$ with $u$ even: the characteristic subgroup $L=2^{u/2}(\mathbb Z/2^u)^2$ is isotropic of order $2^u=\sqrt{|F_u|}$ and is preserved by every automorphism; $F_u$ is real by (BC) (no cyclic blocks), so it admits an anti-isometry fixing $L$.  Thus, deleting all $E_s$ blocks and all even-$F_u$ blocks from a block multiset $M$ gives a reduced multiset $M'$ such that stability of $M'$ implies stability of $M$.

  **Atom decomposition.**  Call $M$ *passing* if it is real, of square order and $c_2=0$ (equivalently admits a Lagrangian by the accepted metabolic criterion).  Every nonempty passing multiset either is irreducible (an *atom*) or splits as a disjoint union $M'=M_1\sqcup M_2$ of two nonempty passing multisets.  Iterating gives a decomposition into atoms; a stable Lagrangian on each atom yields one on the sum (orthogonal sum of the pairs $(L_i,\sigma_i)$).  The enumeration (`verify_census16.py`, re-run here) gives:
  $$
  \begin{array}{c|rrrrrrrr}
  |A|&4&16&64&256&1024&4096&16384&65536\\ \hline
  \text{block multisets}&9&58&298&1309&5117&18258&60482&188340\\
  \text{real}&3&14&52&207&741&2462&7732&22856\\
  \text{passing}&2&8&29&108&379&1240&3887&11458\\
  \text{reduced empty}&1&3&4&9&12&23&31&54\\
  \text{cumulative atoms}&1&4&18&59&175&435&1081&2421 .
  \end{array}
  $$
  The $2421$ distinct atoms through order $2^{16}$ have incremental order distribution
  $$
  4:1,\quad 16:3,\quad 64:14,\quad 256:41,\quad 1024:116,\quad 4096:260,\quad
  16384:646,\quad 65536:1340 .
  $$
  Every passing multiset of order $2^e$, $e\le16$, decomposes into these atoms (checked in `verify_census16.py`, which reports `missing_certs=0` and `total atoms through 2^16: 2421 cert set: 2421 equal? True`).

  **Certificates.**  For each of the $2421$ atoms, `allatoms16_​certs.jsonl` stores the block string, generators of a Lagrangian $L$ and the matrix of an anti-isometry $\sigma$ in the block basis.  The independent verifier `verify_​all_​atom_​certs.py allatoms16_​certs.jsonl` checks, by exact integer enumeration of all $|A|$ elements, $|L|=\sqrt{|A|}$ and $q|_L=0$; that $\sigma$ is a homomorphism and $q(\sigma x)=-q(x)$ for all $x$; and $\sigma(L)=L$.  (Any anti-isometry is injective because $b$ is non-degenerate: $\sigma x=0$ implies $b(x,y)=-b(\sigma x,\sigma y)=0$ for all $y$; hence on a finite group it is bijective, and $\sigma(L)\subseteq L$ implies $\sigma(L)=L$.)  I re-ran it: `verified atom certificates: 2421 bad: 0`.  (The earlier range $\le2^{12}$ is the sub-table with $18258$ multisets, $2462$ real, $1240$ passing, $23$ reduced-empty and $435$ atoms; all $435$ are among the $2421$ verified certificates.)

**Theorem 4.3 (anti-involution-stable and pointwise-fixed; source §31 Theorem 2).** *Pointwise-fixed $\Rightarrow$ anti-involution-stable $\Rightarrow$ anti-isometry-stable.* Atom level through $2^{14}$: $234$ of $1081$ atoms admit an anti-involution, and all $234$ admit anti-involution-stable and pointwise-fixed Lagrangians ($847$ UNSAT for anti-involution). Block-multiset level: orders $16$–$1024$: $524$ passing, $365$ anti-involution YES, all $365$ pointwise-fixed (including order $4$: $526$ passing, $367$ YES); order $4096$: $1240$ passing, $691$ YES, all $691$ pointwise-fixed.

**Proof.** **Implication chain.**  A pointwise-fixed Lagrangian is a Lagrangian $L$ with $\sigma|_L=\mathrm{id}$ for some anti-isometry $\sigma$.  Then for $x\in L$, $y\in A$,
  $$
  b(x,\sigma y+y)=b(x,\sigma y)+b(x,y)=b(\sigma x,\sigma y)+b(x,y)=-b(x,y)+b(x,y)=0,
  $$
  using $b\circ(\sigma,\sigma)=-b$ and $\sigma x=x$.  Hence $\sigma y+y\in L^\perp=L$, so $\sigma y=-y+\ell$ with $\ell\in L$; then $\sigma^2y=\sigma(-y+\ell)=-(-y+\ell)+\ell=y$ (as $\sigma\ell=\ell$).  Thus $\sigma$ is an anti-involution, and
  $$
  \text{pointwise-fixed}\Longrightarrow\text{anti-involution-stable}\Longrightarrow\text{anti-isometry-stable}.
  $$

  **Atom level through $2^{14}$.**  Of the $1081$ reduced atoms (orders $4,\dots,16384$: $1,3,14,41,116,260,646$), $234$ admit an anti-involution and $847$ are UNSAT for anti-involution (CaDiCaL).  All $234$ admit an anti-involution-stable Lagrangian and a pointwise-fixed Lagrangian (certificates in `antiinv_scan.jsonl`, `pt_found.jsonl`, `nf_found.jsonl`; counts by order: $1,3,12,21,32,53,112$, summing to $234$; `antiinv_scan.jsonl` has $234$ `has_antiinv=True` and $847$ false, and `firstL_ai_stable` true for all $234$).  All SAT models were verified by `verify_cert.py`.

  **Block-multiset level.**  `verify_​group_​census.py` (re-run here) gives: orders $16,\dots,1024$: $524$ passing multisets, $365$ anti-involution YES, all $365$ pointwise-fixed ($323$ on the first Lagrangian and $42$ on a later one, `pt_le10_found.jsonl`); order $4096$: $1240$ passing, $691$ YES, all $691$ pointwise-fixed ($566$ on the first and $125$ later, `pt12_found.jsonl`).  Together with the $2$ passing forms of order $4$ (both YES and pointwise-fixed) there are $1766$ passing block multisets through order $4096$, $1058$ anti-involution-admitting ones, and all $1058$ have pointwise-fixed Lagrangians.

**Theorem 4.4 (transitivity fails at order $4096$; source §31 Theorem 3).** For $A=C_1(3)\oplus C_1(3)\oplus C_1(1)\oplus C_1(1)\oplus E_4$ ($|A|=4096$), the Lagrangians
$$L_+=\langle(1,1,1,1,0,0),(0,1,1,0,4,0),(1,0,1,0,0,2)\rangle,$$
$$L_-=\langle(0,1,0,1,0,0),(1,0,1,0,4,0),(1,0,0,0,2,2)\rangle$$
are both isomorphic to $\mathbb Z/2\times\mathbb Z/4\times\mathbb Z/8$ (element orders $1^1 2^7 4^{24} 8^{32}$), but the coset distribution of $32q\bmod8$ differs: $L_+$ gives $\{0\}{:}24,\{0,4\}{:}16,\{2,6\}{:}16,\{4\}{:}8$ and $L_-$ gives $\{0\}{:}16,\{0,4\}{:}32,\{2\}{:}8,\{6\}{:}8$ ($0$ versus $8$ cosets with $32q\equiv2$ identically). The $8$ Lagrangians of this element-order type form two orbits of size $4$. Transitivity holds at orders $4,16,64,256$.

**Proof.** Let
  $$
  A=C_1(3)\oplus C_1(3)\oplus C_1(1)\oplus C_1(1)\oplus E_4
  $$
  with basis $e_0,\dots,e_5$ of orders $(2,2,2,2,16,16)$ and
  $$
  q(x)=\frac{3x_0^2+3x_1^2+x_2^2+x_3^2}{4}+\frac{x_4x_5}{16}\pmod1 .
  $$
  The group has order $2^{12}=4096$.  Consider
  $$
  L_+=\langle(1,1,1,1,0,0),(0,1,1,0,4,0),(1,0,1,0,0,2)\rangle,
  $$
  $$
  L_-=\langle(0,1,0,1,0,0),(1,0,1,0,4,0),(1,0,0,0,2,2)\rangle .
  $$
  Both are Lagrangians of order $64=\sqrt{4096}$, and both have the same element-order multiset $\{1^1,2^7,4^{24},8^{32}\}$, i.e. both are isomorphic to $\mathbb Z/2\times\mathbb Z/4\times\mathbb Z/8$ (exact check in `transitivity_​counterexample.py`, re-run here).

  For a Lagrangian $L$ and a coset $C=x+L$, put
  $$
  R_L(C)=\{\,32q(y)\bmod8:y\in C\,\}\subseteq\mathbb Z/8 .
  $$
  If $g\in\operatorname{Aut}(A,q)$ satisfies $g(L)=L'$, then $g$ maps the $L$-cosets bijectively onto the $L'$-cosets and preserves $q$, so it preserves the multiset $\{R_L(C):C\in A/L\}$.  Direct exact evaluation (re-run here) gives
  $$
  \begin{array}{c|cccc}
   &\{0\}&\{0,4\}&\{2,6\}&\{4\}\\ \hline
  L_+&24&16&16&8
  \end{array}
  \qquad
  \begin{array}{c|cccc}
   &\{0\}&\{0,4\}&\{2\}&\{6\}\\ \hline
  L_-&16&32&8&8 .
  \end{array}
  $$
  In particular, the number of cosets on which $32q(y)\equiv2\pmod8$ for all $y$ is $0$ for $L_+$ and $8$ for $L_-$; hence no isometry maps $L_+$ to $L_-$.  Full enumeration shows the $8$ Lagrangians of this element-order type split into two $\operatorname{Aut}(A,q)$-orbits of size $4$ ($16$ of the $28$ pairs fail, all cross-pairs).

**Theorem 4.5 (infinite separation and odd test cases; source §31 Theorem 4).** (a) For every odd $r\ge3$, $C_r(1)\oplus C_r(3)$ has an anti-isometry-stable Lagrangian $L=\langle(2^{h+1},0),(2^h,2^h)\rangle$ ($r=2h+1$), preserved by $M=\begin{pmatrix}2&-3c\\c&2\end{pmatrix}$ with $c^2=-5/3$ in $\mathbb Z_2$, $\det M=-1$, but admits no anti-involution (since $1+3=4\not\equiv0\bmod8$); these are irreducible atoms. (b) For $p\equiv1\pmod4$ and $m\ge1$, $(\mathbb Z/p^{2m},x^2/p^{2m})$ has the unique Lagrangian $p^m\mathbb Z/p^{2m}$ and exactly two anti-isometries $\pm u_0$ with $u_0^2\equiv-1$, both of order $4$: no anti-involution and no pointwise-fixed Lagrangian. For $(\mathbb Z/9)^2$, $q=(x^2+y^2)/9$: $24$ anti-isometries of orders $4,8,24$, one Lagrangian, no anti-involution.

**Proof of (a).** Let $r=2h+1\ge3$ and
  $$
  A_r=C_r(1)\oplus C_r(3),\qquad q(x,y)=\frac{x^2+3y^2}{2^{r+1}}\pmod1,
  $$
  and put
  $$
  L=\langle(2^{h+1},0),(2^h,2^h)\rangle=\{(x,y):2^h\mid y,\ 2^{h+1}\mid x-y\}.
  $$
  One checks $|L|=2^{2h+1}=2^r=\sqrt{|A_r|}$,
  $$
  q(2^{h+1},0)=\frac{2^{2h+2}}{2^{2h+2}}=1\equiv0,\qquad
  q(2^h,2^h)=\frac{2^{2h}+3\cdot2^{2h}}{2^{2h+2}}=1\equiv0,
  $$
  and the cross polar $b((2^{h+1},0),(2^h,2^h))=2^{2h+1}/2^{2h+1}=0$; so $L$ is Lagrangian.  Choose $c\in\mathbb Z_2$ with $c^2=-5/3$ (exists because $-5/3\equiv1\pmod8$ and every $2$-adic unit $\equiv1\pmod8$ is a square) and put
  $$
  M=\begin{pmatrix}2&-3c\\ c&2\end{pmatrix}\pmod{2^r}.
  $$
  Then in $\mathbb Z_2$,
  $$
  2^2+3c^2=4-5=-1,\qquad 2(-3c)+3c\cdot2=0,\qquad (-3c)^2+3\cdot2^2=9(-5/3)+12=-3,
  $$
  so
  $$
  (2x-3cy)^2+3(cx+2y)^2=(-1)x^2+0xy+(-3)y^2=-(x^2+3y^2),
  $$
  i.e. $q(M(x,y))=-q(x,y)$ for all $(x,y)$.  Also $\det M=4+3c^2=-1$ is a unit, so $M$ is an anti-isometry.  It preserves $L$: $M(2^{h+1},0)=(2^{h+2},c2^{h+1})\in L$ (both $y$ and $x-y$ visibly divisible by $2^h$ and $2^{h+1}$), and $M(2^h,2^h)=2^h(2-3c,c+2)\in L$ since $(2-3c)-(c+2)=-4c$ is even.  By the two-block criterion (Corollary 3.3), $C_r(1)\oplus C_r(3)$ admits no anti-involution for $r\ge3$ because $1+3=4\not\equiv0\pmod8$.  Thus $A_r$ is an anti-isometry-stable but not anti-involution-stable real metabolic form; it is an irreducible atom because neither single cyclic block is real (a single cyclic run has label sum $1$ or $3\not\equiv0\pmod4$).  `family_Cr1_Cr3.py` (re-run here) verifies the congruences and Lagrangian preservation exactly for $r=3,5,7,9,11,13$.

**Proof of (b), cyclic case.** Let $p\equiv1\pmod4$ be prime, $m\ge1$, $A=\mathbb Z/p^{2m}$ and $q(x)=x^2/p^{2m}\pmod1$.  Since $q(x)\in\mathbb Z\iff p^{2m}\mid x^2\iff p^m\mid x$, the unique Lagrangian is $L=p^m\mathbb Z/p^{2m}$, of order $p^m$.  Automorphisms of a cyclic group are scalars $u\in(\mathbb Z/p^{2m})^\times$; $q(ux)=u^2q(x)$, so an anti-isometry is a solution of $u^2\equiv-1\pmod{p^{2m}}$.  Modulo $p$ there are exactly two solutions (since $p\equiv1\pmod4$), and Hensel lifting gives exactly two solutions $\pm u_0$ modulo $p^{2m}$, with $u_0^2\equiv-1$; since $u_0^2\not\equiv1$, each has order $4$ in $(\mathbb Z/p^{2m})^\times$.  Every scalar preserves $L=p^mA$, and on $L\cong\mathbb Z/p^m$, $u_0$ acts as multiplication by $u_0\bmod p^m$, which is not the identity (its square is $-1\not\equiv1\pmod p$).  Hence there is no anti-involution and no pointwise-fixed Lagrangian.

**Proof of (b), the $(\mathbb Z/9)^2$ case.** Exact rational enumeration of $A=(\mathbb Z/9)^2$ with $q(x,y)=(x^2+y^2)/9$ (`odd_cases.py`, re-run here) gives: $24$ anti-isometries, of orders $4,8,24$; $1$ Lagrangian (of order $9$); every anti-isometry fixes it setwise; $0$ anti-involutions; no pointwise-fixed Lagrangian.  (The script prints `anti-isometries: 24`, `orders of anti-isos: [4, 8, 24]`, `anti-involutions: 0`, `Lagrangians: 1`.)

**Open.** A structural proof for all $2$-groups; order $2^{18}$ ($2586$ further atoms, uncertified); equivalence of pointwise-fixed and anti-involution-stable for $2$-groups; orbit classification of Lagrangians.

## 5. Graded Gauss-sum invariants and the value distribution $N_q$

**Notation of this section.** For a finite metric group $(A,q)$ and $n\ge1$ put
$$\tau_n(q)=\sum_{a\in A}e^{2\pi i n q(a)},\qquad G(t)=\sum_{a\in A}e^{2\pi i t q(a)}$$
(so $\tau_n(q)=G(n)$, and $\tau(q)=|A|^{-1/2}G(1)$ is the normalised Gauss sum of §2). Define $\theta_n(A,q)\in\mathbb Z/8\cup\{\infty\}$ by $\tau_n(q)=|\tau_n(q)|e^{2\pi i\theta_n(A,q)/8}$ when $\tau_n(q)\ne0$ and $\theta_n(A,q)=\infty$ otherwise; thus $\theta_1=c$ and $\sigma_k:=\theta_{2^k}$ (with $\sigma_0=c$). We write $\varepsilon(t)=(t^2-1)/8\bmod 2\in\{0,1\}$ for odd $t$ (so $(-1)^{\varepsilon(t)}=(2/t)$). For the Wall–Durfee blocks $C_r(t),E_r,F_r$ and the odd blocks $O(p,k,u)=(\mathbb Z/p^k,ux^2/p^k)$ the block values used below are
$$c(C_r(t))\equiv t+4r\varepsilon(t),\quad c(E_r)=0,\quad c(F_r)\equiv4r\pmod8,$$
$$\sigma_k(C_r(t))=\begin{cases}t+4(r-k)\varepsilon(t),&k<r,\\ \infty,&k=r,\\ 0,&k>r,\end{cases}\qquad \sigma_k(E_r)=0,\qquad \sigma_k(F_r)=\begin{cases}4,&k<r,\ r-k\text{ odd},\\ 0,&\text{otherwise},\end{cases}$$
and $c(O(p,k,u))=0$ for $k$ even, $c(O(p,k,u))=2(u/p)$ for $p\equiv3\pmod4$, $k$ odd, and $c(O(p,k,u))\in\{0,4\}$ (equal to $4$ iff $(u/p)=-1$) for $p\equiv1\pmod4$, $k$ odd.

### 5.1 The form-theoretic background in brief

The following are settled (recorded in §6, with `results/​tex/​signature-mod8.tex` Theorem C1 and context).

* **Theorem C1 (Milgram–Nikulin–Wall–Zhu).** Every finite metric group $(A,q)$ is $\operatorname{disc}(L)=(A_L,q_L)$ of an even lattice $L$, positive definite if desired, and $\sigma(L)\equiv c(A,q)\pmod8$.

* **Theorem C2 (stable functor).** Localising at $E_8,E_8(-1),U$ gives a monoidal functor $F\colon\mathbf{Met}\to\mathbf{Herm}_{\mathbb C}[E_8^{-1}]$ with $\operatorname{sig}F=c\in\mathbb Z/8$, $F(A,-q)=\overline{F(A,q)}$, compatible with condensation.

* **Theorem C3 (condensation = even overlattice).** For isotropic $K\le A=\operatorname{disc}(L)$, $M=\pi^{-1}(K)\subset L^\vee$ is even, $[M:L]=|K|$, $M\otimes\mathbb R=L\otimes\mathbb R$, $\sigma(M)=\sigma(L)$ exactly, $\operatorname{disc}(M)\cong K^\perp/K$, and $G(q_L)=[M:L]\,G(q_M)$.

* **Obstructions.** O1: no additive integer lift $s\equiv c\pmod8$; O2: no strict anti-isometry functor; parity law $c(A,q)\equiv\operatorname{rank}_2(A)\pmod2$.

* **Proposition N.** The order-12 form $(\mathbb Z_2^2\times\mathbb Z_3,(1/4,1/4,2/3))$ has $\tau(q)=1$, $c=0$, Witt class of order $4$, positive definite realisation $A_1^2\oplus E_6$ (rank 8).

We also use, for $A\ne0$, the **carry defect** $\tau(A)=(s_{\min}(A)-\hat c(c(A)))/8$ (with $\tau(0)=0$) where $\hat c(0)=8$, $\hat c(j)=j$ ($1\le j\le7$), and the **minimal positive definite rank** $s_{\min}(A)$.

### 5.2 Higher Gauss sums and the all-prime quotient forms

For $n\ge1$ put $A[n]=\{x\in A:nx=0\}$ and $M_n=\{(A,q):\theta_n(A,q)\ne\infty\}$.

**Theorem 5.1 (all-prime quotient forms; §11 Theorem 1.1).** *$\theta_n(A,q)\ne\infty$ iff $nq$ vanishes on $A[n]$. In that case $\widetilde q_n(\bar x)=nq(x)$ is a well-defined non-degenerate form on $A/A[n]$, $\tau_n(q)=|A[n]|\,G(\widetilde q_n)$, and $\theta_n(A,q)=c(Q_n(A,q))$ with $Q_n(A,q)=(A/A[n],\widetilde q_n)$. $Q_n$ is functorial for isometries and anti-isometries, $Q_n(A,-q)=-Q_n(A,q)$, monoidal on $M_n$, periodic in $n$ modulo $2\exp(A)$; for $n\mid m$ and $(A,q)\in M_n\cap M_m$ the projections $Q_n\to Q_m$ are similarities of factor $m/n$. Hence $F_n=F_0\circ Q_n$ is a monoidal functor to Wall's stable category with $\operatorname{sig}\circ F_n=\theta_n$, and every finite $\theta_n$ is realised by a positive-definite even lattice (Theorem C1).*

**Proof.** Let $(A,q)$ be a finite metric group and $n\ge1$. Put
  $A[n]=\{x\in A:nx=0\}$ and, when $nq|_{A[n]}=0$, let
  $\widetilde A_n=A/A[n]$ and $\widetilde q_n(\bar x)=nq(x)$.

  1. *Vanishing criterion.* For $x\in A[n]$ and $a\in A$,
     $q(a+x)=q(a)+q(x)+b(a,x)$ and $nb(a,x)=b(a,nx)=0$, hence
     $$nq(a+x)=nq(a)+nq(x). \tag{5.1.1}$$
     Moreover $nq|_{A[n]}$ is a homomorphism $A[n]\to\mathbb Q/\mathbb Z$: for
     $x,y\in A[n]$, $nq(x+y)=nq(x)+nq(y)+nb(x,y)$ and $nb(x,y)=b(x,ny)=0$.
     If $nq|_{A[n]}\neq0$, choose $x_0\in A[n]$ with $nq(x_0)\neq0$. Translation
     $a\mapsto a+x_0$ is a bijection of $A$ and by (5.1.1) multiplies each summand of
     $\tau_n(q)$ by $e^{2\pi i nq(x_0)}\neq1$; hence $\tau_n(q)=0$, i.e. $\theta_n=\infty$.
     Conversely, if $nq|_{A[n]}=0$, then by (5.1.1) $nq(a+x_0)=nq(a)$ for every
     $x_0\in A[n]$, so $\widetilde q_n(\bar a):=nq(a)$ is well defined on $A/A[n]$, and
     summing over the cosets of $A[n]$ gives
     $$\tau_n(q)=|A[n]|\,G(\widetilde q_n),\qquad G(\widetilde q_n)=\sum_{\bar a\in A/A[n]}e^{2\pi i\,\widetilde q_n(\bar a)}. \tag{5.1.2}$$
     The polar form of $\widetilde q_n$ is
     $\widetilde b_n(\bar x,\bar y)=nb(x,y)$, well defined because
     $nb(x+x_0,y)=nb(x,y)+b(x_0,ny)=nb(x,y)$ for $x_0\in A[n]$; its radical is
     $$\{\bar y:nb(x,y)=0\ \forall x\}=\{\bar y:b(x,ny)=0\ \forall x\}=A[n]/A[n]=0,$$
     since $b$ is non-degenerate. Thus $\widetilde q_n$ is non-degenerate. By Milgram's
     formula (Theorem C1; normalised Gauss sum $|B|^{-1/2}G(r)$ has modulus $1$ and phase
     $c(B,r)/8$),
     $$G(\widetilde q_n)=|A/A[n]|^{1/2}e^{2\pi i\,c(Q_n(A,q))/8}\neq0.$$
     Hence $\tau_n(q)\neq0$ and, by (5.1.2) and positivity of $|A[n]|$,
     $\theta_n(A,q)=c(Q_n(A,q))$ with $Q_n(A,q)=(A/A[n],\widetilde q_n)$. This proves
     the criterion, well-definedness, non-degeneracy and (1.2) of the report.

  2. *Naturality.* If $\varphi:(A,q)\to(B,r)$ is an isometry ($r\circ\varphi=q$), then
     $\varphi(A[n])=B[n]$ (because $n\varphi(x)=\varphi(nx)$) and
     $\widetilde r_n(\bar\varphi(\bar x))=nr(\varphi x)=nq(x)=\widetilde q_n(\bar x)$;
     hence $\bar\varphi:Q_n(A,q)\to Q_n(B,r)$ is an isometry. If $\varphi$ is an
     anti-isometry ($r(\varphi x)=-q(x)$), the same computation gives
     $\widetilde r_n(\bar\varphi\,\bar x)=-\widetilde q_n(\bar x)$, so
     $\bar\varphi:Q_n(A,q)\to Q_n(B,r)$ is an anti-isometry. Composition is respected, so
     $Q_n$ is functorial for isometries and anti-isometries. Also $A[n]$ is unchanged
     on replacing $q$ by $-q$ and $\widetilde{(-q)}_n=-\widetilde q_n$, i.e.
     $Q_n(A,-q)=-Q_n(A,q)$.

  3. *Monoidality on $M_n$.* By (5.1.2), $\tau_n(q\oplus r)=\tau_n(q)\tau_n(r)$, so
     $\theta_n(A\oplus B)=\theta_n(A)+\theta_n(B)$ in $\mathbb Z/8$ when both are finite
     and $\theta_n(A\oplus B)=\infty$ otherwise; hence $M_n$ is a submonoid under
     $\oplus$. Since $(A\oplus B)[n]=A[n]\oplus B[n]$ and
     $q\oplus r$ vanishes on it iff $q|_{A[n]}=r|_{B[n]}=0$,
     $(\widetilde{A\oplus B})_n\cong \widetilde A_n\oplus \widetilde B_n$ carries
     $\widetilde{q\oplus r}_n$ to $\widetilde q_n\oplus\widetilde r_n$. Thus
     $Q_n(A\oplus B)\cong Q_n(A)\oplus Q_n(B)$, naturally.

  4. *Periodicity.* Let $e=\exp(A)$. For all $x\in A$,
     $2e\,q(x)=e\,b(x,x)=b(ex,x)=0$ in $\mathbb Q/\mathbb Z$, so $2eq(x)\in\mathbb Z$;
     and $(n+2e)x=nx$ for all $x$, so $A[n+2e]=A[n]$. Hence
     $\widetilde q_{n+2e}(\bar x)=(n+2e)q(x)=nq(x)=\widetilde q_n(\bar x)$, i.e.
     $Q_{n+2e}(A,q)=Q_n(A,q)$. (The period divides $2\exp(A)$.)

  5. *Similarity system.* Let $n\mid m$, say $m=nd$, and assume $(A,q)\in M_n\cap M_m$
     (both $Q_n(A,q)$ and $Q_m(A,q)$ are defined). Then
     $A[n]\subseteq A[m]$ because $nx=0\Rightarrow mx=dnx=0$. The natural surjection
     $\pi_{n,m}:A/A[n]\to A/A[m]$, $\bar x\bmod A[n]\mapsto\bar x\bmod A[m]$, is well
     defined and
     $$\widetilde q_m(\pi_{n,m}\bar x)=mq(x)=d\,nq(x)=d\,\widetilde q_n(\bar x)=\frac mn\,\widetilde q_n(\bar x).$$
     Thus $\pi_{n,m}$ is a similarity of factor $m/n$ (natural in $(A,q)$).

  6. *Stable realisation.* Let $F_0:\mathbf{Met}\to\mathbf{Herm}_{\mathbb C}[E_8^{-1}]$
     be the monoidal stable functor of Theorem C2 with $\operatorname{sig}\circ F_0=c$
     (signature in $\mathbb Z/8$). By 1–3, $F_n:=F_0\circ Q_n$ is a well-defined monoidal
     functor on $M_n$ (of isometry classes, with anti-isometries sent to conjugations)
     and
     $$\operatorname{sig}F_n(A,q)=c(Q_n(A,q))=\theta_n(A,q)\in\mathbb Z/8.$$
     If $\theta_n(A,q)\in\mathbb Z/8$ is finite, Theorem C1 applied to the finite metric
     group $Q_n(A,q)$ gives an even positive-definite lattice $L$ with
     $A_L\cong Q_n(A,q)$ and $\operatorname{sig}L\equiv c(Q_n(A,q))=\theta_n(A,q)\pmod8$;
     its class in Wall's stable category is canonical (Theorem C2). This is the last
     assertion of Theorem 5.1. $\square$

**Theorem 5.2 (condensation; §11 Theorem 2.1).** *If $\gcd(n,\exp A)=1$, then $\theta_n(A)=\theta_n(Q)$ for every condensation $A\to K^\perp/K$; for $n=1$ this holds for all forms. For every $n>1$ it fails, and the minimal order of a failing $A$ is*
$$m_{\mathrm{cond}}(n)=\min\Bigl(\varepsilon_2(v_2(n)),\ \min_{p^e\parallel n,\ p\ \text{odd}}p^{e+1}\Bigr),\qquad \varepsilon_2(0)=\infty,\ \varepsilon_2(1)=4,\ \varepsilon_2(2)=8,\ \varepsilon_2(k)=2^k\ (k\ge3),$$
*with explicit minimal examples ($C_1(1)\oplus C_1(3)$, $C_3(1)$, $C_k(1)$, $O(p,e+1,u)$); for $n=2^k$ this is $m_k=4,8,2^k$ of `smxs8vb3e/m4` Theorem F.*

**Proof.** Let $K\le(A,q)$ be isotropic, $Q=K^\perp/K$ with induced form $q_Q$; one
  has $|A|=|K|^2|Q|$. We use the accepted condensation formula (Theorem C3, Nikulin):
  $$c(A,q)=c(Q,q_Q),\qquad\text{equivalently}\qquad \tau(q_A)=\tau(q_Q),$$
$$|A|^{-1/2}G(q_A)=|Q|^{-1/2}G(q_Q),\qquad\text{or}\qquad G(q_A)=|K|\,G(q_Q). \tag{5.2.1}$$
  i.e. $G(q_A)=|K|\,G(q_Q)$ for the unnormalised Gauss sums.

  1. *Coprime order.* Suppose $\gcd(n,\exp A)=1$, with $e=\exp A$. Multiplication by
     $n$ is an automorphism of $A$, and $nq$ is non-degenerate: if
     $nb(x,y)=0$ for all $x$, then $b(x,ny)=0$ for all $x$, so $ny\in A^\perp=0$ and
     $y=0$. If $K$ is $q$-isotropic, then $nq|_K=n(q|_K)=0$, so $K$ is isotropic for the
     non-degenerate form $nq$; its orthogonal complement is still $K^\perp$ because
     $nb(x,y)=0\Leftrightarrow b(x,y)=0$ for $b(x,y)\in\frac1e\mathbb Z/\mathbb Z$ and
     $n$ invertible modulo $e$. The quotient form is $nq_Q$. Applying (5.2.1) to
     $(A,nq)$ gives
     $$c(A,nq)=c(Q,nq_Q).$$
     As $\gcd(n,e)=1$, $\tau_n(q)=\tau_1(nq)$ is nonzero and
     $\theta_n(A,q)=c(A,nq)$; likewise $\theta_n(Q,q_Q)=c(Q,nq_Q)$. Hence
     $\theta_n(A,q)=\theta_n(Q,q_Q)$.

  2. *$n=1$.* Here $\theta_1=c$, and (5.2.1) gives $c(A,q)=c(Q,q_Q)$ for every
     condensation.

  3. *Explicit failures for $n>1$.* Write $n=2^k m$ with $m$ odd.

     (a) $k=1$ ($n\equiv2\pmod4$). Let $A=C_1(1)\oplus C_1(3)$,
     $K=\langle(1,1)\rangle$. Then $q(1,1)=\frac14+\frac34=0$, so $K$ is isotropic; $|A|=4$,
     $|K|=2$, and $K^\perp=K$ (both are order $2$), so $Q=0$. Moreover
     $$\tau_n(C_1(1))=1+e^{2\pi i n/4}=1+e^{\pi i}=0\quad(n\equiv2\!\!\pmod4),$$
     so $\tau_n(q)=0$ and $\theta_n(A)=\infty$, while $\theta_n(0)=0$. Order $4$.

     (b) $k=2$ ($n\equiv4\pmod8$). Let $A=C_3(1)=(\mathbb Z/8,x^2/16)$,
     $K=\langle4\rangle$. Then $q(4)=16/16=1\equiv0$, so $K$ is isotropic; the polar
     form is $b(x,y)=xy/8$, so $K^\perp=\{x:x\cdot4\equiv0\pmod8\}=2\mathbb Z/8$, and
     $Q=K^\perp/K\cong\mathbb Z/2$ with $q_Q(\bar 2)=q(2)=4/16=1/4$; hence
     $Q\cong C_1(1)$. For $n=4m$, $m$ odd, $\theta_n(A)=\theta_4(A,mq)=\sigma_2(C_3(m))$
     (since multiplying the form of $C_3(1)$ by $m$ gives $C_3(m)$) and by the block
     formula
     $$\sigma_2(C_3(m))=m+4(3-2)\varepsilon(m)=m+4\varepsilon(m)\in\{1,7\}\neq0.$$
     On $Q\cong C_1(1)$ the exponent is $2\mid n$, so $nq_Q$ is integer-valued,
     $\tau_n(Q)=|Q|=2>0$ and $\theta_n(Q)=0$. Mismatch; order $8$.

     (c) $k\ge3$. Let $A=C_k(1)=(\mathbb Z/2^k,x^2/2^{k+1})$,
     $K=\langle2^{k-1}\rangle$. Then
     $q(2^{k-1})=2^{2k-2}/2^{k+1}=2^{k-3}\in\mathbb Z$ for $k\ge3$, so $K$ is
     isotropic; $b(x,y)=xy/2^k$, so $K^\perp=2\mathbb Z/2^k$, and
     $Q=2\mathbb Z/2^k/\{0,2^{k-1}\}\cong(\mathbb Z/2^{k-2},y^2/2^{k-1})=C_{k-2}(1)$. By
     the block formula $\theta_n(A)=\sigma_k(C_k(m))=\infty$ (the case $k=r$), while
     $\exp(Q)=2^{k-2}$ divides $2^k\mid n$, so $nq_Q$ is integer-valued,
     $\tau_n(Q)=|Q|$ and $\theta_n(Q)=0$. Mismatch; order $2^k$.

     (d) $p^e\,\|\,n$ with $p$ odd: write $n=p^em$, $p\nmid m$. Let
     $A=O(p,e+1,u)=(\mathbb Z/p^{e+1},ux^2/p^{e+1})$, $K=\langle p^e\rangle$. Then
     $q(p^e)=up^{2e}/p^{e+1}=up^{e-1}\in\mathbb Z$, so $K$ is isotropic; the polar form
     is $b(x,y)=2uxy/p^{e+1}$, so
     $K^\perp=\{x:2uxp^e/p^{e+1}\in\mathbb Z\}=p\mathbb Z/p^{e+1}$, and
     $$Q=K^\perp/K\cong(\mathbb Z/p^{e-1},uy^2/p^{e-1})=O(p,e-1,u)$$
     (with $Q=0$ when $e=1$). Moreover
     $$\tau_n(A)=\sum_{a\bmod p^{e+1}}e^{2\pi i\,p^emu a^2/p^{e+1}}
       =p^e\sum_{a\bmod p}e^{2\pi i\,mu a^2/p}.$$
     By the standard quadratic Gauss sum $\sum_{a\bmod p}e^{2\pi i\,v a^2/p}=\varepsilon_p\,(v/p)\sqrt p$
     with $\varepsilon_p=1$ for $p\equiv1\pmod4$ and $\varepsilon_p=i$ for $p\equiv3\pmod4$,
     we get $\theta_n(A)=c(O(p,1,mu))$: this is $0$ or $4$ if $p\equiv1\pmod4$ (equal to
     $4$ iff $(mu/p)=-1$) and $2(mu/p)\in\{2,6\}$ if $p\equiv3\pmod4$. Choosing $u$ with
     $(mu/p)=-1$ when $p\equiv1\pmod4$ (and any $u$ when $p\equiv3\pmod4$) makes
     $\theta_n(A)\neq0$. On $Q$, $\exp(Q)\mid p^{e-1}\mid p^e\mid n$ and $p$ is odd, so
     $nq_Q$ is integer-valued and $\theta_n(Q)=0$. Mismatch; order $p^{e+1}$.

  4. *Lower bounds.*

     - *$2$-primary part.* Let $B$ be $2$-primary and $n=2^km$, $m$ odd. Then
       $\tau_n(q)=\tau_{2^k}(mq)$, so $\theta_n(B,q)=\sigma_k(B,mq)$. Multiplication by
       $m$ is a bijection on the isometry classes of $2$-primary forms of a fixed order
       (inverse scalar $m^{-1}$ modulo the exponent), so the minimal order of a
       $2$-primary condensation failure for $\theta_n$ equals the minimal order $m_k$ for
       $\sigma_k$. We prove directly that $m_k=4,8,2^k$ for $k=1,2,\ge3$ (this is
       `smxs8vb3e/m4` Theorem F):

       * If $|B|<2^k$, every Wall–Durfee block of $B$ has exponent $r<k$ (a block has
         order $2^r$ or $2^{2r}$), and the block formulas give $\sigma_k(C_r)=0$,
         $\sigma_k(E_r)=0$, $\sigma_k(F_r)=0$ for $r<k$. Hence
         $\sigma_k(B)=0$; also $|K^\perp/K|=|B|/|K|^2\le|B|<2^k$ gives
         $\sigma_k(K^\perp/K)=0$. So $m_k\ge2^k$ for all $k\ge1$.

       * $k=1$: the only forms of order $2$ are $C_1(t)$ ($t=1,3$), with $q(1)=t/4\neq0$,
         so there is no nontrivial isotropic subgroup; hence $m_1\ge4$, and (a) attains
         $4$.

       * $k=2$: at order $4$ the nine classes are $C_2(t)$, $C_1(a)\oplus C_1(b)$,
         $E_1$, $F_1$. For $C_2(t)$, $q(2)=t/2\neq0$, so there is no isotropic element.
         For $C_1(a)\oplus C_1(b)$ the only possible isotropic nonzero element is $(1,1)$,
         which is isotropic exactly when $a+b\equiv0\pmod4$ (i.e. $\{a,b\}=\{1,3\}$), and
         then $K^\perp=K$ and $Q=0$; here $\sigma_2(C_1(1)\oplus C_1(3))=0+0=0=\sigma_2(0)$.
         For $E_1$ the isotropic subgroups of order $2$ are $K=\langle(1,0)\rangle$ and
         $K=\langle(0,1)\rangle$, with $K^\perp=K$, $Q=0$ and $\sigma_2(E_1)=0=\sigma_2(0)$.
         For $F_1$, $q$ takes values $0,\frac12$, so no nonzero isotropic element exists.
         Thus no mismatch of order $4$; hence $m_2\ge8$, and (b) attains $8$.

       * $k\ge3$: (c) attains $2^k$, so $m_k=2^k$.

     - *odd $p$-primary part.* Let $p^e\,\|\,n$, $p$ odd. If $B$ is $p$-primary with
       $\exp(B)\mid p^e$, then $p^e$ annihilates $B$ and $p^e q_B$ is integer-valued
       (for $x\in B$, $2q_B(x)=b(x,x)\in\frac1{\exp B}\mathbb Z/\mathbb Z$ and $2$ is
       invertible modulo $p^{e}$), so $nq_B=p^emq_B$ is integer-valued; hence
       $\tau_n(B)=|B|$ and $\theta_n(B)=0$. Every quotient of $B$ has exponent dividing
       $\exp(B)\mid p^e\mid n$, so its $\theta_n$ is also $0$. Therefore a mismatch at
       $p$ forces $\exp(B)\ge p^{e+1}$, hence $|B|\ge p^{e+1}$; (d) attains $p^{e+1}$.

  5. *Global minimum.* Every finite metric group decomposes orthogonally over its Sylow
     subgroups, $(A,q)=\bigoplus_p(A_p,q_p)$; any subgroup $K\le A$ splits as
     $K=\bigoplus_pK_p$ with $K_p=K\cap A_p$, each $K_p$ isotropic, and
     $K^\perp/K=\bigoplus_pK_p^{\perp_p}/K_p$. By (5.1.2),
     $\theta_n(A\oplus B)=\theta_n(A)+\theta_n(B)$ (with $\infty$ absorbing), so a
     mismatch $\theta_n(A)\neq\theta_n(Q)$ forces a mismatch at some prime $p$. Then
     $|A|\ge|A_p|\ge$ the $p$-primary minimal failure order, which is
     $\varepsilon_2(v_2(n))$ for $p=2$ (with $\varepsilon_2(0)=\infty$, i.e. no
     $2$-primary failure when $n$ is odd, by part 1) and $p^{e+1}$ for $p^e\,\|\,n$
     odd. Conversely, taking the corresponding explicit example of part 3 (with all
     other Sylow components zero) attains the minimum. Therefore
     $$m_{\mathrm{cond}}(n)=\min\Bigl(\varepsilon_2(v_2(n)),\ \min_{p^e\parallel n,\ p\ \text{odd}}p^{e+1}\Bigr),$$
     with $\varepsilon_2(0)=\infty$, $\varepsilon_2(1)=4$, $\varepsilon_2(2)=8$,
     $\varepsilon_2(k)=2^k$ ($k\ge3$). For $n=1$ the minimum is empty ($=\infty$); for
     $n>1$ it is finite and failure occurs. For $n=2^k$ ($k\ge1$) this is exactly
     $m_k=4,8,2^k$ of `smxs8vb3e/m4` Theorem F. $\square$

**Theorems 5.3–5.5 (sharp strict obstructions; §11 Theorems 3.1–3.3).** *For every $n\ge1$ there is no additive $s\colon M_n\to\mathbb Z$ with $s\equiv\theta_n\pmod8$: the forms $C_{k+2}(1)$ and $C_{k+2}(5)$ ($k=v_2(n)$, order $2^{k+2}$) satisfy $C_{k+2}(1)^{\oplus2}\cong C_{k+2}(5)^{\oplus2}$ with $\theta_n$ differing by $4$ (via $\bigl(\begin{smallmatrix}1&2\\-2&1\end{smallmatrix}\bigr)$), and $O(p,1,1)$, $O(p,1,u)$ ($p\nmid n$ odd, $u$ a non-residue) do at order $p$; $2^{k+2}$ is minimal for the $2$-primary class. No strict family is anti-isometry compatible: real forms with $\theta_n=4$ exist, the minimal $2$-primary order being $2^{2(k+1)}$ (attained by $m^{-1}F_{k+1}$), and over all forms the minimum is $4$ for $n$ odd ($F_1$) and $5$ for $n$ even with $5\nmid n$ ($O(5,1,u)$); the remaining even case $5\mid n$ is not determined here (e.g. $n=10$ has minimum $9$, attained by $O(3,1,1)^{\oplus2}$). Consequently no monoidal family of even lattices with $A_{L_n(A)}\cong Q_n(A)$ or $\operatorname{sig}L_n(A)\equiv\theta_n\pmod8$ exists; the parity law $\theta_n\equiv\operatorname{rank}_2(Q_n)\pmod2$ obstructs $|A|$- and $|Q_n(A)|$-dimensional models; tensor compatibility with $\langle2\rangle$ is obstructed by a prime $p\equiv3\pmod8$, $p\nmid n$ (then $\theta_n(O(p,1,2))\equiv-\theta_n(O(p,1,1))\in\{2,6\}$).*

**Proof.** Recall $M_n=\{(A,q):\theta_n(A,q)\neq\infty\}$, a submonoid under
  $\oplus$; on $M_n$ the invariant $\theta_n$ takes values in $\mathbb Z/8$. A *strict
  natural graded family* on a submonoid $C\subseteq M_n$ is a family $V_n(A)$ of
  non-degenerate complex Hermitian (or Krein) spaces, or even lattices with their
  signatures, such that (i) $V_n(A)$ depends only on the isometry class of $(A,q)$;
  (ii) $V_n(A\oplus B)\cong V_n(A)\oplus V_n(B)$ (signature additivity); (iii)
  $\operatorname{sig}V_n(A)\equiv\theta_n(A)\pmod8$ with integral signature (the strict,
  not stable mod $8$, reading). It is *anti-isometry compatible* if
  $(A,q)\cong(A,-q)$ implies $V_n(A,q)\cong\overline{V_n(A,q)}$.

  **(5.3) Additivity obstruction (source Theorem 3.1).**
  *Claim.* For every $n\ge1$ there is no function $s:M_n\to\mathbb Z$ with
  $s(A\oplus B)=s(A)+s(B)$ and $s\equiv\theta_n\pmod8$. In particular no strict
  natural graded family exists for any $n\ge1$.

  1. *$2$-primary witness.* Let $k=v_2(n)$, $m=n/2^k$ (odd), $r=k+2$, and
     $M=\begin{pmatrix}1&2\\-2&1\end{pmatrix}$. Then
     $M^{\mathsf T}M=5I_2$ and $\det M=5$. On $(\mathbb Z/2^r)^2$ with
     $q_r(x)=x^{\mathsf T}x/2^{r+1}$ (which is the quadratic form of
     $C_r(1)\oplus C_r(1)$), the matrix $M$ is invertible modulo $2^r$ (determinant $5$,
     odd) and
     $$q_r(Mx)=\frac{x^{\mathsf T}M^{\mathsf T}Mx}{2^{r+1}}=\frac{5\,x^{\mathsf T}x}{2^{r+1}}=q_{C_r(5)\oplus C_r(5)}(x).$$
     Hence $C_r(1)^{\oplus2}\cong C_r(5)^{\oplus2}$. By the block formula (with
     $0\le k<r=k+2$,
     $$\theta_n(C_{k+2}(t))=\sigma_k(C_{k+2}(mt))=mt+4(r-k)\varepsilon(mt)\equiv mt\pmod8,$$
     because $4(r-k)=8\equiv0\pmod8$. Therefore
     $$\theta_n(C_{k+2}(1))\equiv m,\qquad \theta_n(C_{k+2}(5))\equiv5m\pmod8,$$
     $$\theta_n(C_{k+2}(1))-\theta_n(C_{k+2}(5))\equiv-4m\equiv4\pmod8; \tag{5.3.1}$$
     both values are finite ($k<k+2$), so both forms lie in $M_n$ and have order
     $2^{k+2}$. If an additive $s\equiv\theta_n\pmod8$ existed, write
     $A=C_{k+2}(1)$, $B=C_{k+2}(5)$; from $A\oplus A\cong B\oplus B$ we would get the
     **exact integer** equality $2s(A)=s(A\oplus A)=s(B\oplus B)=2s(B)$, hence
     $s(A)=s(B)$, contradicting $s(A)-s(B)\equiv\theta_n(A)-\theta_n(B)\equiv4\pmod8$.
     (The passing from $2s(A)=2s(B)$ to $s(A)=s(B)$ uses integrality of $s$; this is the
     step where the strict reading matters.)

  2. *Odd-order witness.* Let $p\nmid n$ be an odd prime and $u$ a quadratic
     non-residue modulo $p$. Set $X=O(p,1,1)=(\mathbb Z/p,x^2/p)$,
     $Y=O(p,1,u)=(\mathbb Z/p,ux^2/p)$. Choose $a,b\in\mathbb F_p$ with
     $a^2+b^2=u$ (the two sets $\{a^2\}$ and $\{u-b^2\}$ each have $(p+1)/2$ elements,
     so they intersect). Then $M=\begin{pmatrix}a&b\\-b&a\end{pmatrix}$ satisfies
     $M^{\mathsf T}M=(a^2+b^2)I=uI$, so $X^{\oplus2}\cong Y^{\oplus2}$. Since $p\nmid n$,
     $n$ is a unit modulo $p$ and
     $$\theta_n(X)=c(O(p,1,n)),\qquad \theta_n(Y)=c(O(p,1,un)).$$
     By the block formula for $O(p,1,v)$: if $p\equiv1\pmod4$ then
     $c(O(p,1,v))\in\{0,4\}$, equal to $4$ iff $(v/p)=-1$; if $p\equiv3\pmod4$ then
     $c(O(p,1,v))=2(v/p)\in\{2,6\}$. In either case replacing $v=n$ by $un$ with
     $(u/p)=-1$ interchanges the two values and their difference is $4\pmod8$. The same
     integrality argument as in 1 gives a contradiction. In particular there are
     witnesses of order $3$ when $3\nmid n$, of order $5$ when $3\mid n$ and $5\nmid n$,
     and so on.

  3. *Minimality of $2^{k+2}$ for the $2$-primary class.* Let $B$ be a $2$-primary form
     of order $<2^{k+2}$; every Wall–Durfee block of $B$ has exponent $r\le k+1$. By the
     block formulas: $C_r(t)$ contributes $0$ ($r<k$), $\infty$ ($r=k$), or
     $t+4\varepsilon(t)\in\{1,7\}$ ($r=k+1$); $E_r$ contributes $0$; and $F_r$ with
     $2r<k+2$ satisfies $r\le k$ (for $k\ge1$; for $k=0$, $2^{k+2}=4$ and no $F$-block
     occurs below order $4$), so it contributes $0$. Hence $\sigma_k(B)\in\{0,1,7,\infty\}$.
     Since $\theta_n(B,q)=\sigma_k(B,mq)$ and $q\mapsto mq$ is a bijection on the
     isometry classes of $2$-primary forms of each fixed order, also
     $\theta_n(B)\in\{0,1,7,\infty\}$. If $A\oplus A\cong B\oplus B$ and both have order
     $<2^{k+2}$: if $\theta_n(A),\theta_n(B)$ are finite in $\{0,1,7\}$, then
     $2\theta_n(A)\equiv2\theta_n(B)\pmod8$, and the doubles $0,2,14\equiv6$ of the three
     possible values are pairwise distinct mod $8$, so $\theta_n(A)=\theta_n(B)$; if one
     of them is $\infty$, then $\tau_n(A)=0$ gives
     $\tau_n(B)^2=\tau_n(B\oplus B)=\tau_n(A\oplus A)=0$, so $\tau_n(B)=0$ and
     $\theta_n(B)=\infty$. Thus no obstruction pair with difference $4$ exists below
     $2^{k+2}$, while (5.3.1) exhibits one at $2^{k+2}$.

  **(5.4) Anti-isometry obstruction (source Theorem 3.2).**
  *Claim.* For every $n\ge1$ there is a real finite metric group $(A,q)$ (i.e.
  $(A,q)\cong(A,-q)$) with $\theta_n(A,q)\equiv4\pmod8$. Consequently no strict graded
  family on $M_n$ (or on its $2$-primary or odd-order submonoids) is anti-isometry
  compatible. In the $2$-primary class the minimal order of a real form with
  $\theta_n=4$ is $2^{2(k+1)}$, $k=v_2(n)$, attained by the form $A$ on
  $(\mathbb Z/2^{k+1})^2$ with quadratic form $m^{-1}q_{F_{k+1}}$; over all forms the
  minimum is $4$ for $n$ odd (witness $F_1$) and $5$ for $n$ even with $5\nmid n$
  (witness $O(5,1,u)$ with $(un/5)=-1$).

  1. *Hermitian lemma.* A non-degenerate complex Hermitian space $V$ of signature
     $(p,q)$ has conjugate $\overline V$ of signature $(q,p)$; hence $V\cong\overline V$
     iff $p=q$, i.e. iff $\operatorname{sig}V=0$. (Equivalently, for an even lattice $L$
     in place of $V$, $\operatorname{sig}(-L)=-\operatorname{sig}L$, so
     $L\cong-L$ forces $\operatorname{sig}L=0$.) Therefore, if $(A,q)$ is real and
     $\theta_n(A,q)=4$, then any strict family has
     $\operatorname{sig}V_n(A)\equiv4\pmod8\neq0$, so $V_n(A)\not\cong\overline{V_n(A)}$,
     contradicting anti-isometry compatibility.

  2. *The $2$-primary witness $m^{-1}F_{k+1}$.* For $r\ge1$,
     $F_r=((\mathbb Z/2^r)^2,(x^2+xy+y^2)/2^r)$ is real: for $r=1$, $q$ takes values
     $0,\frac12$, so $-q=q$ and the identity is an anti-isometry; for $r=2$, the matrix
     $\begin{pmatrix}1&2\\2&3\end{pmatrix}\pmod4$ is an anti-isometry (direct check,
     `smxshs6e8/m6` Theorem 2(b)); for $r\ge3$, $F_r$ has no cyclic blocks, so the
     accepted reality criterion `eq:blockcrit` (`smxshs6e8/m6` §3.4) is vacuous and
     $F_r$ is real. Let $k=v_2(n)$ and $m=n/2^k$ (odd). Multiplication by $m^{-1}$ is a
     well-defined automorphism of the coefficient module
     $\mathbb Z/2^{k+1}\mathbb Z$; the form $q_A:=m^{-1}q_{F_{k+1}}$ on
     $(\mathbb Z/2^{k+1})^2$ is non-degenerate and real (the anti-isometry of
     $F_{k+1}$ is also an anti-isometry of $m^{-1}F_{k+1}$). Moreover
     $mq_A=q_{F_{k+1}}$, so
     $$\theta_n(A,q_A)=\theta_{2^k}(A,mq_A)=\sigma_k(F_{k+1})=4,$$
     since $k<k+1$ and $(k+1)-k=1$ is odd. The order is $|A|=2^{2(k+1)}$.

  3. *Lower bound for $2$-primary forms.* Let $B$ be any $2$-primary form with
     $\theta_n(B,q)=4$, and put $q'=mq$. Then $q\mapsto m^{-1}q'$ is an order-preserving
     bijection of $2$-primary isometry classes and $\sigma_k(B,q')=\theta_n(B,q)=4$, so
     it suffices to bound the order of a $2$-primary form $B'$ with $\sigma_k(B')=4$.
     In the Wall–Durfee decomposition of $B'$: a block $C_r(t)$ with $r<k$ contributes
     $0$, with $r=k$ contributes $\infty$ (excluded by finiteness), and with $r>k$
     contributes the **odd** residue $t+4(r-k)\varepsilon(t)$; a block $E_r$ contributes
     $0$; a block $F_r$ contributes $4$ if $r>k$ and $r-k$ odd, and $0$ otherwise. For
     the sum to equal $4\in\mathbb Z/8$ (even), the number of $C_r$-blocks with $r>k$
     must be even. If there are at least two of them, each has order $2^r\ge2^{k+1}$,
     giving $|B'|\ge2^{2(k+1)}$. If there are none, the $F$-blocks must contribute
     $4\pmod8$, so at least one $F_r$ with $r>k$ and $r-k$ odd occurs; its order is
     $2^{2r}\ge2^{2(k+1)}$. Hence always $|B|=|B'|\ge2^{2(k+1)}$, with equality
     attained in 2.

  4. *Global minimum over all forms.*

     - $n$ odd: $F_1$ is real, has order $4$, and since $n$ is odd, $nq_{F_1}=q_{F_1}$
       (as $q_{F_1}$ takes values in $\{0,\frac12\}$), so
       $\theta_n(F_1)=c(F_1)=4r=4$ ($r=1$). No form of order $<4$ has $\theta_n=4$:
       order $1$ gives $0$; order $2$ gives $C_1(t)$ with
       $\theta_n=c(C_1(nt))=nt+4\varepsilon(nt)\in\{1,7\}$; order $3$ gives
       $O(3,1,v)$ with $\theta_n=c(O(3,1,nv))=2(nv/3)\in\{2,6\}$. So the minimum is $4$.

     - $n$ even with $5\nmid n$: let $p=5$ and choose $u$ with $(un/5)=-1$. Then
       $O(5,1,u)=(\mathbb Z/5,ux^2/5)$ is real because $-1$ is a square mod $5$: the
       multiplication $x\mapsto 2x$ gives $q(2x)=4ux^2/5\equiv-ux^2/5=-q(x)\pmod1$.
       Since $5\nmid n$, $\theta_n(O(5,1,u))=c(O(5,1,un))=4$ (the case $p\equiv1\pmod4$,
       $(un/5)=-1$). Minimality: forms of order $<5$ are of orders $1,2,3,4$.
       Order $1$ gives $0$; a form $C_1(t)$ of order $2$ has
       $\theta_n=0$ if $4\mid n$ and $\theta_n=\infty$ if $n\equiv2\pmod4$
       (indeed $\tau_n(C_1(t))=1+e^{\pi i nt/2}$), so never $4$; a form $O(3,1,v)$ of
       order $3$ has $\theta_n=0$ if $3\mid n$ and $\theta_n=2(nv/3)\in\{2,6\}$ if
       $3\nmid n$, so never $4$. It remains
       to exclude order $4$. The nine classes of order $4$ are $C_2(t)$,
       $C_1(a)\oplus C_1(b)$, $E_1$, $F_1$, and for a $2$-primary form $B$ of order $4$
       we have $\theta_n(B)=\sigma_k(B,mq_B)$ with $k=v_2(n)$. If $k=1$, the block
       formulas give: $C_2(t)\mapsto t+4\varepsilon(t)\in\{1,7\}$;
       $C_1(a)\oplus C_1(b)\mapsto\infty$; $E_1,F_1\mapsto0$ — so
       $\theta_n(B)\in\{0,1,7,\infty\}$. If $k=2$, then $C_2(t)\mapsto\infty$ (the
       case $k=r$) and $C_1\oplus C_1,E_1,F_1\mapsto0$ (the case $k>r$ or $E,F$), so
       $\theta_n(B)\in\{0,\infty\}$. If $k\ge3$, then $2^kq_B$ is integer-valued on
       every block of order $4$ (for $C_2(t)$: $2^k\cdot tx^2/8=2^{k-3}tx^2\in\mathbb Z$;
       for $C_1(t),E_1,F_1$ this is immediate), so $\theta_n(B)=0$. In no case is the
       value $4$. Hence the minimum is $5$.

     - The odd-order submonoid is also obstructed for every $n$: choose an odd prime
       $p\equiv1\pmod4$ with $p\nmid n$ (Dirichlet; concretely $p=5$ if $5\nmid n$, else
       $p=13$, etc.) and $u$ with $(un/p)=-1$; then $O(p,1,u)$ is real and
       $\theta_n(O(p,1,u))=4$. (For $n$ odd and $5\nmid n$ the minimum on the odd-order
       submonoid is $5$, as above.)

  **(5.5) Lattice-level corollary and parity law (source Corollary 3.3).**
  *Claim.* (i) There is no family of even lattices $L_n(A)$ ($A\in M_n$, $n\ge1$) with
  $A_{L_n(A)}\cong Q_n(A)$ and $L_n(A\oplus B)\cong L_n(A)\oplus L_n(B)$; this holds
  even if indefinite lattices are allowed and even if $A_{L_n(A)}\cong Q_n(A)$ is
  weakened to $\operatorname{sig}L_n(A)\equiv\theta_n(A)\pmod8$. (ii) For every
  $(A,q)\in M_n$,
  $$\theta_n(A,q)\equiv\operatorname{rank}_2(Q_n(A,q))\pmod2, \tag{5.5.1}$$
  where $\operatorname{rank}_2(B)=\dim_{\mathbb F_2}(B/2B)$ is the number of even cyclic
  factors of $B$; consequently no natural model $V_n(A)$ with
  $\dim V_n(A)=|A|$, or with $\dim V_n(A)=|Q_n(A)|$, can exist for all forms.

  1. *Lattice level.* Suppose such a family existed and put $s(A):=\operatorname{sig}L_n(A)\in\mathbb Z$.
     Signature is additive under orthogonal direct sums, so $s(A\oplus B)=s(A)+s(B)$; and
     Milgram's formula (Theorem C1) gives
     $$s(A)\equiv c(A_{L_n(A)})=c(Q_n(A,q))=\theta_n(A,q)\pmod8$$
     by Theorem 5.1. Thus $s$ would be an additive integer lift of $\theta_n$ on $M_n$,
     contradicting (5.3). The same argument applies if only
     $\operatorname{sig}L_n(A)\equiv\theta_n(A)\pmod8$ is assumed; and it does not use
     definiteness of $L_n(A)$.

  2. *Parity law.* By Theorem 5.1, $\theta_n(A,q)=c(Q_n(A,q))$. The accepted parity law
     (`results/​tex/​signature-mod8.tex`, Proposition `prop:parity`; source synthesis §3.5)
     states $c(B,r)\equiv\operatorname{rank}_2(B)\pmod2$ for every finite metric group,
     proved blockwise: each $C_r(t)$ has $\operatorname{rank}_2=1$ and
     $c(C_r(t))\equiv t+4r\varepsilon(t)$ odd; each $E_r,F_r$ has
     $\operatorname{rank}_2=2$ and even $c$; each $O(p,k,u)$ has
     $\operatorname{rank}_2=0$ and even $c$; and both sides are additive over orthogonal
     sums. Applying this to $B=Q_n(A,q)$ gives (5.3.4).

  3. *Dimension obstruction.* A Hermitian space $V$ of dimension $d$ has signature
     $p-q\equiv p+q=d\pmod2$, so a natural model with $\dim V_n(A)=d$ and
     $\operatorname{sig}V_n(A)\equiv\theta_n(A)$ requires
     $\theta_n(A)\equiv d\pmod2$.

     - If $d=|A|$ and $A$ has odd order $>1$, then $d$ is odd, while $Q_n(A)$ has odd
       order, so $\operatorname{rank}_2(Q_n(A))=0$ and $\theta_n(A)\equiv0\pmod2$ by
       (5.3.4): contradiction.

     - If $d=|Q_n(A)|$ and $A$ has odd order $>1$, then $|Q_n(A)|$ is odd and
       $\theta_n(A)\equiv0\pmod2$: contradiction.

     - If $A$ is $2$-primary and $\operatorname{rank}_2(Q_n(A))$ is odd (e.g. $Q_n(A)$
       cyclic of even order), then $|Q_n(A)|$ is even (it has an even cyclic factor) and
       $|A|=|Q_n(A)|\,|A[n]|$ is even, while $\theta_n(A)$ is odd by (5.3.4):
       contradiction. (If $Q_n(A)=0$, then $\theta_n(A)=0$.)

  **(5.5′) Tensor compatibility (source Proposition 3.4).**
  *Claim.* For no $n\ge1$ can a natural family $V_n$ satisfy
  $\operatorname{sig}V_n(A\otimes\langle2\rangle)=\operatorname{sig}V_n(A)$ for all
  $A\in M_n$ (where $A\otimes\langle2\rangle=(A,2q)$).
  *Proof.* Choose an odd prime $p\equiv3\pmod8$ with $p\nmid n$ (Dirichlet's theorem on
  primes in arithmetic progressions). Let $A=O(p,1,1)=(\mathbb Z/p,x^2/p)\in M_n$
  (since $p\nmid n$, $\theta_n(A)$ is finite). Tensoring by $\langle2\rangle$ changes
  $q$ to $2q$, so $A\otimes\langle2\rangle\cong O(p,1,2)$. Since $p\nmid n$ and
  $p\equiv3\pmod4$,
  $$\theta_n(O(p,1,v))=c(O(p,1,nv))=2(nv/p)\in\{2,6\}\pmod8,$$
  and because $p\equiv3\pmod8$ the supplement to quadratic reciprocity gives
  $(2/p)=-1$. Therefore
  $$\theta_n(O(p,1,2))=2(2n/p)=2(2/p)(n/p)=-2(n/p)=-\theta_n(O(p,1,1))\pmod8.$$
  As $(n/p)=\pm1$, the two values are $2$ and $6$ (in some order) and are distinct.
  Tensor compatibility would force equal signatures, hence equal $\theta_n$ modulo $8$,
  a contradiction. $\square$

**Theorem 5.6 (canonical positive realisation; §11 Theorem 4.1).** *The lexicographically least Wall–Durfee block multiset of $X$, with a fixed even positive-definite lattice $L(b)$ for each block, gives $L(X)$ depending only on the isometry class with $A_{L(X)}\cong X$ and $\operatorname{sig}L(X)\equiv c(X)\pmod8$; $L_n(A,q)=L(Q_n(A,q))$ is the corresponding positive-definite lattice realising $\theta_n$. The construction is not equipped with a canonical $\operatorname{Aut}(A,q)$-action; it is non-monoidal and (for $n>1$) non-condensation, sharp by the obstructions above.*

**Proof.** Fix a total order on the set of Wall–Durfee block types
  $C_r(t),E_r,F_r,O(p,k,u)$. For a finite metric group $X$ let $\mathcal D(X)$ be the
  set of finite multisets of blocks whose orthogonal sum is isometric to $X$.

  1. *$\mathcal D(X)$ is finite and non-empty.* Non-emptiness is the Wall–Durfee /
     Jordan decomposition theorem (every $2$-primary finite metric group is an
     orthogonal sum of blocks $C_r(t),E_r,F_r$, and every odd-primary one of blocks
     $O(p,k,u)$). If $|X|=\prod_p p^{e_p}$, then a block multiset summing to $X$ has at
     most $\sum_p e_p$ blocks (each block has order $p^k$ with $k\ge1$), and for each
     prime $p$ there are only finitely many block types of order $p^k$ (finitely many
     $k\le e_p$; for each $k$ finitely many labels $t$ or $u$). Hence
     $\mathcal D(X)$ is finite. Let $\mathrm{NF}(X)$ be its lexicographically least
     element.

  2. *Choice of block lattices.* Choose once and for all, for each block type $b$, an
     even positive-definite lattice $L(b)$ with discriminant form
     $A_{L(b)}\cong b$; such a lattice exists by Theorem C1
     (Milgram–Nikulin–Wall–Zhu; explicit Gram matrices for all blocks are also recalled
     in synthesis §3.1). Define
     $$L(X):=\bigoplus_{b\in\mathrm{NF}(X)}L(b)\qquad\text{(with multiplicities)}.$$

  3. *Properties of $L(X)$.* If $X\cong Y$, then $\mathcal D(X)=\mathcal D(Y)$, hence
     $\mathrm{NF}(X)=\mathrm{NF}(Y)$ and $L(X)\cong L(Y)$. The discriminant form is
     additive under orthogonal sums,
     $A_{L\oplus M}\cong A_L\oplus A_M$ with $q_{L\oplus M}=q_L\oplus q_M$, so
     $A_{L(X)}\cong\bigoplus_{b\in\mathrm{NF}(X)}A_{L(b)}\cong X$. Signatures add and
     Milgram's formula (Theorem C1) gives
     $\operatorname{sig}L(b)\equiv c(b)\pmod8$; since $c$ is additive over orthogonal
     sums (Gauss sums multiply),
     $$\operatorname{sig}L(X)=\sum_{b\in\mathrm{NF}(X)}\operatorname{sig}L(b)\equiv\sum_{b\in\mathrm{NF}(X)}c(b)=c(X)\pmod8.$$
     This proves report Theorem 4.1(1).

  4. *The graded family.* For $n\ge1$ and $(A,q)\in M_n$, Theorem 5.1 supplies the
     finite metric group $Q_n(A,q)$ with $c(Q_n(A,q))=\theta_n(A,q)$. Put
     $$L_n(A,q):=L\bigl(Q_n(A,q)\bigr).$$
     By 3 applied to $X=Q_n(A,q)$: $L_n(A,q)$ is an even positive-definite lattice with
     $A_{L_n(A,q)}\cong Q_n(A,q)$ and
     $\operatorname{sig}L_n(A,q)\equiv c(Q_n(A,q))=\theta_n(A,q)\pmod8$. Since $Q_n$ is
     functorial for isometries (Theorem 5.1), the isometry class of $L_n(A,q)$ depends
     only on the isometry class of $(A,q)$. This proves report Theorem 4.1(2).

  5. *Sharpness and failures of stronger compatibilities.* Monoidality fails by
     Theorem 5.3 (an even-lattice family with $A_{L_n(A)}\cong Q_n(A)$ and
     $L_n(A\oplus B)\cong L_n(A)\oplus L_n(B)$ would give an additive integer lift
     $A\mapsto\operatorname{sig}L_n(A)$ of $\theta_n$). Anti-isometry compatibility in
     the strict category fails by Theorem 5.4, and condensation compatibility for $n>1$
     fails by finite-finite examples of Theorem 5.2: for $n=2$, $A=F_2$ with the Lagrangian $K=2A$ has $\theta_2(F_2)=\sigma_1(F_2)=4\ne0=\theta_2(0)$, and for $n=2^k$ ($k\ge3$), $A=C_{k+1}(1)$ with $K=\langle 2^k\rangle$ has $Q\cong C_{k-1}(1)$ and $\theta_n(A)=1\ne0=\theta_n(Q)$ (both forms lie in $M_n$). For $n=1$, $Q_1(A,q)=(A,q)$ and $L_1(A)=L(A)$ is isometry-class natural. The construction is not Aut-equivariant: it depends on
     the auxiliary total order on block types and on the chosen lattices $L(b)$, and no
     action of $\operatorname{Aut}(A,q)$ on $L(X)$ is asserted; imposing
     Aut-equivariance on top of the family is precisely the Aut-lift splitting problem
     (source Q1, not addressed in §11). This is the content of report Theorem 4.1(3).
     $\square$

### 5.3 Completeness of the graded invariants

* **Refinement rigidity (§6, m4).** For a fixed non-degenerate symmetric bilinear form $b$ on $A$, two homogeneous quadratic refinements $q,q'$ are isometric iff $c(A,q)=c(A,q')\in\mathbb Z/8$. Hence $(A,b,c)$ determines $(A,q)$, and for $2$-primary forms $(\text{group type},\sigma_0,\sigma_1,\sigma_2,\dots)$ is a complete invariant; $\sigma_0$ cannot be dropped ($C_1(1)$ vs $C_1(3)$; $E_1$ vs $F_1$).

* **Failure for general groups.** For every odd prime $p$ and even $e\ge2$, $O(p,e,1)$ and $O(p,e,u_p)$ ($u_p$ a quadratic non-residue) are non-isometric with $\theta_{2^k}=0$ for all $k\ge0$ (smallest $O(3,2,1)$ vs $O(3,2,2)$): even-exponent odd-primary blocks are invisible to the whole $2$-power sequence. Adding the odd-prime higher Gauss sums $\theta_n$ gives a complete invariant of all finite metric groups, periodic modulo $2\exp(A)$.

* **Mixed-prime incompleteness (§6).** The Kawauchi–Kojima sequence is not complete for mixed primes: $(\mathbb Z/15,8x^2/15)$ and $(\mathbb Z/15,x^2/15)$ are non-isometric but both have $\sigma_k=2$ for all $k\ge0$; more generally $O(p,1,1)\oplus O(q,1,1)$ and $O(p,1,u)\oplus O(q,1,v)$ for distinct primes $p,q\equiv3\pmod8$ and nonsquares $u,v$ have $\sigma_k=4$ for all $k$.

* **Census counts.** The number of isometry classes of $2$-primary finite metric groups of order $2^e$, $e=0,\dots,16$, is $1,2,9,12,30,48,99,150,281,\mathbf{416},\mathbf{715},\mathbf{1046},\mathbf{1703},\mathbf{2460},\mathbf{3847},\mathbf{5474},\mathbf{8274}$ (explicit rule-closure certificates); for every $2$-primary form of order $\le2^{16}$ the class is determined by $(\text{group type},N_q)$ and by $(\text{group type},(\sigma_k)_{k\ge0})$, while $(\sigma_k)_{k\ge1}$ alone is not complete ($C_1(1)\oplus C_r(1)$ vs $C_1(3)\oplus C_r(1)$: $c=2$ vs $0$).

* **Carry defect minimal orders (§6).** $\tau(A)=m\ge1$ forces $8m-7\le\ell(A)\le8m+8$ (both endpoints attained); $\min\{|A|:\tau(A)=m\}=2^{8m-5}$, attained exactly by the two classes $Q_m=C_1(1)^{\oplus(8m-6)}\oplus C_1(3)$ and $B_m=C_3(5)\oplus E_1^{\oplus(4m-4)}$; equivalently $\tau(A)\le\lfloor(\log_2|A|+5)/8\rfloor$. Condensation $A\to A'=K^\perp/K$ is monotone, $s_{\min}(A')\le s_{\min}(A)$, $\tau(A')\le\tau(A)$, with arbitrarily large drop. First occurrence of $\tau=2$ (equivalently $s_{\min}=17$) at order $2048$, exactly for $C_1(1)^{\oplus10}\oplus C_1(3)$ and $C_3(5)\oplus E_1^{\oplus4}$; every form of order $<2048$ has $\tau\le1$, $s_{\min}\le16$.

* **Witt stratification and minimal ranks (§6).** With $W_{\mathrm{pt}}=W_{\mathrm{pt}}(2)\oplus W_{\mathrm{odd}}$ and $w=a\,u+b\,k+w_{\mathrm{odd}}$, $\operatorname{ord}(w)=\operatorname{lcm}(\operatorname{ord}_2(a,b),\operatorname{ord}_{\mathrm{odd}})$; minimal positive-definite rank $r_{\min}(w)\le10$, sharp: $8$ ($c=0$), $1$ or $9$ ($c=1$), $2$ or $10$ ($c=2$), and $c$ for $c=3,\dots,7$. Anti-isometry $\Rightarrow 2[A,q]=0\Rightarrow$ Witt order $\le2$ and $c\in\{0,4\}$; the converse fails ($(\mathbb Z/9,x^2/9)$ is chiral of order 1).

*Note (source §29 Theorem 1).* The block criterion (BC′) is a theorem modulo the §10 completeness statement: real $\iff$ twist-real ($N_q(v)=N_q(-v)$) $\iff$ all $\tau_n(q)\in\mathbb R$, because $N_{-q}=N_q$ and $(A,N_q)$ determines the isometry class. Consequently the realification theorems of §§2, 3.3, 4 become unconditional in that sense, and the remaining input is the $2$-primary classification (Kawauchi–Kojima/Miranda).

### 5.4 The value distribution $N_q$

Write $N_q(v)=|\{a\in A:q(a)=v\}|$ ($v\in\mathbb Q/\mathbb Z$) and $G(t)=\sum_{a\in A}e^{2\pi i t\,q(a)}$.

**Theorem 5.7 (completeness with group type; §10 Theorem A).** *For every finite metric group $(A,q)$, the pair $(A,N_q)$ determines the isometry class of $(A,q)$; equivalently $(A,(\theta_n)_{n\ge1})$ is a complete invariant, and $(A,(\sigma_k)_{k\ge0})$ is a complete invariant for $2$-primary groups.* Proof: $N_q$ determines $G(t)=\sum_v N_q(v)e^{2\pi i t v}$ for all $t$ (Fourier), hence every $\theta_n$; accepted theorems then give the class.

**Proof.** We use Lemma 5.8 (localization) and the report's Lemma 2.1 below.

  1. *Fourier identity.* For every finite metric group $(A,q)$ and every $t\in\mathbb Z$,
     grouping the defining sum over the fibres of $q$ gives
     $$G(t)=\sum_{a\in A}e^{2\pi i\,tq(a)}=\sum_{v\in\mathbb Q/\mathbb Z}N_q(v)\,e^{2\pi i\,tv}. \tag{5.7.1}$$
     (The sum is finite: $N_q$ has finite support.) Hence $N_q$ determines $G(t)$ for all
     $t$, in particular $\tau_n(q)=G(n)$ for all $n\ge1$; thus $N_q$ determines every
     $\theta_n$ (including the vanishing cases: $G(n)=0\Leftrightarrow\theta_n=\infty$).

  2. *Reduction to primary parts.* Let $(A,q)$ and $(A,q')$ be finite metric groups on
     the same underlying group $A$ with $N_q=N_{q'}$. (The pair $(A,N_q)$ in the
     statement means that $A$ is known and $N_q$ is known; so comparing two forms with
     the same $(A,N_q)$ means the same $A$ and the same value distribution. If only
     $A\cong A'$ is given, transport $q'$ along an isomorphism and apply the result.) By
     Lemma 5.8 applied to both forms, $N_q=N_{q'}$ determines the same local data:
     $N_{q_p}=N_{q'_p}$ for every prime $p$ (and $|A_p|=|A'_p|$, here automatic).
     Recall the orthogonal primary decomposition $A=\bigoplus_pA_p$:
     for $x_p\in A_p$, $x_\ell\in A_\ell$ ($\ell\neq p$), $b(x_p,x_\ell)$ has order
     dividing both a power of $p$ and a power of $\ell$, hence is $0$, so
     $q(x_p+x_\ell)=q(x_p)+q(x_\ell)$.

  3. *The prime $2$.* By the Fourier identity on the $2$-primary group $A_2$,
     $N_{q_2}=N_{q'_2}$ implies
     $\sigma_k(A_2,q_2)=\sigma_k(A_2,q'_2)$ for all $k\ge0$. By Theorem 3.1 of
     `.ultramath/​smxrzz8m0/​m4/​report.md` (completeness of
     $(A_2,(\sigma_k)_{k\ge0})$ for $2$-primary forms, proved there from the
     Kawauchi–Kojima/Miranda classification of non-degenerate symmetric bilinear forms on
     $A_2$ and the refinement rigidity Theorem 2.4), we get
     $(A_2,q_2)\cong(A_2,q'_2)$.

  4. *Odd primes $p$.* For every odd prime $p$, the local distribution $N_{q_p}$
     determines the isometry class of $(A_p,q_p)$ by Theorem D of
     `.ultramath/​smxs5rthl/​m5/​report.md` (lines 54–57 and its proof in §5, lines
     297–356). Strictly, the statement of Theorem D assumes the group type $A_p$ known;
     its proof recovers the multiplicities $n_k$ of the Jordan blocks $O(p,k,u)$ from the
     moduli $|G_p(p^j)|=p^{E_j}$, where
     $E_j=\frac12\sum_{k>j}(k+j)n_k+\sum_{k\le j}k\,n_k$, hence
     $T_j:=2(E_{j+1}-E_j)=\sum_{k>j}n_k$ and $n_{j+1}=T_j-T_{j+1}$ (with $T_e=0$),
     and then the determinant symbols $D_k=P_{k-1}P_{k+1}$ from the phases
     $G_p(p^j)=C_jS(1,1)^{N_j}P_j$. Since $G_p(p^j)=\sum_v N_{q_p}(v)e^{2\pi i p^jv}$
     is determined by $N_{q_p}$ alone, $N_{q_p}$ determines all $(n_k,D_k)$ and hence
     the isometry class of $(A_p,q_p)$. Therefore
     $(A_p,q_p)\cong(A_p,q'_p)$ for every odd $p$.

  5. *Assembly.* Orthogonal summation gives
     $$(A,q)\cong\bigoplus_p(A_p,q_p)\cong\bigoplus_p(A_p,q'_p)\cong(A,q').$$
     This proves that $(A,N_q)$ determines the isometry class of $(A,q)$; equivalently,
     by 1, $(A,(\theta_n)_{n\ge1})$ does (the converse implication is the report's Lemma 2.2 below).
     For $2$-primary groups, $(A,(\sigma_k)_{k\ge0})$ is a complete invariant by step 3
     (or Theorem 3.1 of `smxrzz8m0/m4`). $\square$

  *Report Lemma 2.2 (with the corrected modulus formula).* With the group type $A$
  fixed, the data $(N_q)$ and $(\theta_n)_{n\ge1}$ determine each other.
  *Proof.* $N_q\Rightarrow(\theta_n)$ is (5.7.1). Conversely, assume $A$ and
  $(\theta_n)_{n\ge1}$ are known. For $n\ge1$, write $n=\prod_p p^{j_p}\cdot u$ with
  $\gcd(u,\exp A)=1$. Then
  $G(n)=\prod_p G_p(n)$ and $G_p(n)=G_p(p^{j_p}M_p)$ where $M_p=n/p^{j_p}$ is coprime
  to $p$; since $uM_p$ is a unit modulo $\exp(A_p)$, the modulus $|G_p(n)|$ equals
  $|G_p(p^{j_p})|$ computed for a unit twist of $q_p$ (the formulas below are
  independent of the unit). If $\theta_n=\infty$, then $G(n)=0$. If $\theta_n\in\mathbb Z/8$
  is finite, then no $C_{j_p}$ block occurs in the Wall–Durfee decomposition of the
  corresponding twist of $q_p$ (block formulas), and the block Gauss sums give:

  * for odd $p$:
    $|G_p(p^j)|=\prod_{k>j}p^{(k+j)n_k/2}\prod_{k\le j}p^{kn_k}$ (from
    $|g_k(p^j,u)|=p^{(k+j)/2}$ for $j<k$ and $p^k$ for $j\ge k$,
    `smxs5rthl/m5` §5);

  * for $p=2$: $|G_2(2^j)|=\sqrt{|A_2|\,|A_2[2^j]|}$. Indeed, for each block:
    $|\tau_{2^j}(C_r(t))|=2^r$ if $j>r$ and $2^{(r+j)/2}$ if $j<r$, i.e.
    $2^{(r+\min(r,j))/2}$; $|\tau_{2^j}(E_r)|=2^{r+\min(r,j)}$ (direct
    $2$-dimensional Gauss sum); $|\tau_{2^j}(F_r)|=2^{r+\min(r,j)}$ (the binary form
    $x^2+xy+y^2$ has non-degenerate polar form modulo every $2^s$, so its Gauss sum on
    $(\mathbb Z/2^s)^2$ has modulus $2^s$, and reducing from $(\mathbb Z/2^r)^2$ to
    $(\mathbb Z/2^{r-j})^2$ multiplies by $2^{2j}$ for $j<r$; for $j\ge r$ the sum is
    $|F_r|=2^{2r}$). Multiplying over blocks gives
    $\sqrt{|A_2|\,|A_2[2^j]|}$ in the non-vanishing case.

  Thus $|G(n)|$ is determined by $A$ and $n$ in the finite case (and is $0$ in the
  infinite case), and
  $G(n)=|G(n)|e^{2\pi i\theta_n/8}$ if $\theta_n\neq\infty$, $G(n)=0$ otherwise.
  Finally Fourier inversion on $\mathbb Z/M$ (with $M=2\exp A$, a multiple of the
  exponents of all values of $q$) recovers
  $N_q(v)=\frac1M\sum_{t=0}^{M-1}G(t)e^{-2\pi i tv}$. $\square$

**Lemma 5.8 (localization; §10).** *$N_q$ alone determines $|A|$, the primes dividing $|A|$, each $|A_p|$ and each local distribution $N_{q_p}$.* If $D$ is the l.c.m. of the denominators of the support of $N_q$ and $m_p$ is its $p$-part, then for $t_p=D/m_p$ one has $G(t_p)=(|A|/|A_p|)G_p(t_p)$ and $|G_p(t_p)|=\sqrt{|A_p|}$ (Milgram), so $|A_p|=(|A|/|G(t_p)|)^2$; CRT isolation and Fourier inversion give $N_{q_p}$.

**Proof.** Let $(A,q)$ be a finite metric group and $N_q(v)=|\{a\in A:q(a)=v\}|$ its
  value distribution. Write $A=\bigoplus_pA_p$, $q_p=q|_{A_p}$, so
  $q(a)=\sum_pq_p(a_p)$ for $a=\sum_pa_p$ and $G(t)=\prod_pG_p(t)$ with
  $G_p(t)=\sum_{a\in A_p}e^{2\pi i\,tq_p(a)}$.

  1. *Order.* $|A|=\sum_vN_q(v)=G(0)$ is determined by $N_q$.

  2. *Denominators and local value sets.* Let $D$ be the least common multiple of the
     denominators of the elements $v\in\mathbb Q/\mathbb Z$ with $N_q(v)\neq0$. Then
     $q(A)\subseteq\frac1D\mathbb Z/\mathbb Z$. Write $D=\prod_pm_p$ with $m_p$ the
     $p$-part of $D$ (a power of $p$, possibly $1$). For $a=\sum_pa_p$ the $p$-primary
     component of $q(a)$ in $\mathbb Q/\mathbb Z$ is $q_p(a_p)\bmod\mathbb Z$, hence
     $q_p(A_p)\subseteq\frac1{m_p}\mathbb Z/\mathbb Z$. The primes dividing $|A|$ are
     exactly those with $m_p>1$: if $m_p>1$ some value of $q$ has denominator divisible
     by $p$, so $q_p\neq0$ and $A_p\neq0$; conversely if $A_p\neq0$ the restriction
     $b|_{A_p}$ is non-degenerate (for $x\in A_p$, $b(x,A_\ell)=0$ for $\ell\neq p$ by
     the order argument, so $b(x,A_p)=0\Rightarrow x\in A^\perp=0$), so $q_p$ assumes a
     nonzero value, whose denominator is a positive power of $p$, forcing $m_p>1$.

  3. *Isolating $|A_p|$.* Fix a prime $p$ with $m_p>1$ and put
     $t_p:=D/m_p=\prod_{p'\neq p}m_{p'}$. Then $p\nmid t_p$; since $q_p(A_p)\subseteq\frac1{m_p}\mathbb Z/\mathbb Z$ and $b_p$ is non-degenerate, $A_p$ embeds in $\operatorname{Hom}(A_p,\frac1{m_p}\mathbb Z/\mathbb Z)$, so $\exp(A_p)\mid m_p$ and $t_p$ is coprime to $\exp(A_p)$ and $t_p\equiv0\pmod{m_{p'}}$ for every
     $p'\neq p$. For $p'\neq p$, $t_pq_{p'}$ takes values in
     $\frac{t_p}{m_{p'}}\mathbb Z/\mathbb Z\subseteq\mathbb Z/\mathbb Z$, so
     $G_{p'}(t_p)=|A_{p'}|$. Therefore
     $$G(t_p)=\Bigl(\prod_{p'\neq p}|A_{p'}|\Bigr)G_p(t_p)=\frac{|A|}{|A_p|}\,G_p(t_p). \tag{5.8.1}$$
     Since $t_p$ is coprime to $\exp(A_p)$, the form $t_pq_p$ is non-degenerate on
     $A_p$ (its polar form is $t_pb_p$), so Milgram's formula (Theorem C1) gives
     $|G_p(t_p)|=\sqrt{|A_p|}$. By (5.8.1),
     $$|G(t_p)|=\frac{|A|}{\sqrt{|A_p|}},\qquad
       |A_p|=\Bigl(\frac{|A|}{|G(t_p)|}\Bigr)^2. \tag{5.8.2}$$
     The right-hand side is determined by $N_q$, because $|A|=\sum_vN_q(v)$ and
     $G(t_p)=\sum_vN_q(v)e^{2\pi i t_pv}$ by (5.7.1).

  4. *Recovering $G_p(s)$.* Fix $s$ modulo $m_p$. By the Chinese remainder theorem
     choose $t\in\mathbb Z$ with $t\equiv s\pmod{m_p}$ and $t\equiv0\pmod{m_{p'}}$ for
     all $p'\neq p$. Then $G_{p'}(t)=|A_{p'}|$ for $p'\neq p$, so
     $$G(t)=G_p(s)\prod_{p'\neq p}|A_{p'}|=G_p(s)\,\frac{|A|}{|A_p|}.$$
     Since $G(t)$ is determined by $N_q$ and $|A|/|A_p|$ is known by (5.8.2), every
     $G_p(s)$ is determined.

  5. *Fourier inversion.* On the finite cyclic group $\frac1{m_p}\mathbb Z/\mathbb Z$
     (generated by $1/m_p$), orthogonality of characters gives, for
     $v=\frac{k}{m_p}$,
     $$N_{q_p}(v)=\frac1{m_p}\sum_{s=0}^{m_p-1}G_p(s)\,e^{-2\pi i\,s v},$$
     so $N_{q_p}$ is determined by $N_q$. $\square$

**Theorem 5.9 (sharp failure of $N_q$ alone; §10 Theorem B).** *$N_q$ alone determines the isometry class of $(A,q)$ iff $32\nmid|A|$. The smallest collision is at order $32$: $X=C_1(1)\oplus E_2$ (group $\mathbb Z/2\times(\mathbb Z/4)^2$) and $Y=C_1(1)\oplus E_1^{\oplus2}$ (group $(\mathbb Z/2)^5$) are not isometric, both with $N_q(0)=10$, $N_q(\tfrac14)=10$, $N_q(\tfrac12)=6$, $N_q(\tfrac34)=6$. Adding $C_1(1)^{\oplus(e-5)}$ gives equal-distribution non-isometric pairs at order $2^e$ for every $e\ge5$, and adding any fixed odd-primary form gives every order divisible by $32$.* Conversely $32\nmid|A|$ implies $|A_2|\le16$: the $54$ $2$-primary classes of orders $1,2,4,8,16$ have pairwise distinct $N_q$; at order $32$ there are $48$ classes and $46$ distributions, with collisions $C_1(1)\oplus E_2\cong C_1(1)\oplus F_2\sim C_1(1)\oplus E_1^{\oplus2}$ and $C_1(3)\oplus E_2\cong C_1(3)\oplus F_2\sim C_1(3)\oplus E_1^{\oplus2}$; odd $p$-primary forms are separated by $N_q$ for all orders, and localization lifts.

**Proof.** Recall $N_q(v)=|\{a\in A:q(a)=v\}|$ on $\mathbb Q/\mathbb Z$.

  **Part I: failure at every order divisible by $32$.**
  Let $C=C_1(1)=(\mathbb Z/2,x^2/4)$, $E_1=((\mathbb Z/2)^2,xy/2)$,
  $E_2=((\mathbb Z/4)^2,xy/4)$. Direct computations:

  * $q_C$ takes $0$ once and $\frac14$ once.

  * $q_{E_1}$ takes $0$ on $(0,0),(1,0),(0,1)$ and $\frac12$ on $(1,1)$, so
    $N_{E_1}=(\frac12:1,\,0:3)$. Convolving,
    $N_{E_1^{\oplus2}}(0)=3\cdot3+1\cdot1=10$,
    $N_{E_1^{\oplus2}}(\frac12)=2\cdot3\cdot1=6$.

  * On $E_2$, among the $16$ pairs $(x,y)\bmod4$: $xy\equiv0$ occurs $8$ times
    ($x=0$ or $y=0$: $4+4-1=7$ plus $(2,2)$: total $8$), $xy\equiv1$ twice
    ($(1,1),(3,3)$), $xy\equiv2$ four times ($(2,1),(2,3),(1,2),(3,2)$), $xy\equiv3$
    twice ($(1,3),(3,1)$); hence
    $N_{E_2}=(0:8,\ \frac14:2,\ \frac12:4,\ \frac34:2)$.

  Set $X=C\oplus E_2$ and $Y=C\oplus E_1^{\oplus2}$. Convolution with
  $N_C=(0:1,\frac14:1)$ gives in both cases
  $$N(0)=10,\qquad N(\tfrac14)=10,\qquad N(\tfrac12)=6,\qquad N(\tfrac34)=6. \tag{5.9.1}$$
  Explicitly, for $X$: $N_X(0)=N_{E_2}(0)+N_{E_2}(\frac34)=8+2=10$,
  $N_X(\frac14)=N_{E_2}(\frac14)+N_{E_2}(0)=10$,
  $N_X(\frac12)=N_{E_2}(\frac12)+N_{E_2}(\frac14)=6$,
  $N_X(\frac34)=N_{E_2}(\frac34)+N_{E_2}(\frac12)=6$; for $Y$: convolution of
  $(0:1,\frac14:1)$ with $(0:10,\frac12:6)$ gives $(0:10,\frac14:10,\frac12:6,\frac34:6)$.
  The underlying groups are $\mathbb Z/2\times(\mathbb Z/4)^2$ for $X$ and
  $(\mathbb Z/2)^5$ for $Y$: they are not isomorphic (exponents $4$ and $2$), so $X$
  and $Y$ are not isometric. This is the order-$32$ collision.

  For $e\ge5$ put $C_e=C_1(1)^{\oplus(e-5)}$ and
  $X_e=C\oplus E_2\oplus C_e$, $Y_e=C\oplus E_1^{\oplus2}\oplus C_e$. Convolution
  preserves equality of value distributions, so $N_{X_e}=N_{Y_e}$; the groups are
  $(\mathbb Z/4)^2\times(\mathbb Z/2)^{e-4}$ (for $e=5$: $(\mathbb Z/4)^2\times\mathbb Z/2$)
  and $(\mathbb Z/2)^e$, which are non-isomorphic (exponent $4$ versus $2$). Let $B$ be any fixed **odd-primary** form
  of order $m$ (e.g. a direct sum of cyclic odd-order blocks). Orthogonal sum with $B$
  convolves the value distributions and multiplies the underlying groups by the odd
  group $B$, so $X_e\oplus B$ and $Y_e\oplus B$ have equal $N_q$, order $2^e\cdot m$,
  and non-isomorphic underlying groups (their $2$-primary parts are the non-isomorphic
  groups $X_e$, $Y_e$ above, and primary decomposition is unique). Every order
  divisible by $32$ is $2^e m$ with $e\ge5$, $m$ odd, so this gives a collision at
  every such order. (Uniqueness of primary decomposition and of invariant factors shows the
  groups stay non-isomorphic: their $2$-primary parts are the non-isomorphic groups
  above.)

  **Part II: completeness when $32\nmid|A|$.**
  Suppose $(A,q)$ and $(A',q')$ are finite metric groups with $N_q=N_{q'}$. By
  Lemma 5.8, the common distribution determines $|A|=|A'|$, the set of primes dividing
  the order, each $|A_p|=|A'_p|$, and each local distribution
  $N_{q_p}=N_{q'_p}$.

  * *Odd $p$.* By Theorem D of `.ultramath/​smxs5rthl/​m5/​report.md` and its proof
    (recalled in the proof of Theorem 5.7 above), $N_{q_p}$ alone determines the
    isometry class of $(A_p,q_p)$; hence $(A_p,q_p)\cong(A'_p,q'_p)$ for every odd $p$.

  * *$p=2$.* The hypothesis $32\nmid|A|$ means $v_2(|A|)\le4$, so $|A_2|\le16$. The
    $2$-primary isometry classes of orders $1,2,4,8,16$ number
    $1+2+9+12+30=54$ (Wall–Durfee census). The finite certificate
    `nq_minimal.py` enumerates all Wall–Durfee block multisets of total exponent
    $e\le4$ (orders $1,2,4,8,16$), computes their exact value distributions, and checks
    that the numbers of distinct $N_q$ are $1,2,9,12,30$ respectively, i.e. the $54$
    classes have pairwise distinct value distributions. Hence $N_{q_2}=N_{q'_2}$ forces
    $(A_2,q_2)\cong(A'_2,q'_2)$.

  * *Assembly.* Orthogonal summation over all primes gives
    $(A,q)\cong\bigoplus_p(A_p,q_p)\cong\bigoplus_p(A'_p,q'_p)\cong(A',q')$.

  Combining Parts I and II: $N_q$ alone determines the isometry class iff
  $32\nmid|A|$, and the minimal failure order is $32$ (no failure below $32$ by
  Part II, failure at $32$ by Part I).

  **Part III: the order-$32$ census (supplementary statement).**
  `nq_minimal.py` enumerates all isometry classes of order $32$ (the $2$-primary
  Wall–Durfee block multisets of total exponent $5$, deduplicated by
  (group type, $N_q$), which gives the known $48$ classes) and finds $46$ distinct
  value distributions; the two collisions are
  $$\{C_1(1)\oplus E_2,\ C_1(1)\oplus F_2\}\sim C_1(1)\oplus E_1^{\oplus2},
  \qquad
  \{C_1(3)\oplus E_2,\ C_1(3)\oplus F_2\}\sim C_1(3)\oplus E_1^{\oplus2},$$
  with distributions $(10,10,6,6)$ and $(10,6,6,10)$ respectively (values
  $0,\frac14,\frac12,\frac34$). Here $N_q$ separates $E_2$ from $F_2$, but not $C_1(1)\oplus E_2$ from $C_1(1)\oplus E_1^{\oplus2}$; this is also the failure of Witt
  cancellation for $2$-primary metric groups. My direct check
  (`.ultramath/​smxttenm9/​m3/​.scratch/​check_​b7.py`) confirms all the distributions in
  (5.9.1) and in this paragraph. $\square$

**Theorem 5.10 (carry-defect census at orders $2^{12},\dots,2^{16}$; §10 Theorem C).** For all $2$-primary classes of orders $4096,\dots,65536$:

| $e$ | $|A|=2^e$ | classes | $\tau=0$ | $\tau=1$ | $\tau=2$ | $\#\{\varepsilon^+_\ell=0\}$ | $\max s_{\min}$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 12 | 4096 | 1703 | 851 | 845 | 7 | 412 | 20 |
| 13 | 8192 | 2460 | 1176 | 1270 | 14 | 546 | 19 |
| 14 | 16384 | 3847 | 1699 | 2110 | 38 | 911 | 21 |
| 15 | 32768 | 5474 | 2310 | 3096 | 68 | 1220 | 21 |
| 16 | 65536 | 8274 | 3234 | 4887 | 153 | 1934 | 22 |

Throughout this range $\tau\in\{0,1,2\}$ and $\max s_{\min}=22$, consistent with $\min\{|A|:\tau(A)=3\}=2^{19}$. The column $\#\{\varepsilon^+_\ell=0\}$ counts all classes with the boundary bit $\varepsilon^+_{\ell(A)}(A)$ equal to $0$ (no congruence restriction); the subclass with $\ell\equiv c\pmod8$ — the one that forces $s_{\min}=\ell+8$ and $\tau\ge1$ at the boundary — has counts $112,133,242,299,502$ for $e=12,\dots,16$, and $22,49,56$ at orders $512,1024,2048$ (the convention of the earlier numbers). *(Earlier distributions: $\tau=0^{252}1^{164}$ at $512$, $0^{401}1^{314}$ at $1024$, $0^{564}1^{480}2^2$ at $2048$; restricted boundary failures $22,49,56$; maximal $s_{\min}$ $15,16,17$.)*

**Proof (exact certificate).** The statement is a finite census over the
  $2$-primary isometry classes of orders $2^e$, $e=12,\dots,16$, computed by
  `.ultramath/​smxttenm9/​m3/​.scratch/​census_​tau.py` (copy of
  `.ultramath/​smxshs6e8/​m4/​scripts/​census_​tau.py`; dependencies `qflib.py` and
  `tau_lib.py` from `.ultramath/​smxs5rthl/​m5/​`). Exact steps:

  1. *Enumeration.* For each $e\in\{12,13,14,15,16\}$, enumerate all finite multisets of
     Wall–Durfee blocks $C_r(t),E_r,F_r$ of total exponent $e$ (i.e. product of orders
     $2^e$), via `qflib.blocks_​options_​2(e)` and `qflib.gen_​block_​multisets(e,opts)`.
     The numbers of block multisets are $18258,33212,60482,106880,188340$ (as in
     `smxs5rthl/m5` §6).

  2. *Bucketing into isometry classes.* For each multiset compute (a) the group type
     (the sorted tuple of cyclic moduli, $C_r$ contributing $2^r$ and $E_r,F_r$ each
     contributing $2^r$ twice), and (b) the exact value distribution $N_q$ on
     $\frac1{2^{e+1}}\mathbb Z/\mathbb Z$ by convolving exact per-block integer
     histograms (representing $q(a)$ by an integer modulo $2^{e+1}$). Key the buckets
     by (group type, $N_q$). The script asserts that the numbers of buckets are
     $1703,2460,3847,5474,8274$, which equal the exact class counts of
     `smxs5rthl/m5` Theorem E. By Theorem E the (group type, $N_q$) buckets are exactly
     the isometry classes at these orders (the rule-closure certificate there produces
     an isometry inside each bucket; distinct buckets are non-isometric because the
     data differ).

  3. *Invariants.* For each bucket (class) the script computes, from a representative
     block multiset (and verifies constancy of $\tau$ over all multisets in the
     bucket):

     * $c=c(A,q)\in\mathbb Z/8$ from the block formulas, and
       $\ell=\ell(A)=\max_p\ell_p(A_p)$ (the length: number of cyclic summands of the
       $p$-primary part);

     * the boundary bit $\varepsilon^+_\ell(A)\in\{0,1\}$, the conjunction of
       Nikulin's determinant conditions at rank $\ell$ (synthesis §13.1): for every odd
       prime $p$ with $\ell_p(A_p)=\ell$,
       $\chi_p(|A_{p'}|)=\chi_p(\prod_{O(p,k,u)}2u)$; and, if $\ell_2(A_2)=\ell$ and
       there is no $C_1$ block, $|A_{2'}|\equiv\pm U_2(A)\pmod8$ with
       $U_2(A)=\prod_{C_r(t),\,r\ge2}t\cdot(-1)^{\#E}\cdot3^{\#F}\pmod8$;

     * $s_{\min}(A)$ via Nikulin's exact formula (synthesis §13.1): with
       $\delta=(c-\ell)\bmod8\in\{0,\dots,7\}$,
       $s_{\min}=\ell+\delta$ if $\delta\neq0$, and
       $s_{\min}=\ell$ if $\delta=0$ and $\varepsilon^+_\ell(A)=1$, else
       $s_{\min}=\ell+8$; together with the closed carry-defect formula
       $$\tau(A)=\frac{s_{\min}(A)-\hat c(c(A))}{8}
       =\Big\lfloor\frac{\ell}{8}\Big\rfloor+\mathbf 1_{\{b>c\}}-\mathbf 1_{\{c=0\}}
       +\mathbf 1_{\{b=c,\ \varepsilon^+_\ell(A)=0\}},$$
       where $\ell=8a+b$ with $0\le b\le7$, $\hat c(0)=8$, $\hat c(c)=c$
       ($1\le c\le7$); the script asserts that the two computations of $\tau$ agree
       (`tau_​lib.tau_​qs_​relation`). (The closed formula is consistent with $\tau=\lfloor(s_{\min}-1)/8\rfloor$ for $A\neq0$.)

  4. *Tallies.* The script tallies the numbers of classes with $\tau=0,1,2$; the number
     of classes with $\varepsilon^+_\ell(A)=0$ (the column “boundary failures” of the
     report); $\max s_{\min}$; and stores the full $s_{\min}$ distribution in
     `census_​tau_​12_​16.json`. My re-run reproduced the JSON byte-for-byte.

  **Output (reproduced).**

  | $e$ | $|A|=2^e$ | classes | $\tau=0$ | $\tau=1$ | $\tau=2$ | boundary failures | $\max s_{\min}$ |
  |---:|---:|---:|---:|---:|---:|---:|---:|
  | 12 | 4096 | 1703 | 851 | 845 | 7 | 412 | 20 |
  | 13 | 8192 | 2460 | 1176 | 1270 | 14 | 546 | 19 |
  | 14 | 16384 | 3847 | 1699 | 2110 | 38 | 911 | 21 |
  | 15 | 32768 | 5474 | 2310 | 3096 | 68 | 1220 | 21 |
  | 16 | 65536 | 8274 | 3234 | 4887 | 153 | 1934 | 22 |

  *Consistency checks.* All class counts equal `smxs5rthl/m5` Theorem E. Throughout the
  range $\tau\le2$: indeed $\min\{|A|:\tau(A)=3\}=2^{8\cdot3-5}=2^{19}=524288$ by
  `smxs5rthl/m5` Theorem A (attained by
  $Q_3=C_1(1)^{\oplus18}\oplus C_1(3)$ and $C_3(5)\oplus E_1^{\oplus8}$), and
  $2^e<2^{19}$ for $e\le16$. Since $s_{\min}=\hat c(c)+8\tau\le8+16=24$, the observed
  maximum $22$ is consistent.

  *Earlier orders (quoted in the paper's parenthetical).* From
  `.ultramath/​smxrzz8m0/​m6/​report.md` Theorem 4: at orders $512,1024,2048$
  ($e=9,10,11$, classes $416,715,1046$) the $\tau$-distributions are
  $0^{252}1^{164}$, $0^{401}1^{314}$, $0^{564}1^{480}2^2$; the maximal $s_{\min}$ are
  $15,16,17$; and the “boundary failures” quoted there are $22,49,56$. My independent
  enumeration (`.scratch/​census_​small.py`) reproduces these distributions and maximal
  $s_{\min}$ exactly. $\square$

## 6. Splitting the Aut-lift for $pU\oplus U^k$ and the minimal definite rank

### 6.1 Splitting sets for $L_{p,k}=pU\oplus U^k$

Let $L_{p,k}=pU\oplus U^k$ (rank $2k+2$, signature $(k+1,k+1)$, $\det=(-1)^{k+1}p^2$), with discriminant form $H_p=((\mathbb Z/p)^2,xy/p)$, $|\operatorname{Aut}(H_p)|=2(p-1)$ (odd $p$); $\pi_{p,k}$ is surjective by Nikulin's rank bound. Put
$$S_k=\{p\ \text{prime}:\ L_{p,k}\ \text{splits}\}.$$

**Theorem 6.1 (torsion bound; §13 Theorem A).** *$p\in S_k\Rightarrow \varphi(p-1)\le 2k+2$. More precisely, for $p\ge3$ a section gives an isometry $x\in O(k+1,k+1;\mathbb Z)$ (preserving the unimodular overlattice $U^{k+1}$) of order $p-1$ with $\Phi_{p-1}\mid\chi_x$; hence $S_k$ is finite.*

**Proof.** Let $p\in S_k$ and let $s:\operatorname{Aut}(H_p)\to O(L_{p,k})$ be a section of $\pi_{p,k}:O(L_{p,k})\to\operatorname{Aut}(H_p)$ (surjectivity holds by Nikulin's rank bound: $\operatorname{rank}L_{p,k}=2k+2\ge \ell(H_p)+2=4$, Nikulin 1979, Thm. 1.14.2/Cor. 1.13.4). Write $U^{k+1}=U\oplus U^k\supset pU\oplus U^k=L_{p,k}$: in a basis $e,f$ of $U$ with $e^2=f^2=0$, $(e,f)=1$, the sublattice $pU=\mathbb Z(pe)\oplus\mathbb Z f\subset U$ has index $p$, so $U^{k+1}$ is an even unimodular overlattice of $L_{p,k}$ of signature $(k+1,k+1)$ and $[U^{k+1}:L_{p,k}]=p$. Its image $U^{k+1}/L_{p,k}\le A_{L_{p,k}}=H_p$ is a maximal isotropic subgroup (one of the two coordinate axes of $H_p=((\mathbb Z/p)^2,xy/p)$).

  An isometry $g\in O(L_{p,k})$ extends to $L_{p,k}^\vee$ and sends an overlattice $\pi^{-1}(K')$ to $\pi^{-1}(\pi(g)K')$; hence $g$ preserves $U^{k+1}$ if and only if $\pi_{p,k}(g)$ preserves the axis $U^{k+1}/L_{p,k}$. For odd $p$,
  $$\operatorname{Aut}(H_p)=\{\operatorname{diag}(u,u^{-1}),\ S\operatorname{diag}(u,u^{-1}):u\in\mathbb F_p^\times\}\cong D_{2(p-1)},\qquad S=\begin{pmatrix}0&1\\1&0\end{pmatrix},$$
  and $t=\operatorname{diag}(\lambda,\lambda^{-1})$ with $\lambda$ a primitive $(p-1)$-st root of unity preserves both coordinate axes. Therefore, for $p\ge3$, $x:=s(t)$ lies in $O(U^{k+1})=O(k+1,k+1;\mathbb Z)$.

  The section $s$ is injective, so $x$ has order $p-1$ in $\mathrm{GL}_{2k+2}(\mathbb Z)$. Since $x^{p-1}=1$, the characteristic polynomial $\chi_x$ (monic, degree $2k+2$) is a product of cyclotomic polynomials $\Phi_d$ with $d\mid p-1$; the lcm of the $d$ with nonzero exponent equals the order of $x$, namely $p-1$. Hence $\Phi_{p-1}\mid\chi_x$ and
  $$\varphi(p-1)\le\deg\chi_x=2k+2 .$$
  Since $\varphi(m)\to\infty$, only finitely many $m=p-1$ satisfy this, so $S_k$ is finite.

**Lemma 6.2 (signature refinement; §13 Lemma 2).** *If $x\in O(r_+,r_-;\mathbb R)$ has finite order with characteristic polynomial $\prod_d\Phi_d^{e_d}$, then, with $c=e_1+e_2$ and $n=(r-c)/2$ (where $r=r_++r_-$), one has $(r_+,r_-)=(2a+u,\,2(n-a)+c-u)$ for some $0\le a\le n$ and $0\le u\le c$. In particular $\chi_x=\Phi_m$ ($m\ge3$) forces $r_+,r_-$ even.*

**Proof.** Let $V=\mathbb R^{r_++r_-}$ with an $x$-invariant non-degenerate symmetric form and $x\in O(r_+,r_-;\mathbb R)$ of finite order, $\chi_x=\prod_d\Phi_d^{e_d}$. Since $\operatorname{char}\mathbb R=0$, $x$ is semisimple and $V=\bigoplus_{d:e_d>0}V_d$ with $V_d=\ker\Phi_d(x)$ and $\dim V_d=\varphi(d)e_d$; the projections onto the $V_d$ are polynomials in $x$ (Bézout: $1=\sum_d p_d(t)\Phi_d(t)$ and $\Phi_d(x)$ acts as $0$ on $V_d$), hence the $V_d$ are pairwise orthogonal for every $x$-invariant symmetric form.

  For $d\ge3$, $\Phi_d$ has no real roots, so $V_d$ is a sum of $\varphi(d)/2$ copies of the $2$-dimensional irreducible real representation $W$ of $\langle x\rangle$: $x|_W$ is a rotation $R_\theta$ with $\theta\notin\{0,\pi\}$. The centraliser of $R_\theta$ in $M_2(\mathbb R)$ is $\{aI+bJ\}\cong\mathbb C$ ($J$ the rotation by $\pi/2$, $J^{\mathsf T}=-J$); a symmetric invariant form is $aI+bJ$ with $b=0$, hence is a nonzero multiple of $I$ and is definite. Thus each such plane contributes $(2,0)$ or $(0,2)$ to the signature, i.e. $(2a,2b)$ with $a+b=\sum_{d\ge3}\frac{\varphi(d)}2e_d$ over the whole $V$.

  For $d=1$ (resp. $d=2$), $x$ acts as $+1$ (resp. $-1$) on $V_1$ (resp. $V_2$), imposing no restriction on the non-degenerate symmetric form there: $V_1$ contributes $(u_1,e_1-u_1)$ and $V_2$ contributes $(u_2,e_2-u_2)$ with $0\le u_i\le e_i$. With $c=e_1+e_2$, $u=u_1+u_2$ and $n=(r-c)/2$ one obtains the general signature
  $$(r_+,r_-)=\bigl(2a+u,\ 2(n-a)+c-u\bigr),\qquad 0\le a\le n,\quad 0\le u\le c .$$
  In particular, if $\chi_x=\Phi_m$ with $m\ge3$, then $e_1=e_2=0$, so $c=u=0$ and $(r_+,r_-)=(2a,2(n-a))$ with both entries even.

**Theorem 6.3 (the sets; §13 Theorems B–D, §21 Theorem A).**
$$S_1=\{2,3,5,7,13\},\qquad S_2=\{2,3,5,7,11,13\},$$
$$S_3=\{2,3,5,7,11,13,19,31\},\qquad S_4=\{2,3,5,7,11,13,17,19,31\},$$
$$S_5=S_6=\{2,3,5,7,11,13,17,19,23,29,31,37,43\},$$
$$S_7=S_8=\{2,3,5,7,11,13,17,19,23,29,31,37,41,43,61\},$$
$$S_9=S_{10}=\{2,3,5,7,11,13,17,19,23,29,31,37,41,43,61,67\}.$$
By $S_k\subseteq S_{k+1}$ and the candidate lists (torsion bound plus signature compatibility), these are exactly the allowed primes for $k=5,6,7,8$. **Correction (source §30):** $67\in S_9$ — the earlier exclusion was a low-precision sign artefact — so $S_9=S_{10}=C_9=\{2,3,5,7,11,13,17,19,23,29,31,37,41,43,61,67\}$. New at $k=5$: $23,29,37,43\in S_5$; at $k=7$: $41,61\in S_7$. Splitting is not downward closed: $11U\oplus U$ is non-split while $11U\oplus U^2$ splits. New infinite families of surjective non-split lattices inside (K): $pU\oplus U^2$ ($p\ge19$), $pU\oplus U^3$ ($p=17$ or $p\ge37$), $pU\oplus U^4$ ($p=23$ or $p\ge37$). Further (source §30): twelve explicit certificates for $(p,k)=(67,9)$, $(53,11),(71,11),(73,11),(79,11)$, $(97,15),(103,15)$, $(109,17),(127,17)$, $(89,19),(101,19),(151,19)$ give $C_{11}\setminus\{47\}\subseteq S_{11},S_{12},S_{13}$, $C_{11}\setminus\{47\}\cup\{97,103\}\subseteq S_{15},S_{16}$, $\cup\{109,127\}\subseteq S_{17},S_{18}$, $C_{19}^{\ne47,59,83}\subseteq S_{19}\subseteq C_{19}$, with $C_{11}=C_9\cup\{47,53,71,73,79\}$, $C_{13}=C_{11}\cup\{59\}$, $C_{15}=C_{13}\cup\{97,103\}$, $C_{17}=C_{15}\cup\{109,127\}$, $C_{19}=C_{17}\cup\{83,89,101,151\}$. Also $59\notin S_{13}$ (all eight ideal classes of $\mathbb Q(\zeta_{58})$ obstruct); unresolved below $k=19$: $47$ (from $k=11$), $59$ (from $k=14$), $83$ at $k=19$.

**Proof.** **(a) Elementary reductions.** *Monotonicity:* $S_k\subseteq S_{k+1}$, because a section $s$ of $L_{p,k}$ gives the section $g\mapsto s(g)\oplus\mathrm{id}_U$ of $L_{p,k+1}=L_{p,k}\oplus U$. *Prime $2$:* $2U$ splits (accepted rank-$2$ theorem `thm:ppu`), and extending by $\mathrm{id}_{U^k}$ gives $2\in S_k$ for all $k\ge1$ (as $L_{2,k}=2U\oplus U^k$). *Upper bound:* Theorem 6.1 and Lemma 6.2 give $S_k\subseteq C_k$, where $C_k$ is the finite set of primes $p$ for which some finite-order $x\in O(k+1,k+1;\mathbb Z)$ of order $p-1$ with $\Phi_{p-1}\mid\chi_x$ exists. Computing $C_k$ (`torsion_​candidates.py`; independently recomputed in `candidates_check.py`) gives
  $$\begin{aligned}
  C_9=C_{10}&=\{2,3,5,7,11,13,17,19,23,29,31,37,41,43,61,67\},\\
  C_{11}=C_{12}&=C_9\cup\{47,53,71,73,79\},\\
  C_{13}=C_{14}&=C_{11}\cup\{59\},\\
  C_{15}=C_{16}&=C_{13}\cup\{97,103\},\\
  C_{17}=C_{18}&=C_{15}\cup\{109,127\},\\
  C_{19}=C_{20}&=C_{17}\cup\{83,89,101,151\},
  \end{aligned}$$
  and for $k\le4$: $C_1=C_2=\{2,3,5,7,11,13\}$, $C_3=C_4=\{2,3,5,7,11,13,17,19,31\}$; $C_5=C_6=\{2,3,5,7,11,13,17,19,23,29,31,37,43\}$; and $C_7=C_8=\{2,3,5,7,11,13,17,19,23,29,31,37,41,$
  $43,61\}$.

  **(b) Splitting certificates.** A certificate for $(p,k)$ is a triple of integer matrices $(Q,M_x,M_y)$ with $Q$ symmetric even of size $d=2k+2$ and signature $(k+1,k+1)$, $\det Q=(-1)^{k+1}p^2$, $\operatorname{SNF}(Q)=(1^{d-2},p,p)$, a nonzero isotropic element of order $p$ in $A_L$ (so $A_L\cong H_p$), $M_x^{\mathsf T}QM_x=Q$, $M_y^{\mathsf T}QM_y=Q$, $M_y^2=I$, $M_yM_xM_y=M_x^{-1}$, $\operatorname{ord}(M_x)=p-1$, and quotient matrices $N_x,N_y$ on $A_L\cong H_p$ with $\langle N_x,N_y\rangle\cong D_{2(p-1)}$. By Nikulin's uniqueness theorem (even indefinite lattices of rank $\ge\ell(A_L)+2=4$ are determined by rank, signature and discriminant form; here rank $2k+2\ge4$), $L\cong pU\oplus U^k$. Since $M_yM_xM_y=M_x^{-1}$, $M_y^2=I$ and $\operatorname{ord}(M_x)=p-1>2$, one has $\langle M_x,M_y\rangle\cong D_{2(p-1)}$; its image on $A_L$ is $\langle N_x,N_y\rangle$ of order $2(p-1)=|\operatorname{Aut}(H_p)|$ (this is checked on the natural action of $M_x,M_y$ on $A_L=L^\vee/L$), so $\pi$ maps $\langle M_x,M_y\rangle$ isomorphically onto $\operatorname{Aut}(H_p)$ and the inverse is a section; hence $p\in S_k$.

  Certificates exist for the following $19$ pairs $(p,k)$, and **all $19$ were verified independently** by `verify_certs.sage` (all exact): $(23,5),(29,5),(37,5),(43,5),(43,6),(41,7),(61,7)$ in `.ultramath/​smxt17dko/​m1/​certs/​` (from the cyclotomic criterion Theorem 6.4 for $p=29,37,43,41,61$ and from a search for $(23,5),(43,6)$), and $(67,9),(53,11),(71,11),(73,11),(79,11),(97,15),(103,15),(109,17),(127,17),(89,19),(101,19),(151,19)$ in `.ultramath/​smxtlhid8/​m5/​cert_​m*_​p*_​k*.json`. Together with (a) and monotonicity this gives:

  - $k=5$: $S_4\subseteq S_5\subseteq C_5$ and $C_5\setminus S_4=\{23,29,37,43\}\subseteq S_5$ by certificates, so $S_5=C_5$; hence $S_6=C_6=C_5=S_5$ by monotonicity ($C_6=C_5$).

  - $k=7$: $S_6\subseteq S_7\subseteq C_7$, $C_7\setminus S_6=\{41,61\}$ certified, so $S_7=C_7$ and $S_8=C_8=C_7=S_7$.

  - $k=9,10$: $S_8\subseteq S_9\subseteq C_9$, $C_9\setminus S_8=\{67\}$ certified (`cert_m66_p67_k9.json`, verified), so $S_9=C_9$; then $S_{10}=C_{10}=C_9=S_9$.

  - $k=11,\dots,19$: using monotonicity and the certificates at $k=11$ ($53,71,73,79$), $k=15$ ($97,103$), $k=17$ ($109,127$) and $k=19$ ($89,101,151$), one obtains the bounds displayed in the statement:
    $$\begin{aligned}
    C_{11}\setminus\{47\}&\subseteq S_{11},S_{12},S_{13}\subseteq C_{11},\\
    C_{11}\setminus\{47\}\cup\{97,103\}&\subseteq S_{15},S_{16}\subseteq C_{15},\\
    C_{11}\setminus\{47\}\cup\{97,103,109,127\}&\subseteq S_{17},S_{18}\subseteq C_{17},\\
    C_{19}^{\ne47,59,83}&\subseteq S_{19}\subseteq C_{19}.
    \end{aligned}$$
    (At $k=11$: $C_{11}\setminus\{47\}=C_9\cup\{53,71,73,79\}\subseteq S_9\cup\{\text{certificates}\}\subseteq S_{11}$. At $k=13$ one additionally has $59\notin S_{13}$ by (c), so $S_{13}\subseteq C_{11}$.)

  **(c) Non-splitting obstructions.**

  - *$k=1$:* the accepted rank-$4$ results give $S_1=\{2,3,5,7,13\}$; the only remaining candidate is $11$, excluded by the group-theoretic obstruction of `smxrzz8m0` m5 ($p-1\mid24$ is necessary for a section at $k=1$; $10\nmid24$). (Accepted input, not reproved here.)

  - *$k=2$, $p=19$:* if $s$ is a section, $x=s(t)\in O(3,3;\mathbb Z)$ has order $18$ (Theorem 6.1). $\chi_x$ has degree $6$ and is a product of cyclotomic polynomials with lcm of orders $18$; since $\varphi(1)=\varphi(2)=1$, $\varphi(3)=\varphi(6)=2$, $\varphi(9)=\varphi(18)=6$, the only possibility is $\chi_x=\Phi_{18}$ (a single $\Phi_{18}$; $\Phi_9$ alone has order $9$, and adding any factor exceeds degree $6$). All eigenvalues of $\Phi_{18}$ are non-real, so Lemma 6.2 gives an even-even signature, contradicting $(3,3)$.

  - *$k=2$, $p\ge23$:* $\varphi(p-1)>6=2k+2$ for $p\ge23$ (indeed $\{m:\varphi(m)\le6\}=\{1,2,3,4,5,6,7,8,9,10,12,14,18\}$), contradicting Theorem 6.1.

  - *$k=3$, $p=17$ (no even unimodular $\mathbb Z[\zeta_{16}]$-lattice; `.ultramath/​smxskszle/​m1/​report.md` Lemma 3, lines 184–229):* suppose $x\in O(4,4;\mathbb Z)=O(U^4)$ has order $16$. Its characteristic polynomial has degree $8$ and lcm of orders $16$; with $\varphi(1)=\varphi(2)=1,\varphi(4)=2,\varphi(8)=4,\varphi(16)=8$ the only possibility is $\chi_x=\Phi_{16}(t)=t^8+1$. Hence $x^8=-1$ and $K:=\mathbb Q[x]\cong\mathbb Q(\zeta_{16})$ acts on $M:=U^4\otimes\mathbb Q\cong K$, with $U^4$ a torsion-free rank-$1$ $\mathbb Z[\zeta_{16}]=\mathcal O_K$-module, i.e. a fractional ideal $I$ (principal since $h(K)=1$). The form is $B(v,w)=\operatorname{Tr}_{K/\mathbb Q}(\alpha v\bar w)$ for some $\alpha\in K^+$. Put $\pi=\zeta_{16}-1$; then $\mathcal O_K=\mathbb Z[\zeta_{16}]$, $N(\pi)=2$, the different is $D_K=(8\zeta^7)=(\pi^{24})$ (so $|\operatorname{disc}K|=2^{24}$), and $\bar\pi=-\zeta^{-1}\pi$ gives $\bar\pi^{24}=-\pi^{24}$, so $\overline{D_K^{-1}}=D_K^{-1}$. Duality gives $I^\vee=\alpha^{-1}D_K^{-1}\bar I^{-1}$, so unimodularity $I=I^\vee$ is equivalent to $\alpha I\bar I=D_K^{-1}$. Writing $I=(\delta)$ and $\beta=\alpha\delta\bar\delta\in K^+$ gives $(\beta)=(\pi^{-24})$, so $\beta=u\pi^{-24}$ with $u\in\mathcal O_K^\times$; since $\beta$ is real and $\overline{\pi^{-24}}=-\pi^{-24}$, $u=iv$ with $i=\zeta_{16}^4$ and $v\in\mathcal O_{K^+}^\times$. After rescaling, $B_v(y,z)=\operatorname{Tr}(iv\pi^{-24}y\bar z)$ on $\mathcal O_K$. Now $\mathcal O_{K^+}=\mathbb Z[\eta]$ with $\eta=\zeta+\zeta^{-1}$, $\eta^4-4\eta^2+2=0$; modulo $2$ this is $\eta^4=0$, so $\mathcal O_{K^+}/2\cong\mathbb F_2[\eta]/(\eta^4)$ is local and every unit $v=\sum c_k\eta^k$ has $c_0\equiv1\pmod2$. Evenness $B_v(y,y)\in2\mathbb Z$ for all $y\in\mathcal O_K$ is equivalent to linear congruences on $c=(c_0,c_1,c_2,c_3)\bmod2$; the exact computation in `obstruction_​order16.sage` shows the solutions are exactly the eight classes with $c_0=0$, contradicting $c_0=1$. Hence no element of order $16$ exists in $O(4,4;\mathbb Z)$; if $17U\oplus U^3$ split, Theorem 6.1 would produce one ($t\in\operatorname{Aut}(H_{17})$ has order $16$), so $17\notin S_3$.

  - *$k=3$, $p\ge37$:* $\varphi(p-1)>8=2k+2$ ($\varphi(m)\le8\Rightarrow m\le30$), contradicting Theorem 6.1.

  - *$k=4$, $p=23$:* $x=s(t)\in O(5,5;\mathbb Z)$ would have order $22$; $\chi_x$ has degree $10$, and $\varphi(1)=\varphi(2)=1$, $\varphi(11)=\varphi(22)=10$, so the only possibility is $\chi_x=\Phi_{22}$, which has no real eigenvalues; Lemma 6.2 contradicts signature $(5,5)$.

  - *$k=4$, $p\ge37$:* $\varphi(p-1)>10=2k+2$, contradicting Theorem 6.1.

  - *$59\notin S_{13}$ (`obstruct_59.sage`; re-run by me as `obstruct_​59_​copy.sage`, output identical):* if $59U\oplus U^{13}$ split, $x=s(t)$ would have order $58$ and $\chi_x=\Phi_{58}$ (degree $\varphi(58)=28=$ rank), giving $K=\mathbb Q(\zeta_{58})$, a fractional ideal $I$ and $\alpha\in K^+$ with $\alpha I\bar I=D_K^{-1}$ as in the $\zeta_{16}$ argument. The class group is $C_2^3$ (order $8$). For each of the $8$ ideal classes, represented by explicit primes, $D_K^{-1}/(I\bar I)$ is principal with a generator $\gamma$ whose ratio $\bar\gamma/\gamma=\zeta_{58}^{b}$ has $b$ odd ($b=29,7,31,3,21,35,17,33$), while every unit ratio $u/\bar u=\zeta_{58}^{\text{even}}$ has even exponent (exponents $30,2,32,2,6,4,48,4,20,22,22,52,16$). If $\alpha I\bar I=D_K^{-1}$ then $(\alpha)=(\gamma)$, so $\alpha=u\gamma$ with $u$ a unit; $\alpha$ real gives $u/\bar u=\bar\gamma/\gamma=\zeta_{58}^{\text{odd}}$, contradiction. Hence no such $x$, so $59\notin S_{13}$.

  - *Open cases:* $47$ (from $k=11$), $59$ (from $k=14$) and $83$ (at $k=19$) are unresolved, exactly as the statement says.

  **(d) Non-downward-closure and infinite families.** $11U\oplus U=L_{11,1}$ is non-split ($11\notin S_1$) while $11U\oplus U^2=L_{11,2}$ splits (explicit certificate in `.ultramath/​smxskszle/​m1/​report.md` §3.1, lines 128–154: an index-$11$ sublattice $L\subset U^3$ with explicit matrices $M,Y$ checked in `certificate_11.py`; it is not one of the two certificate families I re-ran). The infinite families inside $(K)$: $pU\oplus U^2$ is non-split for $p\ge19$ (19 by the signature obstruction, $p\ge23$ by the torsion bound); $pU\oplus U^3$ is non-split for $p=17,23,29$ and $p\ge37$ (the paper lists the subfamily $p=17$ or $p\ge37$; 23 and 29 are also excluded by $\varphi(p-1)>8$); $pU\oplus U^4$ is non-split for $p=23,29$ or $p\ge37$. All these contain $U^2$ and have $\operatorname{rank}_2=\operatorname{rank}_3=2k+2\ge6$ for $p\ge5$, hence satisfy $(K)$; $\pi_{p,k}$ is surjective by Nikulin's rank bound.

![Splitting sets $S_k$ for $k\le19$: filled circles = certified split, open circles = undecided candidate ($47$ from $k=11$, $59$ from $k=14$, $83$ at $k=19$), cross = certified non-split ($59\notin S_{13}$). The chart plots the candidate set $C_k$ of Theorem 6.3 for $k\ge11$ and the exact sets for $k\le10$.](figs/p2_fig3_splitting.pdf){width=95%}

**Theorem 6.4 (cyclotomic section criterion; §21 Theorem 2).** *Let $p=m+1$ be prime, $\varphi(m)=2k+2$, $K=\mathbb Q(\zeta_m)$. If $\alpha\in K^+$ generates $D_K^{-1}$ with $B_\alpha(v,w)=\operatorname{Tr}(\alpha v\bar w)$ even unimodular on $\mathcal O_K$ of signature $(k+1,k+1)$, and $\beta$ generates $P/\bar P$ with $\beta\bar\beta=1$, then $x(v)=\zeta_m v$, $y(v)=\beta\bar v$ give $\langle x,y\rangle\cong D_{2m}$ mapping onto $\operatorname{Aut}(H_p)$ on $P\subset\mathcal O_K$: a section.* Certified for $(m,p,k)=(28,29,5),(36,37,5),(42,43,5),(40,41,7),(60,61,7)$ by explicit matrices, plus random-search certificates for $p=23,k=5$ and $p=43,k=6$.

**Proof.** Let $m>2$, $d=\varphi(m)=2k+2$, $K=\mathbb Q(\zeta_m)$, $\mathcal O_K=\mathbb Z[\zeta_m]$, $D_K=(\Phi'_m(\zeta_m))$ the different, so $D_K^{-1}=(1/\Phi'_m(\zeta_m))$. Assume (1) $\alpha\in K^+$ with $(\alpha)=D_K^{-1}$; (2) $B_\alpha(v,w)=\operatorname{Tr}_{K/\mathbb Q}(\alpha v\bar w)$ is even and unimodular on $\mathcal O_K$; (3) its signature is $(k+1,k+1)$; (4) $p=m+1$ is prime and there exists $\beta\in K^\times$ with $(\beta)=P/\bar P$ and $\beta\bar\beta=1$, where $P=(p,\zeta_m-\lambda)$ is a prime ideal above $p$ (any primitive $m$-th root $\lambda\bmod p$).

  By (2)–(3), the lattice $(\mathcal O_K,B_\alpha)$ is even unimodular of rank $d=2k+2$ and signature $(k+1,k+1)$; by the classification of indefinite even unimodular lattices it is isometric to $U^{k+1}$.

  Since $p\equiv1\pmod m$, $p$ splits completely in $K$ and $P$ has residue degree $1$, so $N(P)=p$. Put $L=P\subset\mathcal O_K$. Then $[O_K:L]=N(P)=p$, so $L$ is an even sublattice of index $p$ in the even unimodular lattice $\mathcal O_K$; hence $\det L=p^2$ and $A_L=L^\vee/L$ has order $p^2$. The image of $\mathcal O_K/L$ in $A_L$ has order $p$ and is totally isotropic for $q_L$ (for $v\in\mathcal O_K$, $q_L(v\bmod P)=B_\alpha(v,v)/2\in\mathbb Z=0\bmod1$), so $A_L\cong H_p=((\mathbb Z/p)^2,xy/p)$.

  On $L\otimes\mathbb Q=K$ define $x(v)=\zeta_m v$ and $y(v)=\beta\bar v$. By (4), $y(L)=\beta\bar P=P=L$; also $y^2(v)=\beta\bar\beta\,v=v$ and $yxy^{-1}(v)=\zeta_m^{-1}v=x^{-1}(v)$. Since $\zeta_m\bar\zeta_m=1$ and $\beta\bar\beta=1$, both maps preserve $B_\alpha$:
  $$B_\alpha(\zeta_m v,\zeta_m w)=\operatorname{Tr}(\alpha\zeta_m\bar\zeta_m v\bar w)=B_\alpha(v,w),\qquad B_\alpha(\beta\bar v,\beta\bar w)=\operatorname{Tr}(\alpha\beta\bar\beta\,\bar v w)=B_\alpha(v,w).$$
  Hence $x,y\in O(L)$. Moreover $x$ has order $m=p-1$ and $yxy^{-1}=x^{-1}\ne x$ (as $m>2$), so $\langle x,y\rangle\cong D_{2m}$.

  On $A_L$ the operator $x$ acts on the filtration $P^{-1}\supset\mathcal O_K\supset P$ with eigenvalue $\lambda$ on $\mathcal O_K/P\cong\mathbb F_p$ and $\lambda^{-1}$ on $P^{-1}/\mathcal O_K$ (dual line); since $\lambda\ne\lambda^{-1}$, $\pi(x)$ has order $m$. And $\pi(y)$ inverts $\pi(x)$. Hence $\pi$ is injective on the dihedral group $\langle x,y\rangle$ of order $2m$, and since $|\operatorname{Aut}(H_p)|=2(p-1)=2m$, $\pi(\langle x,y\rangle)=\operatorname{Aut}(H_p)$; the inverse $s=\pi|_{\langle x,y\rangle}^{-1}$ is a section, so $p\in S_k$.

  *Instances.* For $(m,p,k)=(28,29,5),(36,37,5),(42,43,5),(40,41,7),(60,61,7)$ the script `build_analytic.sage` constructs $\alpha$ explicitly (solving $u/\bar u=\bar\gamma/\gamma$ for $\gamma=1/\Phi'_m(\zeta_m)$ in the unit group of $K$, then adjusting the signature by a unit of $\mathcal O_{K^+}$), verifies (1)–(4) and writes integer matrices $Q,M,Y$ and $N_x,N_y$ (`certs/​cert_​p29k5.json`, `cert_p37k5.json`, `cert_p43k5.json`, `cert_p41k7.json`, `cert_p61k7.json`); I verified all five with `verify_certs.sage`. For $(23,5)$ and $(43,6)$ (where $\varphi(p-1)<2k+2$, so the top-layer criterion does not apply) the sections come from a random search for elements of order $22$ in $O(U^6)$ with $\chi=\Phi_{22}(t)(t+1)^2$, respectively of order $42$ in $O(U^7)$ with $\chi=\Phi_{42}(t)(t^2-1)$, plus an inverting involution in the LLL-reduced solution lattice of $YM=M^{-1}Y$; the resulting certificates `certs/​cert_​p23k5.json` and `certs/​cert_​p43k6.json` were also verified by `verify_certs.sage`.

**Theorem 6.5 (retracted; source §30).** The claimed non-splitting $67\notin S_9$ of §21 Theorem 3 is false: at 1000-bit precision the unit sign image has distribution $\{1{:}10,3{:}120,5{:}252,7{:}120,9{:}10\}$, an even $\alpha$ with $5$ positive places exists (exact inertia $(10,10,0)$), and the explicit certificate `cert_m66_p67_k9.json` gives a section; hence $67\in S_9$.

**Proof.** The earlier non-splitting argument for $67U\oplus U^9$ (`.ultramath/​smxt17dko/​m1/​report.md` Theorem 3) used default-precision (53-bit) real embeddings applied to large coefficients and an incomplete unit sign image, concluding that the unit sign image gives distribution $\{0{:}64,1{:}192,2{:}192,3{:}64\}$ of positive places, never $5$. Recomputing at precision $1000$ bits (cross-checked by exact rational inertia, `correct_67_k9.sage`) gives for $K=\mathbb Q(\zeta_{66})$ and a generator $\alpha_0$ of $D_K^{-1}$: $\#\mathrm{pos}(\alpha_0)=7$ of $10$ places, unit sign image of size $512$ with distribution $\{1{:}10,3{:}120,5{:}252,7{:}120,9{:}10\}$, and an even $\alpha$ with $5$ positive places; its trace form has exact inertia $(10,10,0)$. The cyclotomic criterion (Theorem 6.4) then yields the explicit certificate `cert_m66_p67_k9.json` (rank $20$, signature $(10,10)$, $\operatorname{SNF}(Q)=(1^{18},67,67)$, $M_x$ of order $66$, involution $M_y$ with $M_yM_xM_y=M_x^{-1}$, quotient image of order $132=|\operatorname{Aut}(H_{67})|$), which I verified independently with `verify_certs.sage`. Hence $67\in S_9$ and $S_9=S_{10}=C_9$; the statement $67\notin S_9$ is withdrawn.

### 6.2 Outer action of $P=O'(L)$ and splitting

Let $G=O(L)$, $N=O_\#(L)$, $Q=\operatorname{Aut}(A_L,q_L)$, $P=SO^+_\sim(L)=N\cap SO(L)\cap\ker\operatorname{sn}_{\mathbb R}$, and $\theta\colon G/P\to\operatorname{Out}(P)$ the outer action. Recall the Kneser–GHS conditions
$$(K)\qquad L\supset U^2,\qquad \operatorname{rank}_2(L)\ge6,\qquad \operatorname{rank}_3(L)\ge5 .$$

**Lemma 6.6 (general; §14 Lemma 1).** *$\theta$ lifts to $\operatorname{Aut}(P)$ iff there is $H\le G$ with $HP=G$ and $H\cap P\subseteq Z(P)$.*

**Proof.** Let $G$ be a group, $P\trianglelefteq G$, and $\theta:G/P\to\operatorname{Out}(P)=\operatorname{Aut}(P)/\operatorname{Inn}(P)$ the map induced by conjugation, $\theta(gP)=\operatorname{conj}_g\circ\operatorname{Inn}(P)$. We prove that the following are equivalent:
  (i) $\theta$ lifts to a homomorphism $\alpha:G/P\to\operatorname{Aut}(P)$;
  (ii) there is $H\le G$ with $HP=G$ and $H\cap P\subseteq Z(P)$.

  (i)$\Rightarrow$(ii). For $g\in G$, $\alpha(gP)$ lies in the coset $\theta(gP)=\operatorname{conj}_g\operatorname{Inn}(P)$, so $\alpha(gP)=\operatorname{conj}_g\circ\operatorname{Inn}(p_g)$ for some $p_g\in P$. Define
  $$H=\{g\in G:\alpha(gP)=\operatorname{conj}_g\}.$$
  $H$ is a subgroup: if $g,h\in H$, then $\alpha(ghP)=\alpha(gP)\alpha(hP)=\operatorname{conj}_{gh}$, and $\alpha(g^{-1}P)=\alpha(gP)^{-1}=\operatorname{conj}_{g^{-1}}$; also $1\in H$. For any $g\in G$, $\alpha(gP)=\operatorname{conj}_g\circ\operatorname{Inn}(p_g)=\operatorname{conj}_{gp_g}$, so $gp_g\in H$ and $g\in HP$; thus $HP=G$. If $p\in H\cap P$, then $\operatorname{conj}_p=\alpha(pP)=\alpha(P)=\mathrm{id}_P$, so $p\in Z(P)$.

  (ii)$\Rightarrow$(i). If (ii) holds, every coset in $G/P$ has a representative $g\in H$; define $\alpha(gP)=\operatorname{conj}_g$. This is well defined: if $g,g'\in H$ represent the same coset, then $g'=gp$ with $p\in H\cap P\subseteq Z(P)$, and $\operatorname{conj}_{g'}=\operatorname{conj}_g$. It is a homomorphism and maps into the coset $\theta(gP)$. $\square$

**Lemma 6.7 (§14 Lemma 2).** *Under (K) with $\pi\colon G\to Q$ surjective, $\Phi\colon G/P\to V_4\times Q$, $gP\mapsto((\det g,\operatorname{sn}_{\mathbb R}g),gN)$ is an isomorphism (the reflections $s_{e\mp f}$ generate $V_4\le N$), and $N/P\cong V_4$ is central in $G/P$.*

**Proof.** Assume $(K)$ and $\pi:G\to Q$ surjective. Since $P=N\cap SO(L)\cap\ker\operatorname{sn}_{\mathbb R}$, the map
  $$\Phi:G/P\longrightarrow V_4\times Q,\qquad gP\longmapsto\bigl((\det g,\operatorname{sn}_{\mathbb R}g),\,gN\bigr)$$
  is a well-defined group homomorphism (all three components are homomorphisms; $P$ acts trivially on each). Its kernel is $\{g\in G:g\in N,\ \det g=1,\ \operatorname{sn}_{\mathbb R}g=1\}=N\cap SO(L)\cap\ker\operatorname{sn}_{\mathbb R}=P$, so $\Phi$ is injective.

  *Surjectivity.* Let $e,f$ span an integral hyperbolic plane $U\subset L$ (inside $U^2\subset L$). For a vector $v$ with $v^2=\pm2$ let $\sigma_v$ be the reflection $x\mapsto x-\frac{2(x,v)}{(v,v)}v$; since $(x,v)\in\mathbb Z$ for $x\in L^\vee$, $\sigma_v(x)-x\in L$, so $\sigma_v\in O_\#(L)=N$. Put $s_1=\sigma_{e-f}$ and $s_2=\sigma_{e+f}$; then $(e\mp f)^2=\mp2$ and $\det\sigma_v=-1$, $\operatorname{sn}_{\mathbb R}(\sigma_v)=-(v,v)/2$, so
  $$(\det s_1,\operatorname{sn}_{\mathbb R}s_1)=(-1,+1),\qquad (\det s_2,\operatorname{sn}_{\mathbb R}s_2)=(-1,-1),$$
  which generate $V_4$. Given $(v,q)\in V_4\times Q$, choose $g\in G$ with $\pi(g)=q$ and $n\in N$ with $(\det n,\operatorname{sn}_{\mathbb R}n)=v\cdot(\det g,\operatorname{sn}_{\mathbb R}g)^{-1}$; then $\Phi(ngP)=(v,\pi(ng))=(v,q)$ since $n\in N=\ker\pi$. Hence $\Phi$ is an isomorphism.

  *Centrality of $N/P$.* For $g\in G$ and $v=e\pm f$ we have $\operatorname{conj}_g(s_v)=s_{g(v)}$; since $g(v)^2=v^2=\pm2$, the class of $s_{g(v)}$ in $N/P$ maps under the isomorphism $(\det,\operatorname{sn}_{\mathbb R}):N/P\overset{\sim}{\to}V_4$ to $(-1,\mp1)=(-1,\operatorname{sn}_{\mathbb R}s_v)$, the same as the class of $s_v$. Thus $G$ acts trivially on $N/P$, i.e. $N/P\cong V_4$ is central in $G/P$. $\square$

**Theorem 6.8 (outer-action lifting and splitting; §14 Theorem 1).** *Under (K) with $\pi$ surjective. If $Z(P)=1$ then: (a) if $\theta$ lifts to $\operatorname{Aut}(P)$ then $1\to N\to G\to Q\to1$ splits; (b) conversely, if $\pi$ has a section $s:Q\to G$ whose image normalises the reflection subgroup $V=\langle s_1,s_2\rangle\cong V_4\le N$ of Lemma 6.7, then $\theta$ lifts. If $Z(P)=C_2$ then $\theta$ lifts iff $1\to P/Z(P)\to G/Z(P)\to G/P\to1$ splits, and $G\to Q$ splits iff there is a profile $u\in\operatorname{Hom}(Q,V_4)$ for which $\theta_u:=\theta|_{\Gamma_u}$ lifts to $\operatorname{Aut}(P)$ and the residual class $[E_u]\in H^2(Q,C_2)$ vanishes.* Thus, for $Z(P)=1$, the outer-action question is equivalent to the splitting problem in the range whenever the section can be chosen to normalise $V$, and without that hypothesis only the implication (a) is proved (Remark 6.8.1); for $Z(P)=C_2$ it is equivalent up to the residual class.

**Proof.** Assume $(K)$ and $\pi:G\to Q$ surjective. By Lemma 6.7, $G/P\cong V_4\times Q$ and $N/P\cong V_4$ is central in $G/P$.

  **(1) $Z(P)=1$.** *(b) Suppose $\pi$ has a section $s:Q\to G$ whose image $K:=s(Q)$ normalises $V=\langle s_1,s_2\rangle\cong V_4$ (the reflection subgroup of Lemma 6.7, contained in $N$).* Put $H=\langle V,K\rangle=VK$. Since $V\subseteq N$, $K\cap N=1$ and $N=P\cdot V$ (Lemma 6.7), $HP=VKP=VN=G$. Modulo $P$, $K P/P\cong Q$ is a complement to $V_4=V P/P$ in $G/P\cong V_4\times Q$, so $\rho(H)=G/P$ for $\rho:G\to G/P$. By normality $|H|=|V||K|/|V\cap K|=4|Q|$ (as $V\cap K\subseteq N\cap K=1$), while $|\rho(H)|=|G/P|=4|Q|$; hence $|H\cap P|=1$. By Lemma 6.6, $\theta$ lifts.

  *(a) Suppose $\theta$ lifts.* By Lemma 6.6 there is $H\le G$ with $HP=G$ and $H\cap P\subseteq Z(P)=1$, so $H\cap P=1$. Then $H\cong G/P\cong V_4\times Q$ (Lemma 6.7) and $HN=G$ (as $HP=G\subseteq HN$). The subgroup $H\cap N$ is normal in $H$ of order $|H|/|Q|=4$ (since $H/(H\cap N)\cong HN/N=G/N\cong Q$). It is central in $H$: for $h\in H$, $n\in H\cap N$, the commutator $[h,n]$ lies in $H\cap N$, and its image in $G/P$ lies in $[G/P,N/P]=1$ because $N/P$ is central in $G/P$ (Lemma 6.7); hence $[h,n]\in H\cap P=1$. Moreover $(H\cap N)P/P=N/P=V_4$, so under an isomorphism $H\cong V_4\times Q$ the subgroup $H\cap N$ is the graph of a homomorphism $V_4\to Q$ (its projection onto $V_4$ is an isomorphism of groups of order $4$); the complementary factor $\{1\}\times Q$ is then a subgroup $Q'\le H$ with $Q'\cap(H\cap N)=1$ and $Q'(H\cap N)=H$. Therefore $Q'\cap N\subseteq Q'\cap(H\cap N)=1$ and $Q'N\supseteq Q'(H\cap N)=H$ with $HN=G$, so $Q'N=G$. Thus $Q'\cong Q$ is a section of $G\to Q$.

  **(2) $Z(P)=C_2$.** By Lemma 6.6, $\theta$ lifts iff there exists $H\le G$ with $HP=G$ and $H\cap P\subseteq Z(P)$. Passing to $G/Z(P)$, such an $H$ gives a complement $HZ(P)/Z(P)$ to $P/Z(P)$ in $G/Z(P)$: $(HZ(P)/Z(P))\cdot(P/Z(P))=HP/Z(P)=G/Z(P)$ and $(HZ(P)/Z(P))\cap(P/Z(P))=(H\cap P)Z(P)/Z(P)=Z(P)/Z(P)=1$; conversely any complement lifts to such an $H$. This proves the first clause.

  For the second clause: fix a profile $u\in\operatorname{Hom}(Q,V_4)$ and let $\Gamma_u=\{(u(q),q):q\in Q\}\le V_4\times Q\cong G/P$ be its graph; let $E_u=\rho^{-1}(\Gamma_u)\le G$. This is an extension $1\to P\to E_u\to Q\to1$ whose outer action is $\theta_u:=\theta|_{\Gamma_u}$ (after identifying $\Gamma_u\cong Q$). A section $Q\to G$ of profile $u$ is exactly a section of $E_u\to Q$. Now $P$ is perfect and $Z(P)=C_2$; by the Eilenberg–MacLane theorem (Lemma 2.1 of `.ultramath/​smxshs6e8/​m2/​report.md`), the equivalence classes of extensions of $Q$ by $P$ with fixed outer action $\theta_u$ form a torsor under $H^2(Q,Z(P)_{\theta_u})=H^2(Q,C_2)$, and a split extension with outer action $\theta_u$ exists iff $\theta_u$ lifts to $\operatorname{Aut}(P)$. In particular, if $\theta_u$ lifts, $E_u$ splits iff its class $[E_u]\in H^2(Q,C_2)$ is the split class. Consequently $G\to Q$ splits iff there is a profile $u$ for which $\theta_u$ lifts and the residual class $[E_u]$ vanishes; in particular this holds automatically when $H^2(Q,C_2)=0$, e.g. when $|Q|$ is odd (multiplication by $|Q|$ is invertible on the coefficient module $C_2$, so $H^n(Q,C_2)=0$ for $n\ge1$).

**Remark 6.8.1 (normality hypothesis in (b)).** The bound $|H|\le|V||K|$ used in (b) requires $V$ to be normalised by $K=s(Q)$: two subgroups of orders $4$ and $|Q|$ with trivial intersection need not generate a group of order $4|Q|$. For an arbitrary section $s$ one only has $[K,V]\subseteq P$ (because $N/P\cong V_4$ is central in $G/P$), so $\langle V,K\rangle$ need not equal $VK$; the unconditional converse $\pi$ splits $\Rightarrow$ $\theta$ lifts for $Z(P)=1$ is not proved by this argument and is left open.

**Theorem 6.9 (index-$2$ correction; §14 Theorem 2).** *For $L=L_{16}\oplus U^2$ ($L_{16}$ the positive-definite rank-$16$ surjective non-split lattice of `smxs5rthl` m7): $L$ is in the strong Kneser–GHS range ($\operatorname{rank}_2=\operatorname{rank}_3=20$, $\operatorname{rank}_5=18$, signature $(18,2)$, represents $-2$), $Q_L\cong D_8$, $|G/P|=32$, $[P\cdot O(L_{16}):P]=16$, hence*
$$[G:P\cdot O(L_{16})]=2,\qquad G\ne P\cdot O(L_{16}).$$
*So the informal two-step reduction $G=P\cdot O(M)$ with $M=L_{16}$ is false, although $G/P\cong V_4\times Q$ remains true.* Certified by `G80.sage` (permutation model on the 80 roots of $A_4^4$: $|O(M)|=16\cdot120^4$, $|O_\#(M)|=2\cdot120^4$, $|P\cap O(M)|=120^4$, $O(M)/P_M\cong\mathrm{SmallGroup}(16,11)$ has no complement) and `lattice_L.sage`.

**Proof.** Let $M=L_{16}$ be the positive-definite even rank-$16$ lattice of `.ultramath/​smxs5rthl/​m7` (an even overlattice of $A_4^4$ with $|A_M|=25$, $Q_M\cong D_8$, $|O(M)|=16\cdot120^4$, $|O_\#(M)|=2\cdot120^4$), and let $L=M\oplus U^2$, $G=O(L)$, $P=P_L=SO^+_\sim(L)=N\cap SO(L)\cap\ker\operatorname{sn}_{\mathbb R}$.

  *§14 Proposition 1 (orders for $M$).* $|O(M)|=16\cdot120^4=3\,317\,760\,000$, $|O_\#(M)|=2\cdot120^4=414\,720\,000$, $|P\cap O(M)|=|O_\#(M)\cap SO(M)|=120^4=207\,360\,000$, $|Q_M|=8$, $Q_M\cong D_8$. Indeed the orders of $O(M)$ (permutation group on the $80$ roots of $A_4^4$), $O_\#(M)$ and $(W(A_4)^4\cap SO(M))\rtimes K$ are computed in `G80.sage` (output: `G order 3317760000`, `NM order 414720000`, `P80 order 207360000`); $Q_M\cong D_8$ is from m7 and recomputed there. Since $M$ is positive definite, $\operatorname{sn}_{\mathbb R}(g)=\det(g)$ in $\mathbb R^\times/\mathbb R^{\times2}$ for every $g\in O(M)$ (both are homomorphisms agreeing on reflections, which generate $O(M)$), so $P\cap O(M)=O_\#(M)\cap SO(M)$ has order $|O_\#(M)|/2=120^4$.

  *§14 Theorem 2.* $A_L\cong A_M\cong(\mathbb Z/5)^2$ and $\det L=25$. For $p\ne5$, $M$ has full rank $16$ (its determinant $25$ is a unit at $p$) and $U^2$ contributes rank $4$, so $\operatorname{rank}_p(L)=20$; for $p=5$, $\operatorname{rank}_5(M)=16-2=14$ (as $A_M\cong(\mathbb Z/5)^2$ has length $2$) and $U^2$ is unimodular of rank $4$, so $\operatorname{rank}_5(L)=18$. The signature is $(16,0)+(2,2)=(18,2)$, and $U^2$ represents $-2$ (a vector $e-f$ has square $-2$). Hence $L$ satisfies the strong Kneser–GHS conditions. Since $O(M)\le O(L)$ acts on $A_L=A_M$ through the surjective $\pi_M$, $\pi_L$ is surjective and $Q_L=Q_M\cong D_8$. By Lemma 6.7, $G/P\cong V_4\times Q_L$, so $|G/P|=4\cdot8=32$. By Proposition 1,
  $$[P\cdot O(M):P]=|O(M)/(O(M)\cap P)|=|O(M)|/120^4=16 .$$
  Therefore $[G:P\cdot O(M)]=32/16=2$, i.e. $G\ne P\cdot O(M)$. $\square$

**Eilenberg–MacLane form (§8.2).** For perfect $P\triangleleft E$, extensions with fixed outer action $\theta\colon Q\to\operatorname{Out}(P)$ form (if non-empty) a torsor under $H^2(Q,Z(P)_\theta)$; a split extension exists iff $\theta$ lifts through $\operatorname{Aut}(P)\to\operatorname{Out}(P)$. $Z(P)=1$ alone does not force splitting: $1\to A_6\to\operatorname{Aut}(A_6)\to V_4\to1$ is non-split although $H^2(V_4,1)=0$. In the Kneser–GHS range $Z(P)\subseteq\{\pm I\}$, with $Z(P)=1$ unless $A_L$ is $2$-elementary and the signature has both entries even; the Aut-lift splits iff for some profile $u\in\operatorname{Hom}(Q,V_4)$ the outer action on the graph $\Gamma_u\cong Q$ lifts to $\operatorname{Aut}(P)$; in the exceptional $Z(P)=C_2$ case there is a residual class in $H^2(Q,C_2)$ (automatic for $Q$ of odd order).

**Proof remarks.**

- *Torsor (Lemma 2.1 of the m2 report).* Let $P$ be perfect and $Q$ a group. Equivalence classes of extensions $1\to P\to E\to Q\to1$ inducing a fixed outer action $\theta:Q\to\operatorname{Out}(P)$ (if non-empty) form a torsor under the abelian group $H^2(Q,Z(P)_\theta)$, where $Z(P)$ is a $Q$-module via $\theta$; such an extension splits iff its class equals the class of $P\rtimes_\alpha Q$ for some homomorphism $\alpha:Q\to\operatorname{Aut}(P)$ lifting $\theta$. Hence a split extension with outer action $\theta$ exists iff $\theta$ lifts through $\operatorname{Aut}(P)\to\operatorname{Out}(P)$; if $H^2(Q,Z(P)_\theta)=0$ the class is unique and it is split iff $\theta$ lifts. (Reference: Eilenberg–MacLane 1947; Mac Lane, *Homology*, Ch. IV; Brown, *Cohomology of Groups*, Ch. IV §6. The torsor is nonempty because $E$ exists.)

  - *Why $Z(P)=1$ alone does not force splitting.* Take $P=A_6$ (perfect, centreless), $E=\operatorname{Aut}(A_6)$, $N=\operatorname{Inn}(A_6)\cong A_6$. Then $E/N=\operatorname{Out}(A_6)\cong V_4$ and $1\to A_6\to\operatorname{Aut}(A_6)\to V_4\to1$ is non-split: $|A_6|=360$, $|\operatorname{Aut}(A_6)|=1440$, $|N|=360$, $Z(A_6)=1$, $A_6^{\mathrm{ab}}=0$, $\operatorname{Aut}(A_6)^{\mathrm{ab}}\cong C_2^2$ (so the induced map on abelianisations is an isomorphism), yet $\#\{\text{complement classes to }N\}=0$ (`certify_A6.sage`). Here $H^2(V_4,Z(A_6))=H^2(V_4,1)=0$, so the obstruction is precisely the non-liftability of $\mathrm{id}:V_4=\operatorname{Out}(A_6)\to\operatorname{Out}(A_6)$ through $\operatorname{Aut}(A_6)\to\operatorname{Out}(A_6)$.

  - *The Kneser–GHS range.* Assume $(K)$. Then $Z(P)\subseteq\{\pm I\}$: $P$ has finite index in $G=O(L)$, hence is Zariski dense in $O(L\otimes\mathbb R)$ (Borel density, $O(p,q)$ semisimple with $p,q\ge2$), and a central element of $P$ centralises $SO(L\otimes\mathbb R)$; the standard representation of $SO(p,q)$ ($p+q\ge3$) is irreducible, so its centraliser is scalars; $z$ preserves the form, so $z=\pm I$. Moreover $Z(P)=1$ unless $-I\in P$: if $A_L$ is not $2$-elementary then $-I\notin N=O_\#(L)$ (as $-1$ acts nontrivially on $A_L$), and $\operatorname{sn}_{\mathbb R}(-I)=(-1)^q\bmod(\mathbb R^\times)^2$, $\det(-I)=(-1)^{p+q}$, so if $p,q$ are not both even then $-I\notin SO(L)\cap\ker\operatorname{sn}_{\mathbb R}$. If $A_L$ is $2$-elementary and $p,q$ are both even, then $-I\in P$ and $Z(P)=\{\pm I\}\cong C_2$.

  - *Criterion in $(K)$ (Theorem 4.1 of the m2 report).* Assume $(K)$ and $\pi$ surjective. Then $\pi:G\to Q$ splits iff there is a profile $u\in\operatorname{Hom}(Q,V_4)$ such that the restriction of $\theta$ to the graph $\Gamma_u=\{(u(q),q)\}\cong Q$ lifts to a homomorphism $\Gamma_u\to\operatorname{Aut}(P)$ (equivalently the pullback extension $E_u\le G$ over $\Gamma_u$ splits). Indeed, a section of profile $u$ is exactly a section of $E_u\to Q$, and by Eilenberg–MacLane (for the perfect kernel $P$) such a section exists iff $\theta|_{\Gamma_u}$ lifts and (in the $Z(P)=C_2$ case) the class of $E_u$ in the $H^2(Q,C_2)$-torsor vanishes; in particular, if $Z(P)=1$ the $H^2$-torsor is trivial and liftability alone suffices, and if $H^2(Q,C_2)=0$ (e.g. $Q$ of odd order) the residual class is automatic.

**Open (§14, §21).** The question whether $\theta$ lifts for every $L$ in (K) has a negative answer: $23U\oplus U^5$ splits while $47U\oplus U^5$ is non-split, both in (K) with $Z(P)=1$ (Theorems 6.3 and 6.8(a)); the $Z(P)=C_2$ class and a corrected structural theorem for non-unimodular $L_1$ remain open. The splitting sets are determined for $k\le10$ and bounded for $11\le k\le19$ (Theorem 6.3); $47\in S_{11}$, $59\in S_k$ ($k\ge14$) and $83\in S_{19}$ remain undecided.

### 6.3 Minimal definite rank of a surjective non-split Aut-lift

Open Question 8 (§4 item 8): for a positive-definite even integral lattice $L$ with $\pi_L\colon O(L)\to\operatorname{Aut}(A_L,q_L)$, find the minimal rank $n$ with $\pi_L$ surjective and non-split. Ranks $n\le3$ are excluded; $n=16$ is attained ($R=A_4^4$) and so is $n=8$ ($L=2E_8$, rootless, with surjective non-split Aut-lift; Proposition 6.12); the exact minimal rank is open, while among lattices with roots it lies in $[14,16]$ (Theorem 6.10).

**Theorem 6.10 (ranks $4$–$13$ for lattices with roots; §18 Theorem 1).** *Let $L$ be positive definite even of rank $4\le n\le13$ with at least one root (norm-$2$ vector). Then either $\pi_L$ is not surjective or $\pi_L$ splits. Hence the minimal positive-definite rank among lattices with roots is at least $14$ (and at most $16$).*

**Proof.** Let $L$ be positive definite even of rank $n$ with $4\le n\le13$ and at least one root.

  *Step 1: full-root reduction.* Let $R=R(L)$ be the root lattice generated by the roots of $L$ (an ADE root lattice) and $H=L/R\le A_R=R^\vee/R$. Since $L$ is even, $H$ is totally isotropic: $q_R|_H=0$ (for $x\in R^\vee$, $q_L(x)=x^2/2\bmod1=q_R(x)$). Put $S_R=\{[v]\in A_R\setminus\{0\}:v\in R^\vee,\ v^2=2\}$ (the classes of norm-$2$ vectors of $R^\vee$). Then $R(L)=R$ iff $H\cap S_R=\varnothing$: a root of $L$ outside $R$ is a norm-$2$ vector of $R^\vee$ whose class lies in $H$, and conversely a class in $H\cap S_R$ is represented by a root of $L$ outside $R$. Conversely every totally isotropic $H\le A_R$ with $H\cap S_R=\varnothing$ gives an even $L=\pi^{-1}(H)$ with $R(L)=R$.

  *Step 2: the reduction lemma* (Lemma 1 of `.ultramath/​smxs5rthl/​m7/​report.md`). With $R=R(L)$, $H=L/R$, $W(R)$ the Weyl group and $S=\operatorname{Stab}_{\operatorname{Out}(R)}(H)$:

  1. $W(R)\subseteq O_\#(L)$;

  2. $O(L)=\operatorname{Stab}_{O(R)}(H)=W(R)\rtimes S$;

  3. with $K=\ker\bigl(S\to\operatorname{Aut}(A_L,q_L)\bigr)$ one has $O_\#(L)=W(R)\rtimes K$;

  4. $\pi_L$ is surjective iff $S\to\operatorname{Aut}(A_L,q_L)$ is surjective, and in that case the extension for $L$ splits iff $1\to K\to S\to S/K\to1$ splits.

  (Proof: a root reflection $s_\alpha$ fixes $A_R$ pointwise, so $s_\alpha\in O_\#(L)$; every $g\in O(L)$ preserves $\Phi(L)=\Phi(R)$ and $H$, and conversely; $A_L=H^\perp/H$ and $W(R)$ acts trivially on $A_R$, so the action of $O(L)$ on $A_L$ factors through $S$ with kernel $W(R)\rtimes K$; finally $\operatorname{Aut}(A_L,q_L)\cong O(L)/O_\#(L)\cong S/K$, and sections correspond.)

  *Step 3: order-$4$ input* (synthesis `results/​reality-open-problem-7-synthesis.md` §27.4, lines 2977–2986, quoted). For a full-root ADE lattice, a surjective non-split class requires an element of order $4$ in $S=\operatorname{Stab}_{\operatorname{Out}(R)}(H)$ (and no involution acting nontrivially outside the kernel). In
  $$\operatorname{Out}(R)=\prod_F\bigl(\operatorname{Out}(F)\wr S_{c_F}\bigr)$$
  ($c_F$ the multiplicity of the component $F$), an order-$4$ element exists iff $c_F\ge4$ for some $F$, or $c_F\ge2$ for some $F$ with $\operatorname{Out}(F)\ne1$ (the wreath product $C_2\wr S_2\cong D_8$: $(a,1,\dots,1)\sigma$ with $a^2=1$, $a\ne1$ has square $(a,a,1,\dots)\ne1$). Here $\operatorname{Out}(A_1)=\operatorname{Out}(E_7)=\operatorname{Out}(E_8)=1$, $\operatorname{Out}(A_n)=C_2$ ($n\ge2$), $\operatorname{Out}(D_4)=S_3$, $\operatorname{Out}(D_n)=C_2$ ($n\ge5$), $\operatorname{Out}(E_6)=C_2$. Enumerating the ADE multisets of rank $4\le r\le15$ satisfying this criterion gives exactly $955$ types in ranks $4$–$15$ and $398$ in ranks $4$–$13$ (I recomputed these counts directly: per rank $r=4,\dots,15$: $2,2,5,7,15,22,40,60,99,146,226,331$; sums $398$ and $955$).

  *Step 4: exhaustive enumeration.* For each of the $398$ ADE multisets $R$ of rank $4$–$13$ with an order-$4$ element in $\operatorname{Out}(R)$, `work/orb2.sage` enumerates the $\operatorname{Out}(R)$-orbits of full-root totally isotropic $H\le A_R$ (GAP orbit/stabiliser and set-conjugacy, including $H=0$), computes $A_L=H^\perp/H$ and $|\operatorname{Aut}(A_L,q_L)|$ exactly (elementary $p$-form order formulas in `work/elemaut.sage`/`work/autany.sage`, capped exact basis-image counting otherwise), tests surjectivity and, if surjective, computes `ComplementClassesRepresentatives` in GAP. The seven scan files report:
  `final_4_9.out` ($53$ types, $36$ surjective, all split), `final_10.out` ($38$, $23$, all split), `final_11.out` ($52$, $31$, all split), `final_12_big.out` ($99$, $52$, all split), `final_13.out` ($146$, $70$, all split), and the leftover rank-$10$/$11$ types (`A1^8A2`, `A1^10`, seven rank-$11$ types, `A1^11`, recorded in `rank11_rem.out` and `a1_summary.out`) add the remaining $10$ types to reach $398$ for ranks $4$–$13$. The seven-file subtotal reported by `summarize.py` (`TOTAL 687 surj 359 split 359 nonsplit 0`) sums the five files above with `final_14_small.out` and `final_15_small.out`. (I verified these counts directly from the `.out` files: $53+38+52+99+146=388$, plus the $10$ separately recorded types $=398$; per-rank counts coincide with the order-$4$ counts above.)

  Since every type either fails surjectivity or splits, there is no positive-definite surjective non-split Aut-lift with root system in ranks $4$–$13$. Together with the rank-$16$ example $A_4^4$ (from `.ultramath/​smxs5rthl/​m7`), the minimal positive-definite rank among lattices with roots lies in $[14,16]$. $\square$

Reduction: $R=R(L)$ (ADE), $H=L/R\le A_R$ totally isotropic and full-root ($H\cap S_R=\{0\}$), $O(L)=W(R)\rtimes\operatorname{Stab}_{\operatorname{Out}(R)}(H)$; a full-root surjective non-split class needs an element of order $4$ in $\operatorname{Stab}_{\operatorname{Out}(R)}(H)$, so only ADE multisets with an order-$4$ element in $\operatorname{Out}(R)$ matter ($955$ in ranks $4$–$15$, $398$ in ranks $4$–$13$).

**Theorem 6.11 ($A_1^n$, $n\le14$; §18 Theorem 2).** *For $R=A_1^n$ the full-root isotropic $H$ are binary doubly-even self-orthogonal codes of length $n$ with minimum weight $\ge8$. Up to permutation: one nonzero orbit for $n=8,9$, none for $n<8$; for $n=10,\dots,14$ every orbit (including $H=0$) gives non-surjective $\pi_L$; the nonzero orbits at $n=8,9$ are surjective, have trivial kernel and split ($|\operatorname{Aut}(A_L)|=8!=40320$ in both).*

**Proof.** Let $R=A_1^n$, so $A_R=(\mathbb Z/2)^n$ with $q(x)=|x|/4\bmod1$ (indeed $A_{A_1}=(\tfrac12\mathbb Z\alpha/\mathbb Z\alpha, \alpha^2=2)$ has $q(\alpha/2)=(\alpha/2)^2/2=1/4$). Writing $x=\sum_i(a_i/2)\alpha_i\in R^\vee$ ($a_i\in\mathbb Z$), one has $q([x])=\frac14\sum_i a_i^2\bmod1=\operatorname{wt}(a\bmod2)/4\bmod1$. A subgroup $H\le A_R$ is totally isotropic iff $q|_H=0$, i.e. iff every codeword of $H\subset\mathbb F_2^n$ has weight divisible by $4$ (doubly even); then $H\subseteq H^\perp$ by polarization, i.e. $H$ is self-orthogonal. The extra roots of $L=\pi^{-1}(H)$ beyond $R$ are the norm-$2$ vectors of $R^\vee$ with nonzero class: $x^2=\frac12\sum a_i^2=2$ forces $\sum a_i^2=4$, so either one $|a_i|=2$ (class $0$) or four distinct $|a_i|=1$ (class of weight $4$). Hence $S_R$ is the set of weight-$4$ classes of $\mathbb F_2^n$, and $H\cap S_R=\varnothing$ iff $H$ has no weight-$4$ word; since $H$ is doubly even (weights multiples of $4$), this is equivalent to $\min\operatorname{wt}(H)\ge8$. Thus full-root isotropic $H$ for $R=A_1^n$ correspond bijectively to binary doubly-even self-orthogonal codes $H\subseteq\mathbb F_2^n$ with minimum weight $\ge8$, with $A_L=H^\perp/H$, $q_L(x)=\operatorname{wt}(x)/4\bmod1$.

  The enumeration `work/a1family.sage` (output `work/a1_summary.out`) gives, for $n\le14$: the only nonzero $H$ occur for $n=8$ (one permutation orbit: $\langle 1^8\rangle$) and $n=9$ (one orbit: $\langle 1^8\,0\rangle$, generated by a weight-$8$ word); there is none for $n<8$ since $\min\operatorname{wt}(H)\ge8>n$. In the two exceptional cases $n=8,9$ the map $\pi_L$ is surjective with trivial kernel and splits, and $|\operatorname{Aut}(A_L)|=8!=40320$ in both. For $n=4,5$ (with $H=0$, since no nonzero $H$ exists) $\pi_L$ is surjective and split; for $n=6,7$ it is not surjective; for $n=10,\dots,14$ every orbit (including $H=0$) gives non-surjective $\pi_L$. (As a check of the small cases, direct counting gives $|\operatorname{Aut}((\mathbb Z/2)^n,\operatorname{wt}/4)|=4!=24$ for $n=4$ and $5!=120$ for $n=5$, while $|O(A_1^n)|=2^nn!$, so $\pi_{A_1^n}$ is surjective for $n=4,5$.) In particular there is no surjective non-split $A_1^n$-rooted lattice in ranks $4$–$14$. $\square$

**Proposition 6.12 (rootless scaled root lattices, ranks $2$–$8$; §18 Prop. 3).** *$2A_4$ (rank $4$, $|O(L)|=|\operatorname{Aut}(A_L)|=240$), $2D_4$ ($1152$), $2D_5$ ($3840$), $2E_6$ ($103680$) and $2A_k$ ($k=2,\dots,7$) have surjective $\pi_L$ and split with one complement class; the lift is an isomorphism. Likewise $2A_6$ ($10080$) and $2E_7$ ($2903040$) have surjective $\pi_L$ with trivial kernel. For $L=2E_8$ (rank $8$, Gram $2C_{E_8}$, $|O(L)|=|W(E_8)|=696\,729\,600$): $A_L\cong(\mathbb Z/2)^8$ with $q_L$ of distribution $0^{136},(\tfrac12)^{120}$ and $\operatorname{Aut}(A_L,q_L)=O_8^+(2)$ ($348\,364\,800$), so $\pi_L$ is surjective with kernel $\{\pm I\}$ and the Aut-lift $1\to\{\pm I\}\to W(E_8)\to O_8^+(2)\to1$ is non-split (no complement class to the centre; $W(E_8)^{\mathrm{ab}}=C_2$ and $-I\in W(E_8)'$).*

**Proof.** For a scaled root lattice $L=2R$ (all inner products doubled; minimum norm $4$, hence rootless), $O(L)=O(R)$ and $A_L=(2R)^\vee/(2R)$ is computed from the Gram matrix; `test_split2.sage` and `test_scaled2.sage` compute $|O(L)|$, $|\operatorname{Aut}(A_L,q_L)|$ and the image of $\pi_L$ exactly and find $\pi_L$ surjective with trivial kernel (so $O(L)\xrightarrow{\sim}\operatorname{Aut}(A_L,q_L)$ and the lift splits, with one complement class). The values are: $2A_4$ (rank $4$, $|O(L)|=|\operatorname{Aut}(A_L)|=240$), $2D_4$ ($1152$), $2D_5$ ($3840$), $2E_6$ ($103680$), and $2A_k$ for $k=2,\dots,5,7$ (all split, one complement class each). $\square$

**Partial ranks $14$–$15$ (§18).** Rank $14$: all $136$ types with $\det R\le600$ ($65$ surjective, all split), $79$ of the $81$ types with $600<\det R\le4096$, and $A_1^{14}$ (non-surjective); open: $10$ types ($A_1^2A_2^6$, $A_2^7$ and $8$ types with $\det>4096$). Rank $15$: all $163$ types with $\det R\le600$ ($82$ surjective, all split) and $6$ further types of determinant $1536$–$4096$; $169$ of $331$ types; open: $162$ types. Totals over the seven scan files: $687$ types, $359$ surjective, $359$ split, $0$ non-split.

**Proof.** The same `orb2.sage` computation as in Theorem 6.10 gives, with no non-split class found: rank $14$: all $136$ ADE types with $\det R\le600$ ($65$ surjective, all split), $79$ of the $81$ types with $600<\det R\le4096$, and $A_1^{14}$ ($\det=16384$, non-surjective); open: $10$ types ($A_1^2A_2^6$, $A_2^7$ and $8$ types with $\det>4096$). Rank $15$: all $163$ types with $\det R\le600$ ($82$ surjective, all split) and $6$ further types of determinant $1536$–$4096$ ($169$ of $331$ types); open: $162$ types. Over all reported scans the total is $398$ (ranks $4$–$13$) $+216$ (rank $14$) $+169$ (rank $15$) $=783$ certified types, with no non-split class; the seven-file subtotal is $687$ types, $359$ surjective, $359$ split, $0$ non-split.

**Open (§18).** The remaining rank-$14$ and rank-$15$ ADE types, rootless lattices of ranks $4$–$7$ beyond the scaled examples (which could lower the minimal rank below $8$), and the exact minimal rank (now at most $8$; among lattices with roots it lies in $[14,16]$). Scripts: `.ultramath/​smxshs6e8/​m5/​work/​` (`orb2.sage`, `final_scan.sage`, `summarize.py`, `a1family.sage`, `qmfree.sage`, `elemaut.sage`, `autany.sage`).

## 7. The definite rank-23 $\Delta_3^2$ genus

Let $\Delta_3^2=((\mathbb Z/2)^3,q)$ be the order-8 exponent-2 form with values $0^3,\frac14,\frac12,(\frac34)^3$. Partial results on the positive-definite even rank-23 genus with $A_L\cong\Delta_3^2$:

* **Rootless rank-23 determinant-8 lattice.** An explicit positive-definite even rootless lattice $L_{\rm rootless}$ of rank 23 and determinant 8: the index-2 sublattice of the orthogonal complement of a root in the Niemeier lattice $N(A_1^{24})$. Discriminant group cyclic $\mathbb Z/8$ (SNF $[8]$), discriminant form $C_3(7)$: values $0^2,(7/16)^2,(3/4)^2,(15/16)^2$. (Certificate `rootless_A1_24.json` / `a1_24_rootless.py`.)

* **Niemeier codimension-1 obstruction.** If $N$ is rank-24 even unimodular (any Niemeier lattice) and $L\subset N$ has rank 23, $\det L=8$ and no roots, then $A_L$ is cyclic ($\mathbb Z/8$), never $(\mathbb Z/2)^3$. So no rootless rank-23 determinant-8 lattice with discriminant form $\Delta_3^2$ embeds in a rank-24 even unimodular lattice. Proof: with $M=N\cap(L\otimes\mathbb Q)=w^\perp$, $8=\det L=[M:L]^2w^2$ gives either $[M:L]=1$ (cyclic) or $w$ a root with $R(M)=A_1^m$, which forces $N=N(A_1^{24})$, $R(M)=A_1^{23}$ and the explicit cyclic lattice above.

* **Theta-series space.** The six forms $\theta_0^{23-4b}F^b$ ($b\le5$) span a $6$-dimensional space $V$ of weight $23/2$, level 4; $\theta_{G_0}$ of $G_0=\operatorname{diag}(A_1,D_6,E_8,E_8)$ lies in $V$ with coefficients $(1,496,72192,2547712,5570560,3145728)$, giving $1+542q+92052q^2+\dots$; the coefficient matrix over $q^0,\dots,q^{40}$ has SNF $\operatorname{diag}(1,\dots,1)$. An integer form in $V$ with $a_1=0$, $a_2=9264$ and nonnegative coefficients through $q^{80}$ exists ($\theta_0^{23}-46\theta_0^{19}F+10^4\theta_0^{15}F^2+10^4\theta_0^{11}F^3+10^4\theta_0^7F^4-10^4\theta_0^3F^5$): theta positivity alone cannot rule out a rootless $\Delta_3^2$ class.

* **The Golay-gluing $m=1024$ sublayer (complete).** With $C_{23}$ the shortened extended binary Golay code, the $10$-dimensional doubly-even self-orthogonal $H\subset C_{23}$ with $\min\mathrm{wt}\ge8$ form exactly $3$ $S_{23}$-orbits, represented by $H_k=\{c\in C_{23}:\sum_{i=1}^k c_i=0\}$, $k=1,2,3$, with orbit sizes $23,253,1771=\binom{23}{k}$ and weight enumerators $(A_8,A_{12},A_{16})=(330,616,77),(266,616,141),(250,648,125)$. All three $L_{H_k}=A_1^{23}+H_k$ have rank 23, det 8, 46 roots ($A_1^{23}$), discriminant form $\Delta_3^2$; $|\operatorname{Aut}(H_k)|=887040,80640,5760$, $|O(L)|=2^{23}|\operatorname{Aut}(H_k)|$; $k=1,2$ are surjective and split, $k=3$ non-surjective; mass $83/3720515420160$.

* **Sampled non-full-root classes.** $67$ pairwise non-isometric $\Delta_3^2$ lattices found by Kneser neighbour walks (root ranks $7$–$21$; one class with $A_1^7$); $23$ mass-dominant classes have $|O(L)|$ computed exactly, total mass $1.1358339\times10^{-6}\approx72\%$ of the genus mass (census, not completeness).

**Proof of bullet 1.** Take the Niemeier lattice $N=N(A_1^{24})=A_1^{24}+\tfrac12 C_{24}$ (Golay glue) and a root $w$; then $M=w^\perp$ is even of rank $23$ and determinant $2$ with root system $A_1^{23}$, i.e. $M=A_1^{23}+\tfrac12 C_{23}$ with $C_{23}$ the shortened extended binary Golay code. Choosing the unique character $f:M\to\mathbb Z/2$ with $f(r)=1$ on all roots $r$ of $M$ (its values on the HNF generators are $(0^{11},1^{12})$) and setting $L_{\rm rootless}=\ker f$ gives an even rank-$23$ lattice of determinant $8$. The script `a1_24_rootless.py` constructs $M$ in a Hermite-normal-form basis and a specific $f$ (its vector of values on the 23 generators is $(0^{11},1^{12})$), and writes the Gram matrix of $L_{\rm rootless}$ to `rootless_A1_24.json`. Direct exact verification (`verify_rank23b.sage`, on the JSON Gram matrix $G$): $G$ is symmetric positive definite even of rank $23$, $\det G=8$, $\operatorname{SNF}(G)=[1^{22},8]$; $A_L\cong\mathbb Z/8$ has $q$-values $0^2,(7/16)^2,(3/4)^2,(15/16)^2$, i.e. $A_L\cong C_3(7)=(\mathbb Z/8,7x^2/16)$; and $L$ has **no roots**: `QuadraticForm(ZZ,G).short_​vector_​list_​up_​to_​length(3)` gives $0$ vectors with $x^{\mathsf T}Gx=2$ (and $65780$ with $x^{\mathsf T}Gx=4$), so the minimum norm is $4$ and $L_{\rm rootless}$ is rootless. $\square$

**Proof of bullet 2.** Let $N$ be a rank-$24$ even unimodular lattice (a Niemeier lattice, including Leech) and $L\subset N$ of rank $23$ with $\det L=8$ and no roots. Let $M=N\cap(L\otimes\mathbb Q)$ be the primitive closure of $L$ in $N$. Then $M=w^\perp$ for a primitive $w\in N$ with $\det M=w^2$ (standard: $N/M\cong\mathbb Z$ since $M$ is primitive of corank $1$ in the unimodular lattice $N$, so $M^\vee/M\cong\mathbb Z/w^2$ and $w^2=\det M$). Since $8=\det L=[M:L]^2\det M=[M:L]^2w^2$ with $[M:L]\in\mathbb Z_{\ge1}$ and $w^2\in\mathbb Z_{>0}$, either $([M:L],w^2)=(1,8)$ or $(2,2)$.

  - If $[M:L]=1$, then $L=M$ and $A_L=A_M\cong\mathbb Z/8$ is cyclic (not $(\mathbb Z/2)^3$).

  - If $[M:L]=2$, then $w^2=2$, so $w$ is a root of $N$. Then $L\subset M$ is an index-$2$ sublattice, $L=\ker f$ for a nonzero $f:M\to\mathbb Z/2$. Since $L$ has no roots, every root $r$ of $M$ lies in $M\setminus L$, i.e. $f(r)=1$. Restricting $f$ to the root lattice $Q(M)$ gives a homomorphism $f|_{Q(M)}:Q(M)\to\mathbb Z/2$ sending every root to $1$. Any irreducible ADE component with at least two nodes has adjacent simple roots $\alpha,\beta$ with $\alpha+\beta$ a root; then $1=f(\alpha+\beta)=f(\alpha)+f(\beta)=1+1=0\pmod2$, a contradiction. Hence $R(M)$ is a union of $A_1$'s. Checking the $32$ pairs $C^\perp\oplus(R(N)\setminus C)$ (with $A_1^\perp=\varnothing$, $A_n^\perp=A_{n-2}$, $D_n^\perp=A_1\times D_{n-2}$, $E_6^\perp=A_5$, $E_7^\perp=D_6$, $E_8^\perp=E_7$; recomputed in `niemeier_check.py`), the only case where this is a union of $A_1$'s is $N=N(A_1^{24})$, $w$ a root, $R(M)=A_1^{23}$. Then $M=A_1^{23}+\tfrac12C_{23}$ (shortened Golay), unique up to isometry.

  - In this last case, every $f:M\to\mathbb Z/2$ with $f(q_i)=1$ on the simple roots $q_1,\dots,q_{23}$ of $A_1^{23}$ has the form $f(x)=(x,v)\bmod2$ with $v=\tfrac12\sum b_iq_i$, all $b_i$ odd (since $(v,q_i)=b_i$). Then $v^2=\tfrac12\sum b_i^2\equiv\tfrac12\pmod1$ is not an integer, so $v\notin M$; $L=\ker f$ has $L^\vee=M^\vee+\mathbb Z(v/2)$ and the class $v/2\bmod L$ has order $8$: $2(v/2)=v\notin M\supseteq L$; $4(v/2)=2v\in M$ with $f(2v)=2v^2\equiv1\pmod2$, so $2v\notin L$; $8(v/2)=4v\in 2M\subset L$. Since $|A_L|=\det L=8$, $A_L\cong\mathbb Z/8\ne\Delta_3^2$, a contradiction.
  Hence no rootless rank-$23$ determinant-$8$ lattice with discriminant form $\Delta_3^2$ embeds in a rank-$24$ even unimodular lattice. $\square$

**Proof of bullet 3.** Let $\theta_0(\tau)=1+2\sum_{n\ge1}q^{n^2}=\theta_{A_1}$ and $F(\tau)=\sum_{n\ge1,\ n\text{ odd}}\sigma_1(n)q^n$ (the weight-$2$ Eisenstein series). The six forms $\theta_0^{23-4b}F^b$, $b=0,\dots,5$, have weight $\frac{23-4b}{2}+2b=\frac{23}{2}$ and level $4$, and (as computed in `theta_seed.sage`/`satlat.sage`) span a $6$-dimensional space $V$. For $G_0=\operatorname{diag}(A_1,D_6,E_8,E_8)$ one has $\theta_{G_0}=\theta_0\,\theta_{D_6}\,\theta_{E_8}^2$ with $\theta_{D_6}=\tfrac12(\theta_3^6+\theta_4^6)$ and $\theta_{E_8}=1+240\sum\sigma_3(n)q^n$; expanding gives
  $$\theta_{G_0}=\theta_0^{23}+496\,\theta_0^{19}F+72192\,\theta_0^{15}F^2+2547712\,\theta_0^{11}F^3+5570560\,\theta_0^7F^4+3145728\,\theta_0^3F^5$$
  and $\theta_{G_0}=1+542q+92052q^2+5068888q^3+96580510q^4+\cdots$ (verified through $q^{85}$ in `theta_check2.sage`). The $6\times41$ coefficient matrix of the six monomials over $q^0,\dots,q^{40}$ has Smith normal form $\operatorname{diag}(1,\dots,1)$ (verified), so every integer-coefficient form in $V$ is an integer combination of the six monomials. The integer form
  $$\theta_0^{23}-46\,\theta_0^{19}F+10^4\,\theta_0^{15}F^2+10^4\,\theta_0^{11}F^3+10^4\,\theta_0^7F^4-10^4\,\theta_0^3F^5$$
  has constant term $1$, $a_1=0$, $a_2=9264$, and all coefficients through $q^{80}$ nonnegative (verified in `theta_check2.sage` as well). Hence theta-series positivity alone cannot rule out a rootless class in the $\Delta_3^2$ genus. $\square$

**Proof of bullet 4.** Let $C_{23}$ be the shortened extended binary Golay code, a doubly-even self-orthogonal $[23,11,8]$ code with $C_{23}^\perp$ of minimum weight $7$. A $10$-dimensional doubly-even self-orthogonal $H\subset C_{23}$ with $\min\operatorname{wt}\ge8$ is a hyperplane $H=\ker f$ for some nonzero $f\in C_{23}^*$. There are $2^{11}-1=2047$ hyperplanes, and every one is doubly-even self-orthogonal with minimum weight $\ge8$ (as a subcode of $C_{23}$). For a subset $S\subset\{1,\dots,23\}$ put $f_S(c)=\sum_{i\in S}c_i$ and $H_S=\ker f_S$. If $f_S=f_T$ with $|S|,|T|\le3$, the indicator of $S\triangle T$ lies in $C_{23}^\perp$, so $|S\triangle T|\ge7$ unless $S=T$; hence $S\mapsto f_S$ is injective on subsets of size $\le3$. Since $23+\binom{23}2+\binom{23}3=23+253+1771=2047=|C_{23}^*\setminus\{0\}|$, this map is a bijection: every hyperplane is $H_S$ for a unique $S$ of size $1$, $2$ or $3$. (This gives a conceptual proof of the "exactly $3$ orbits" statement.)

  The weight enumerator of $H_S$ depends only on $|S|$ (as $\operatorname{Aut}(C_{23})\cong M_{23}$ is transitive on $k$-subsets for $k\le4$), and direct enumeration of all $2047$ hyperplanes (`verify_golay.sage`) gives exactly three weight-enumerator buckets:
  $$|S|=1:\ 23\text{ codes},\ 1+330q^8+616q^{12}+77q^{16};$$
  $$|S|=2:\ 253\text{ codes},\ 1+266q^8+616q^{12}+141q^{16};$$
  $$|S|=3:\ 1771\text{ codes},\ 1+250q^8+648q^{12}+125q^{16}.$$
  The three enumerators are distinct, so the three classes are pairwise not permutation-equivalent, and transitivity gives exactly $3$ orbits under $\operatorname{Aut}(C_{23})$ (equivalently $3$ $S_{23}$-equivalence classes). Moreover $|\operatorname{Aut}(C_{23})|=10200960$ and $|\operatorname{Aut}(H_k)|=887040,\ 80640,\ 5760$ for $k=1,2,3$ (computed via `permutation_​automorphism_​group`; verified by me), matching $2|M_{23}|/\binom{23}k$ for $k=1,2$ and $|M_{23}|/\binom{23}k$ for $k=3$.

  For the lattices $L_{H_k}=A_1^{23}+H_k$: $\operatorname{rank}=23$, $\det A_1^{23}=2^{23}$, index $2^{10}$, so $\det L_{H_k}=2^{23}/2^{20}=8$; the roots are the $46$ roots $\pm q_i$ of $A_1^{23}$ (since $H_k$ has no weight-$4$ vector, as its minimum weight is $8$); $A_L=H_k^\perp/H_k$ has order $8$ and $q$-distribution $0^3,\frac14,\frac12,(\frac34)^3$ (verified in `check_Hk.py`), so $A_L\cong\Delta_3^2$. By the full-root reduction lemma, $O(L_{H_k})=W(A_1^{23})\rtimes\operatorname{Stab}_{S_{23}}(H_k)=(C_2)^{23}\rtimes\operatorname{Aut}(H_k)$ and $|O(L_{H_k})|=2^{23}|\operatorname{Aut}(H_k)|$. The exact reciprocal-automorphism mass is
  $$\sum_{k=1}^3\frac1{|O(L_{H_k})|}=\frac1{2^{23}}\Bigl(\frac1{887040}+\frac1{80640}+\frac1{5760}\Bigr)=\frac{83}{3720515420160}$$
  (verified). `m1024_full.py` computes that $k=1,2$ are surjective and split while $k=3$ is non-surjective. $\square$

**Proof of bullet 5.** Random Kneser neighbour walks ($p\in\{3,5,7,11\}$) collected $67$ pairwise non-isometric rank-$23$ $\Delta_3^2$ lattices, distinguished by their theta-series $(a_1,a_2)$-fingerprints (`fps_sample3_23.json`, `fps3_roots.json`). Their root ranks range over $7$–$21$, with one class having root system $A_1^7$ ($14$ roots); no rootless class and no class with root rank $\le6$ occurs among them. Exact $|O(L)|$ (PARI `qfauto`) was computed for $23$ mass-dominant classes (`autos_​sample2_​11.json`); their total mass is $1.1358339411338962\times10^{-6}$, i.e. $71.9688938\%$ of the genus mass $m_{\rm gen}=90400907392342867835907019/57279969094524451682254848000000$. $\square$

**Related full-root layers (§6).** The full-root rank-23 $\Delta_3^2$ layers are complete through $m\le30$: $119$ classes ($81$ split, $38$ non-surjective, $0$ surjective non-split) for $\det R=8m^2\le7200$; the gluing obstruction rules out the layers
$$m\in\{7,11,14,21,28,35,42,56,63,75,84,112,135,240,243,432,768\}$$
(the last twelve new empty $m\ge32$ layers); the $m=16$ layer contributes $17$ classes ($10$ split, $7$ non-surjective). Every rank-23 class satisfies $|O(L)|\ge633622$ (mass bound); an explicit class with root system $A_1^7$ has $|O(L)|=330301440$; Kneser searches over $23\,000$ steps reached root count $14$ but no rootless class.

**Proof.** The claims are:

  1. *Completeness through $m\le30$:* the $763$ rank-$23$ ADE types with $m\le30$, $m\ne16$ give exactly $102$ classes ($71$ split, $31$ non-surjective, $0$ surjective non-split); the $86$ ADE types with $\det R=2048$ ($m=16$) have $1\,231\,278$ isotropic order-$16$ subgroups ($1\,223\,094$ with quotient $\Delta_3^2$), $38\,800$ of them full-root, occurring in six ADE types and forming $17$ $\operatorname{Out}(R)$-orbits, i.e. exactly $17$ new classes ($10$ split, $7$ non-surjective, $0$ surjective non-split). Combined: $119$ full-root rank-$23$ classes for all $m\le30$ ($81$ split, $38$ non-surjective, $0$ surjective non-split), for $\det R=8m^2\le7200$; mass $148186511646980101/3818664606301630112150323200000$. (Consistency: $102+17=119$, $71+10=81$, $31+7=38$.)

  2. *Gluing obstruction:* for an even lattice $L$ which is an overlattice of $R\oplus T$, $[A_R]+[A_T]=[A_L]$ in $W_{\rm pt}$; for a full-root rank-$23$ $\Delta_3^2$ lattice this forces $c_2(A_R)=7$ and $c_p(A_R)=0$ for all odd $p$. Of the $7728$ rank-$23$ ADE types, $1263$ have $\det R=8m^2$ and $828$ pass; the empty layers are
$$m\in\{7,11,14,21,28,35,42,56,63,75,84,112,135,240,243,432,768\}$$
(the last twelve, $m\ge35$, are new empty $m\ge32$ layers). (I verified $7728$ and $1263$ directly; the count $828$ passing and the emptiness list are from the source.)

  3. *Mass bound:* every rank-$23$ class satisfies $|O(L)|\ge633622$. Since the genus mass $m_{\rm gen}=90400907392342867835907019/57279969094524451682254848000000$ is the sum of $1/|O(L)|$ over the (finitely many) isometry classes of the genus, $1/|O(L)|\le m_{\rm gen}$ gives $|O(L)|\ge1/m_{\rm gen}=633621.6167\ldots$, hence $|O(L)|\ge633622$.

  4. An explicit class with root system $A_1^7$ has $|O(L)|=330301440$; Kneser searches over $23\,000$ steps reached root count $14$ but no rootless class (empirical). $\square$

**Update (source §27).** (i) **Theorem (no rootless $\Delta_3^2$ lattice).** Every positive-definite even rank-23 lattice $L$ with $A_L\cong\Delta_3^2$ contains a root: choosing nonzero isotropic $x\in A_L$ and $M=\pi^{-1}\langle x\rangle$ (det 2) gives a Niemeier lattice $N$ with $M=w^\perp$; a character $f:M\to\mathbb Z/2$ with $f(r)=1$ on all roots forces every component of $R(M)$ to be $A_1$ (adjacent simple roots give $1=f(\alpha+\beta)=1+1$), so only $A_1^{24}\to A_1^{23}$ qualifies, $M=A_1^{23}+\tfrac12C_{23}$, and every extension $f$ has $L^\vee=M^\vee+\mathbb Z(v/2)$ with $v/2\bmod L$ of order $8$: $A_L\cong\mathbb Z/8\ne\Delta_3^2$. (ii) **Det-2 parameterisation.** Every $L$ in the genus is $L=\ker f\subset M$ for a det-2 lattice $M$, and $A_L\cong\Delta_3^2$ iff $f(x)=(x,v)\bmod2$ with $v\in M$ (otherwise $A_L\cong\mathbb Z/8$). (iii) **Full-root reduction.** The pair $(m,R(L))$ with $\det R(L)=8m^2$ lies in an explicit list of $192$ pairs (eliminating $1071$ of the $1263$ rank-23 ADE types; $75$ realised). (iv) **Type-level classification for $m\ge16$.** Exactly $17$ new root-system types occur at $m=16$ and $m\ge32$ (six at $m=16$, four at $32$, and one each at $36,64$ (two), $128,256,512,1024$); among the $61$ candidates with $m\ge16$ there are in addition three realised types at $m=18,20,24$ (already counted in the complete layers $m\le30$), so $20$ of the $61$ are realised and $41$ are empty. (v) **$m=1024$ layer.** The only classes are the three shortened-Golay codes $H_1,H_2,H_3$ (no non-Golay doubly-even $[23,10,8]$ code class).

**Proof of (i).** Let $L$ be positive-definite even of rank $23$ with $A_L\cong\Delta_3^2$.

  1. The distribution of $\Delta_3^2$ has three elements of $q=0$ (including $0$); choose a nonzero $x\in A_L$ with $q(x)=0$ and let $M=\pi^{-1}(\langle x\rangle)\subset L^\vee$. Then $M$ is an even integral overlattice of $L$ of index $2$ with $\det M=\det L/4=2$. If $L$ were rootless, every root of $M$ would lie in $M\setminus L$; let $f:M\to\mathbb Z/2$ be the quotient map with $L=\ker f$; then $f(r)=1$ for every root $r$ of $M$.

  2. *Rank-$23$ det-$2$ lattices:* any even positive-definite rank-$23$ lattice $M$ of determinant $2$ has $A_M\cong\mathbb Z/2$; by Milgram's formula, signature $23\equiv7\pmod8$ forces $A_M\cong C_1(3)$ (generator $q=3/4$). The rank-$1$ lattice $\langle2\rangle$ has $A_{\langle2\rangle}\cong C_1(1)=-C_1(3)$. Gluing $M$ and $\langle2\rangle$ along the diagonal isotropic order-$2$ subgroup gives a rank-$24$ even unimodular lattice $N$ (Niemeier); the generator $w$ of $\langle2\rangle$ has $w^2=2$, hence is a root of $N$, and $M=w^\perp$ (both have determinant $2$). Conversely every Niemeier lattice and root gives such an $M$.

  3. *Root systems:* if $R(N)$ is the Niemeier root system and $w$ lies in a component $C$, then $R(M)=C^\perp\oplus(R(N)\setminus C)$ with the complement rules $A_1^\perp=\varnothing$, $A_n^\perp=A_{n-2}$ ($n\ge2$), $D_n^\perp=A_1\times D_{n-2}$ ($D_2=A_1^2$, $D_3=A_3$), $E_6^\perp=A_5$, $E_7^\perp=D_6$, $E_8^\perp=E_7$. Checking the $23$ rootful Niemeier root systems gives $32$ pairs $(N,\text{component type})$, hence $32$ root-system types for $M$; $19$ have full rank (listed in the report), and exactly one is a union of $A_1$'s: $A_1^{24}\to A_1^{23}$ (verified in `niemeier_check.py`).

  4. *Root-system lemma:* let $S$ be a root system (a union of ADE components) and $g:Q(S)\to\mathbb Z/2$ a homomorphism with $g(\alpha)=1$ for every root $\alpha$. Then every irreducible component of $S$ is $A_1$: a Dynkin diagram with at least two nodes has adjacent simple roots $\alpha,\beta$ with $\alpha+\beta$ a root, and $1=g(\alpha+\beta)=g(\alpha)+g(\beta)=0\pmod2$, contradiction. Thus $S=A_1^r$.

  5. Apply this to $f|_{Q(M)}$: $f(\alpha)=1$ for every root of $M$, so $R(M)$ is a union of $A_1$'s; by step 3, $N=N(A_1^{24})$, $R(M)=A_1^{23}$ and $M=A_1^{23}+\tfrac12 C_{23}$ with $C_{23}$ the shortened Golay code (unique up to isometry).

  6. Let $f:M\to\mathbb Z/2$ satisfy $f(q_i)=1$ for all simple roots $q_i$ of $A_1^{23}$. Every homomorphism $M\to\mathbb Z/2$ has the form $f(x)=(x,v)\bmod2$ for some $v\in M^\vee$; write $v=\tfrac12\sum b_iq_i$. Since $M^\vee=\{\tfrac12\sum a_iq_i : a\bmod2\in C_{23}^\perp\}$, the conditions $f(q_i)=1$ mean that all $b_i$ are odd. Then $v^2=\tfrac12\sum b_i^2\equiv\tfrac12\pmod1$ is not an integer, so $v\notin M$ (and $v$ generates $M^\vee/M\cong\mathbb Z/2$). Put $L=\ker f$. Then $L^\vee=M^\vee+\mathbb Z(v/2)$ (as $v/2\in L^\vee\setminus M^\vee$), and the class $v/2\bmod L$ has order $8$: $2(v/2)=v\notin M\supseteq L$; $4(v/2)=2v\in M$ with $f(2v)=2v^2\equiv1\pmod2$, so $2v\notin L$; $8(v/2)=4v\in2M\subset L$. Since $|A_L|=\det L=8$, $A_L\cong\mathbb Z/8\ne\Delta_3^2$. This contradicts the assumption that $L$ is rootless. Hence every rank-$23$ $\Delta_3^2$ lattice contains a root. $\square$

**Proof of (ii).** Let $M$ be even positive-definite of rank $23$ and determinant $2$, and $f:M\to\mathbb Z/2$ a nonzero homomorphism, $L=\ker f$. Then $A_M=M^\vee/M=\langle g\rangle\cong\mathbb Z/2$ with $q_M(g)=3/4$ (Milgram), and $\det L=4\det M=8$. Choose $v\in M^\vee$ representing $f$, so $f(x)=(x,v)\bmod2$; then $L=\ker f\subset M$ has $L^\vee=M^\vee+\mathbb Z(v/2)$ (since $v/2\in L^\vee\setminus M^\vee$ and $[L^\vee:M^\vee]=[M:L]=2$).

  - *If $v\in M$:* then $v\in L$ (as $f(v)=v^2\equiv0\pmod2$) and $2M^\vee\subset L$ (as $f(2y)=2(y,v)\equiv0$), so $2L^\vee\subset L$ and $A_L$ is an exponent-$2$ group of order $8$, i.e. $A_L\cong(\mathbb Z/2)^3$. Choose $m_0\in M$ with $(m_0,v)$ odd. The three classes $[m_0]$, $[g]$, $[v/2]$ form an $\mathbb F_2$-basis of $A_L$ with $q([m_0])=0$, $q([g])=3/4$, $b([m_0],[g])=0$, $b([m_0],[v/2])=1/2$, $b([g],[v/2])\in\{0,1/2\}$; evaluating the eight combinations gives distribution $0^3,\frac14,\frac12,(\frac34)^3$, i.e. $A_L\cong\Delta_3^2$.

  - *If $v\notin M$:* then $v$ generates $M^\vee/M$, so $q_M(v)\equiv3/4\pmod1$, i.e. $v^2\equiv3/2\pmod2$; the order-$8$ computation of the proof of (i), step 6 gives $A_L\cong\mathbb Z/8$.
  Hence $A_L\cong\Delta_3^2$ iff $f$ is represented by some $v\in M$; otherwise $A_L\cong\mathbb Z/8$. Together with the rank-$23$ det-$2$ classification (step 2 of the proof of (i)), every $L$ in the $\Delta_3^2$ genus is an index-$2$ sublattice $L=\ker f$ of a det-$2$ lattice $M=w^\perp\subset N$, with $f(x)=(x,v)\bmod2$ for some $v\in M$. $\square$

**Proof of (iii).** Assume $L$ is full-root ($\operatorname{rank}R(L)=23$). Pick nonzero isotropic $x\in A_L$ and $M=\pi^{-1}(\langle x\rangle)$ (det $2$), so $L=\ker f\subset M$; then $R(L)\subseteq R(M)$, so $\operatorname{rank}R(M)=23$ and $M$ is one of the $19$ full-rank det-$2$ root systems (Theorem 2 above). The root subsystem is
  $$R(L)=Z(\varepsilon)=\{\alpha\in R(M):\varepsilon(\alpha)=0\bmod2\},\qquad \varepsilon=f|_{Q(M)}:Q(M)\to\mathbb Z/2 .$$
  For a direct sum of ADE components, $Z(\varepsilon)=\prod Z(\varepsilon_i)$, and a full-rank $Z(\varepsilon)$ on an irreducible component must be one of:

  - $A_n$: only the whole $A_n$ ($\varepsilon=0$); any nonzero $\varepsilon$ drops the rank by $1$.

  - $D_n$: either $D_n$ ($\varepsilon=0$) or $D_k\times D_{n-k}$ with $2\le k\le n-2$, index $2$ (with $D_2=A_1^2$, $D_3=A_3$).

  - $E_6$: $E_6$ or $A_1A_5$ (index $2$); $E_7$: $E_7$, $A_1D_6$, $A_7$ (index $2$); $E_8$: $E_8$, $A_1E_7$, $D_8$ (index $2$).
  The Weyl group acts transitively on each of these types (`check_​W_​transitive.py`). If $k=[Q(M):Q(R(L))]=2^s$ is the product of the component indices ($1$ or $2$), then $\det R(L)=8m^2$ with $m=k\,m_M/2$ and $m_M=\sqrt{\det Q(M)/2}=\sqrt{\det R(M)/2}$. Enumerating all component-wise choices over the $19$ full-rank root systems yields exactly $192$ pairs $(m,R)$, with distribution by $m$:
  $$\begin{array}{c|rrrrrrrrrrrrrrrrrrrr}
  m&1&2&3&4&6&8&9&10&12&16&18&20&24&32&36&64&128&256&512&1024\\\hline
  \#&7&29&1&40&4&45&1&1&3&29&1&1&1&14&1&7&4&1&1&1
  \end{array}$$
  (total $192$). I verified this enumeration and distribution (`fullroot192_check.py`, which starts from the $19$ full-rank root systems), and verified that there are exactly $1263$ rank-$23$ ADE multisets with $\det R=8m^2$ among the $7728$ rank-$23$ ADE types, so $1263-192=1071$ types are eliminated. $\square$

**Proof of (iv).** For each of the $19$ full-rank det-$2$ root systems a rank-$23$ det-$2$ lattice $M$ is constructed by gluing an isotropic subgroup $H\le A_{Q(M)}$ of order $m_M$ with $H\cap S=\varnothing$; for each component-wise full-rank type $\varepsilon$ one solves $Pc=\varepsilon\pmod2$ and builds $L=\ker f$. This realises $75$ distinct $(m,R(L))$ types (`fullroot_​realized.json`). The theorem lists the $17$ realised types at $m=16$ and $m\ge32$:

  - $m=16$ (six types): $A_1^5D_4D_6D_8$ ($206$ roots), $A_1^5D_6^3$ ($190$), $A_1^3D_4^3D_8$ ($190$), $A_1^3D_4^2D_6^2$ ($174$), $A_1A_3A_7^2D_5$ ($166$), $A_1D_4^4D_6$ ($158$);

  - $m=32$ (four types): $A_1^7D_4D_6^2$ ($158$), $A_1^5D_4^3D_6$ ($142$), $A_1^3A_3^2A_7^2$ ($142$), $A_1^3D_4^5$ ($126$);

  - one each at $m=36$ ($A_1^3A_5^4$), $m=64$ (two: $A_1^9D_4^2D_6$ ($126$), $A_1^7D_4^4$ ($110$)), $m=128$ ($A_1^{11}D_4^3$), $m=256$ ($A_1^{15}D_4^2$), $m=512$ ($A_1^{19}D_4$), $m=1024$ ($A_1^{23}$).
  Exclusions use uniqueness up to isometry of the parent det-$2$ lattices (Niemeier glue-code symmetry scripts `check_​sym_​Niemeier.py`, `check_​orbit_​D10E72.py`) and Weyl transitivity on full-rank index-$2$ subsystems (`check_​W_​transitive.py`); the remaining $41$ candidates with $m\in\{16\}\cup[32,\infty)$ are empty.

  **Erratum (found in this audit).** `candidates_192.json` contains $61$ pairs with $m\ge16$, not $58$: besides the $29$ at $m=16$ and the $29$ at $m\ge32$ (total $58$), there are three pairs at $m=18,20,24$:
  $$(18,\ A_1^2A_5^3E_6),\qquad (20,\ A_1^5A_9^2),\qquad (24,\ A_1^4A_3A_5A_{11}),$$
  and all three are realised in `fullroot_​realized.json`. They are part of the $102$ classes of `results/​reality-quantum-connections.md` §6 for $m\le30$, $m\ne16$ ("the further exhaustive layers $m=18,20,24$ add $3$ split classes"). Hence among the $61$ candidate pairs with $m\ge16$, exactly $20$ are realised: the $17$ listed above (six at $m=16$, four at $m=32$, one at $36$, two at $64$, one each at $128,256,512,1024$: $6+4+1+2+1+1+1+1=17$) plus these $3$; and $61-20=41$ are empty. The paper's sentence "Exactly $17$ root-system types occur ... the $41$ other candidates with $m\ge16$ are empty" is correct only if read as "$17$ new types at $m=16$ and $m\ge32$" (the source report's "of the $58$ candidate pairs with $m\ge16$" should read "of the $58$ candidate pairs with $m=16$ or $m\ge32$, plus the three realised at $m=18,20,24$"). The total count over $m\ge16$ is $20$ realised and $41$ empty out of $61$.

**Proof of (v).** Let $L$ be a full-root rank-$23$ $\Delta_3^2$ lattice with $m=1024$ (so $R(L)=A_1^{23}$). By the dictionary of Theorem 6.11, $L=L_H=A_1^{23}+H$ for a $10$-dimensional doubly-even self-orthogonal code $H\subset\mathbb F_2^{23}$ with minimum weight $\ge8$. The possible $M$-parents for $(m,R)=(1024,A_1^{23})$ are $M=A_1^{23}$ (shortened-Golay glue) and $M=A_1^3D_4^5$ (from `candidates_192.json`). For $M=A_1^{23}$, the possible $H$ are precisely the hyperplane codes $H_1,H_2,H_3\subset C_{23}$ of §7 bullet 4 (three orbits, weight enumerators $(330,616,77)$, $(266,616,141)$, $(250,648,125)$). The lattice $M=A_1^3D_4^5$ is unique up to isometry (Niemeier $N(D_4^6)$ with hexacode glue; its component permutation group contains a transitive subgroup of stabiliser order $12$ on $6$ components, `check_​sym_​Niemeier.py`); choosing a full-rank $Z(\varepsilon)=A_1^{23}$ means replacing all five $D_4$ components by $A_1^4$ (each index $2$), and the resulting code has weight enumerator $1+250q^8+648q^{12}+125q^{16}$, permutation-equivalent to $H_3$ (`verify_m1024.py`). Since all choices of the five $D_4$ subsystems are $W(D_4)^5$-conjugate, this produces only the $H_3$ class. Hence there is no non-Golay doubly-even $[23,10,8]$ code class in this layer, and the only isometry classes are the three $H_1,H_2,H_3$. $\square$

![The rank-23 $\Delta_3^2$ reduction. A rootless $L$ gives $M=\pi^{-1}\langle x\rangle$ of determinant $2$, then a Niemeier lattice $N$ with $M=w^\perp$; the character $f$ is $1$ on every root, forcing $R(M)$ to be a union of $A_1$’s, hence $M=A_1^{23}+\tfrac12C_{23}$ and $A_L\cong\mathbb Z/8\ne\Delta_3^2$ (source §27). Lower box: $192$ candidate $(m,R)$ pairs, $75$ realised, $17$ new root-system types at $m=16$ and $m\ge32$ (plus $3$ at $m=18,20,24$), three Golay classes at $m=1024$.](figs/p2_fig4_rank23.pdf){width=96%}

**Open (§24, §27).** Exact multiplicities of isometry classes in each realised $(m,R)$ type; the non-full-root part of the genus; $m\ge32$ layers beyond the type-level classification above; splitting/surjectivity of the new full-root classes.

## 8. Open problems

* Structural proof of the stable-Lagrangian conjecture for all $2$-groups; order $2^{18}$ and beyond; anti-involution criterion for $\ge3$ blocks; complexity (NP-membership is known; no polynomial algorithm or NP-hardness).

* Transitivity: orbit classification of Lagrangians of fixed element-order type; whether a $2$-primary order smaller than $4096$ can fail.

* Self-contained proof of NF/(BC′) avoiding Kawauchi–Kojima/Miranda; the residual $Z(P)=C_2$ class in $H^2(Q,C_2)$; non-unimodular $L_1$.

* $47\in S_{11}$, $59\in S_k$ ($k\ge14$), $83\in S_{19}$, and further candidates ($139$ at $k=21$; $113,131,157,181,211$ at $k=23$).

* Rank-23 genus: multiplicities per $(m,R)$ type; non-full-root classes; splitting of the new full-root classes.

## 9. Conclusion

The finite theory has sharp answers to both symmetry questions in the range where the classification of $2$-primary forms is available. Anti-isometry extension is controlled by the orthogonal complement (Theorem 2.1); the realification index has the closed form $m(C)=2^{D(C)}$ in terms of forced gaps (Theorem 2.4) with sharp extremal value (Theorem 2.6), and the mixed-prime case factors into the primary cases. Anti-involutions are classified completely for at most two Wall–Durfee blocks (Theorems 3.1–3.2, Corollary 3.3) and in several infinite families beyond (Theorems 3.5–3.7, 3.11); the exact censuses are complete through order $2^{16}$, with $442$ real classes ($253$ admitting an anti-involution, $189$ not) and the earlier bucket counts corrected. Anti-isometry-stable Lagrangians exist for all real odd-order groups with a Lagrangian (Theorem 4.1) and for all real $2$-primary groups of order $\le2^{16}$ (Theorem 4.2); anti-involution-stable and pointwise-fixed variants agree in the certified range (Theorem 4.3), and the failure of transitivity at order $4096$ (Theorem 4.4) shows that the orbit structure on Lagrangians is genuinely finer than element-order type. On the invariant side, the graded Gauss sums $\theta_n$ together with the group type are complete, $N_q$ alone is complete exactly when $32\nmid|A|$ (Theorem 5.9), and the carry-defect census is tabulated through order $2^{16}$ (Theorem 5.10).

For even lattices the splitting problem is solved in the tested range: $S_k$ is determined for $k\le10$ and bounded for $11\le k\le19$ (with $67\in S_9$ corrected and $59\notin S_{13}$), the outer-action lifting question is equivalent to splitting in the Kneser–GHS range when the section normalises the reflection subgroup, and lifting implies splitting in general (Theorem 6.8), with the index-$2$ correction $G\ne P\cdot O(L_{16})$ (Theorem 6.9), and the minimal positive-definite rank of a surjective non-split Aut-lift is at most $8$ ($L=2E_8$, Proposition 6.12) and lies in $[14,16]$ among lattices with roots (Theorems 6.10–6.11). In rank 23 the $\Delta_3^2$ genus has no rootless member, and its full-root layers are classified at the level of types for $m\ge16$ and completely at $m=1024$.

Three limitations should be kept in view. The block criterion (BC′) and the realification theorems are unconditional only modulo the Kawauchi–Kojima/Miranda completeness statement (the $2$-primary half of Theorem 5.7). The splitting sets are certified by explicit lattices and cyclotomic obstructions, but $47\in S_{11}$, $59\in S_k$ ($k\ge14$) and $83\in S_{19}$ remain open. The rank-23 genus is not classified: multiplicities per $(m,R)$ type and the non-full-root part are open. These questions, together with a structural proof of the stable-Lagrangian conjecture for all $2$-groups and an anti-involution criterion for three or more blocks, are collected in §8.

## References

Source document: `results/​reality-quantum-connections.md` §§4, 6, 8–11, 13–16, 18, 19, 21, 23, 24, 27–31. Member reports and certificates: `.ultramath/​smxshs6e8/​m2/​`, `.ultramath/​smxshs6e8/​m3/​`, `.ultramath/​smxshs6e8/​m4/​`, `.ultramath/​smxshs6e8/​m5/​`, `.ultramath/​smxshs6e8/​m6/​`, `.ultramath/​smxrzz8m0/​m4/​`, `.ultramath/​smxrzz8m0/​m6/​`, `.ultramath/​smxs5rthl/​m5/​`, `.ultramath/​smxs5rthl/​m7/​`, `.ultramath/​smxskszle/​m1/​`, `.ultramath/​smxskszle/​m2/​`, `.ultramath/​smxskszle/​m3/​`, `.ultramath/​smxskszle/​m4/​`, `.ultramath/​smxskszle/​m7/​`, `.ultramath/​smxt17dko/​m1/​`, `.ultramath/​smxt17dko/​m2/​`, `.ultramath/​smxt17dko/​m5/​`, `.ultramath/​smxt17dko/​m8/​`, `.ultramath/​smxtlhid8/​m1/​`, `.ultramath/​smxtlhid8/​m4/​`, `.ultramath/​smxtlhid8/​m5/​`, `.ultramath/​smxtlhid8/​m7/​`, `.ultramath/​smxtlhid8/​m8/​`, `.ultramath/​smxttenm9/​m2/​`, `.ultramath/​smxttenm9/​m3/​`.

Proofs cite scripts under `verify/`; these paths are relative to `.ultramath/​smxttenm9/​m4/​` (an audit directory), and `results/​tex/​reality.tex` supplies the labels `thm:...`, `prop:...`, `eq:...` (e.g. `thm:q5crit`, `blockcrit`).

*Note on references.* Labels of the form `prop:...`, `thm:...`, `eq:...` are LaTeX labels of `results/​tex/​reality.tex` or `results/​tex/​signature-mod8.tex`. Where a proof cites “the report”, it means the member report of the source section named in the statement’s parenthetical (e.g. “§11 Theorem 1.1” refers to `.ultramath/​smxskszle/​m7/​report.md`).
