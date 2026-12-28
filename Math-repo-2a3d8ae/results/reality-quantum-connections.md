# Krein-space dilation, QSVD/QSVT, and quantum algorithms vs. `reality.tex`

**Scope.** Investigation (swarm `smxpjlvt1`, 6 directions, all accepted) of possible connections between
(i) the Krein-space dilation/Witt-extension technique of `results/tex/krein-qc.tex`,
(ii) quantum singular value decomposition / quantum singular value transformation (QSVD/QSVT), and
(iii) quantum algorithms, on the one hand, and `results/tex/reality.tex`
(“Reality and enantiomorphy of modular tensor categories”), on the other.

**Bottom line.** There is **no theorem-level bridge in the literature** (and before the
incorporation below, the two papers had disjoint citation graphs and objects of different
types). What survives is a small set of genuine structural theorems/analogies, some new
elementary constructions, and a clear list of false leads and open questions. The genuine
connections are now incorporated into `reality.tex` as Section 11 (`sec:connections`).

## 1. Genuine connections that survive

1. **Form-theoretic skeleton: Hermitian Witt extension vs finite metric groups.**
   - Over $\mathbb C$, $W(\mathrm{Herm}_{\mathbb C})\cong\mathbb Z$ via signature $p-q$; non-degenerate
     orthogonal decomposition and extension of isometries from non-degenerate subspaces hold
     (`krein-qc.tex` Lemma `lem:witt`, ll. 214–232).
   - Finite metric groups $(A,q)$ share the orthogonal decomposition and the **isometry** extension
     (Witt cancellation; odd-order proof from `reality.tex` Theorem `thm:odd`, 2-primary classical
     Wall/Durfee).
   - **Anti-isometry extension fails** in metric groups: for $(\mathbb Z_{25},a^2/25)$ the unique
     Lagrangian $5\mathbb Z_{25}$ is stabilised but anti-isometries act as $\pm2\neq1$; and at order
     128, $A=B\oplus C$ with $B=(\mathbb Z_4\times\mathbb Z_2,q_B)$ real and
     $C=(\mathbb Z_8\times\mathbb Z_2,q_C)$ chiral ($\tau_4=8(1-i)$) is twist-real hence real, while no
     anti-isometry of $A$ can extend one of $B$.
2. **Anti-involution forces split-hyperbolic decomposition.**
   - Hermitian: an anti-isometry $\sigma$ forces $p=q$; if $\sigma^2=1$, $V_\pm$ are isotropic and
     perfectly paired.
   - Odd-order metric groups: the identical conclusion `reality.tex` Theorem `thm:oddinv`
     ($A=L\oplus M$, $q|_L=q|_M=0$).
   - 2-primary metric groups: extra symplectic correction (`thm:square`): $K/P$ non-degenerate
     symplectic over $\mathbb F_2$, $|A|=|P|^2 4^m$. No Hermitian analogue (2 is invertible).
3. **New Krein/Hermitian involutions from $\mathbb Z_2^T$ data.**
   - **Pointed anomaly signature.** For $(A,q)$ with anti-braided involution $\sigma$,
     $K=A^\sigma$, $P=(1+\sigma)A$, and Kramers character $\eta:K\to\{\pm1\}$,
     $D_\eta=\operatorname{diag}(\theta(a)\eta(a))_{a\in K}$ on
     $\bigoplus_{a\in K}\operatorname{End}(a)\cong\mathbb C^{|K|}$ is a Hermitian involution with
     $p+q=|K|=|P|4^m$ and
     $$p-q=\sum_{a\in K}\theta(a)\eta(a)=\sqrt{|A|}\,Z(\mathbb{RP}^4)=\pm |P|2^m .$$
     This is an exact encoding but essentially diagonal/tautological, loses individual Kramers signs,
     and requires choosing $\eta$.
   - **Fixed-tuple fusion spaces.** For a $\mathbb Z_2^T$ structure and individually fixed simples
     $a_1,\dots,a_n$, $\sigma$ acts on $V=\operatorname{Hom}(\mathbf 1,a_1\otimes\cdots\otimes a_n)$ as
     a unitary involution $U$ (after averaging the positive form), so
     $[v,w]_\sigma=\langle v,Uw\rangle$ has $p+q=\dim V$, $p-q=\operatorname{Tr}U$.
   - **Centre factor swap.** On $Z(\mathcal C)\cong\mathcal C\boxtimes\mathcal C^{\mathrm{rev}}$ with
     factor swap and $X=(a,a)$, $M=\dim\operatorname{Hom}(\mathbf 1,a^{\otimes n})$ gives
     $(p,q)=\bigl(M(M+1)/2,\,M(M-1)/2\bigr)$. This is a genuine new invariant of every centre,
     regardless of chirality.
4. **Braid reversal vs complex conjugation.** Reversal of braiding acts on $B_n$ by
   $\iota_n(s_i)=s_i^{-1}$. A linear anti-braided $F$ gives
   $\rho_{Fa}(b)\simeq\rho_a(\iota_n(b))$; if $F$ fixes the tuple, generator traces must be real.
   An antiunitary $T=UK$ gives $\overline{\rho_a(b)}\simeq\rho_{Fa}(\iota_n(b))$ instead. Chiral
   Ising and Fibonacci $B_4$ representations have symmetric unitary generators, so $T=K$ exists
   ($T^2=+1$) although the categories are chiral: antiunitary braid symmetry is **not** categorical reality.
5. **Adjacent quantum-information connections only.** Braid generators of `reality.tex` §Braid are
   quantum gates (Ising Clifford, Fibonacci universal); QSVT compiles polynomials of block-encoded
   gates; additive approximation of Jones/link invariants at $e^{2\pi i/5}$ is BQP-complete
   (Freedman–Kitaev–Larsen–Wang; Aharonov–Jones–Landau). None decides reality/chirality/Witt class.
   The closest QSVT-topological-order paper (Lim–Kim, arXiv:2508.16826) extracts the chiral central
   charge $c_-$ from modular flow, and $c\bmod8$ does not decide reality (e.g. $C_9=(Z_9,x^2/9)$ has
   $\tau=1$ and is chiral).

## 2. Sharp disanalogies and false leads

- $W(\mathrm{Herm}_{\mathbb C})\cong\mathbb Z$ is torsion-free; $W_{\mathrm{pt}}$ has exponent $8$
  ($W_{\mathrm{pt}}(2)\cong\mathbb Z/8\oplus\mathbb Z/2$, etc.). No nonzero homomorphism
  $W_{\mathrm{pt}}\to\mathbb Z$; “signature” cannot classify finite metric groups. The only
  signature-like invariant is the Gauss-sum phase $c\bmod8$ (Milgram/Kawauchi–Kojima), which is
  external and non-injective.
- **Type mismatches:** Krein involution $\eta$ (linear Hermitian operator) vs anti-braided
  autoequivalence $\sigma$ ($\mathbb C$-linear, $q\circ\sigma=-q$, $\sigma^2=\mathrm{id}$) vs
  physical antiunitary $T$ (conjugate-linear, $T^2=\pm1$ gives real/quaternionic structure);
  Kramers sign $\eta_a=\alpha_a$ is a scalar coherence (a sign $\pm1$ on self-dual fixed anyons), not a
  negative Krein direction; Hom spaces of a UMTC are positive definite.
- **Condensation** preserves balancedness and cannot create/destroy anti-involutions in Hermitian
  spaces, but `reality.tex` gives creation at order 64 and loss at order 256 in metric groups while
  Witt/Gauss invariants stay fixed.
- **QSVD/QSVT does not help the finite exact tasks of `reality.tex`:** $S,T$ and braid generators
  are unitary (all singular values $1$); QSVT is approximate, basis-covariant, and has no exact
  arithmetic or cohomological output. For higher Gauss sums, if $\tau_n(q)\notin\mathbb R$ then
  $|\operatorname{Im}\tau_n(q)|\ge1$ (new gap lemma); for the family $(Z_2)^n$ with
  $q=\frac14\sum x_i$ and $n\equiv2\pmod4$, $\tau_1=\pm2^{n/2}i$ has normalised imaginary part
  $2^{-n/2}$, so amplitude estimation needs $\Omega(2^{n/2})$ queries, while exact evaluation is
  polylog. Anti-involution existence for 2-groups is NP, open in `reality.tex`.
- **Name collisions:** “Witt” (extension/Witt group over $\mathbb C$ vs finite quadratic modules vs
  categorical Witt group), “Gauss sum” (quadratic abelian Wall–Durfee vs finite-field character
  sums), “reality” (braided equivalence to reverse vs real numbers/Galois/reflection positivity),
  “signature”, “dilation”, “antiunitary”.

## 3. Corrections applied (commit `d2c1ee4`)

- **`reality.tex` Definition `def:reality`:** the unrestricted claim $\eta_a=\alpha_a\in\{\pm1\}$ on
  every fixed anyon does not follow from the stated $\mathbb C$-linear $\sigma$ and monoidal
  $\alpha:\sigma^2\Rightarrow\mathrm{id}$. Counterexample:
  $\mathcal C=\mathrm{Vec}_{\mathbb Z_3}\boxtimes\mathrm{Vec}_{\mathbb Z_3}^{\mathrm{rev}}$ with
  $q(x,y)=x^2/3-y^2/3$, factor swap $\tau(x,y)=(y,x)$, and
  $\alpha_{(x,y)}=\psi(x)\psi(y)$ for a character $\psi$ with $\psi(1)=\zeta_3$: the coherence holds,
  $(1,1)$ is $\tau$-fixed, but $\eta_{(1,1)}=\zeta_3^2\notin\{\pm1\}$ (it is not self-dual).
  **Applied fix:** the sign statement is now restricted to self-dual fixed anyons
  ($\eta_a=\alpha_a\in\{\pm1\}$ there), while in general $\eta_a=\alpha_a\in\C^\times$ is a character
  on the $\sigma$-fixed fusion subcategory; the counterexample is recorded in the definition.
  Pointed theorems (`thm:kramers`, $\pm1$ characters) are unaffected.
- **`krein-qc.tex` Definition `def:krein`:** previously allowed $\eta=-I$ ($p=0$), conflicting with
  the non-compactness remark (“non-compact whenever $q\ge1$”). **Applied fix:** the definition now
  requires at least one positive and at least one negative eigenvalue, and the group $U(p,q)$ is
  stated to be non-compact since $p,q\ge1$.
- **`reality.tex` §metaplectic (the $N=3$ correction):** the erroneous claim $Y_1^2=1+Z$,
  $M_4=2$, signature $(3,1)$ occurred only in the internal swarm report, not in `reality.tex`.
  **Applied clarification:** the paper now records the correct $N=3$ case
  ($\mathrm{SO}(3)_2\simeq\mathrm{SU}(2)_4$): simples $1,Z,X_1,X_2,Y_1$ with dimensions
  $1,1,\sqrt3,\sqrt3,2$ and $Y_1^{\otimes2}=1\oplus Z\oplus Y_1$ (so $M_4=3$ and signature $(6,3)$
  in the centre construction). The internal-report only correction “definite iff $U=+1$” should read
  “positive definite iff $U=+1$”.

## 4. Open questions that survive

**All six bridge questions below were open at the time of writing**; none is resolved by the
corrections in §3. They are recorded in the Open Problems section of `reality.tex` (items 7–12).
Question 1 has since been answered in large part by the investigation of Open Problem 7
(`results/reality-open-problem-7-synthesis.md`, §§1–28) and by the follow-up swarm `smxrzz8m0`;
see §6.

1. **Signature mod 8 / lattice realisation (partly answered — see §6).** Is there a natural
   Hermitian/Krein lattice construction whose signature mod 8 is the Gauss-sum phase $c(A,q)$ and
   which respects anti-isometries and condensation? At the time of writing only the external
   Milgram/Kawauchi–Kojima statement was known, and it is non-injective; no functor between the
   papers' categories was constructed.
2. **Anti-isometry extension criterion (open).** Characterise when an anti-isometry of a
   non-degenerate real subgroup $B\le A$ extends to a real $A$ (equivalently when $B^\perp$ is real up
   to the residue of $B$); the counterexamples ($\mathbb Z_{25}$ and order $128$) are known but no
   general criterion is; the minimal order of such a failure ($128$ is one example) is also open.
3. **Non-pointed anomaly as a natural signature (open).** Is there a weighted ($d_a^2$) or
   centre-based construction generalising the pointed $D_\eta$ signature identity and retaining more
   than the sign of $Z(\mathbb{RP}^4)$?
4. **2-primary anti-involution criterion (open).** The exact criterion for $2$-groups (`thm:square`
   is necessary not sufficient; `rem:d8` shows the abelianised obstruction is insufficient) is open
   in `reality.tex`; complexity is NP, with only a Grover $\sqrt{|G|}$ analogy and no QSVT encoding.
5. **Centre factor-swap signature (open).** Does the signature $\bigl(M(M+1)/2,\,M(M-1)/2\bigr)$
   detect chirality, multiplicities or Frobenius–Schur indicators beyond $M$ itself, and how does it
   depend on the chosen $\mathbb Z_2^T$ structure $(\sigma,\alpha)$?
6. **QSVD Schmidt spectra (open).** For braid-generated states $\rho(\beta)|0\rangle$ in large
   fusion spaces, can QSVD/variational QSVD extract a categorical invariant (rank drop, gap,
   chirality) faster than exact classical algebra? No theorem links a Schmidt-spectral property to
   reality/chirality, and finite precision cannot certify density or exact order.

## 5. Literature context (verified)

- Before incorporation, the local citation graphs were disjoint: `reality.tex` 18 keys,
  `krein-qc.tex` 9, `krein-channels.tex` 11. The new Section 11 (`sec:connections`) of
  `reality.tex` adds citations `GSLW19`, `AJL06`, `LimKim25` and `kreinqc` (now 22 keys).
- Primary sources: Witt (1937), Bognár (1974), Azizov–Iokhvidov (1989); Gilyén–Su–Low–Wiebe
  arXiv:1806.01838 (QSVT); Geiko–Moore arXiv:2209.04519; Lee–Tachikawa arXiv:1805.02738;
  DMNO13/DNO13/NSW18/NWZ20 (Witt and higher Gauss sums); Lim–Kim arXiv:2508.16826; Takook
  arXiv:2505.19632 (heuristic Krein/QSVD proposal); Berean-Dutcher et al. arXiv:2611.24752
  (“Learning the Anyon Atlas”, reports counterexamples to the general Geiko–Moore sufficiency
  conjecture and a refined criterion; pointed theorem unaffected).

**Member reports:** `.ultramath/smxpjlvt1/m1/report.md` (Witt/Krein vs metric groups),
`m2/report.md` (Kramers/Krein), `m3/report.md` + `braid_checks.py` (braid images/QSVD),
`m4/report.md` (literature map), `m5/report.md` + scripts (QSVD algorithms),
`m6/report.md` + scripts (critical audit/corrections).

## 6. Update (17 December 2026): findings on Open Problem 7

The question is item 7 of the Open Problems in `reality.tex` and is the subject of
`results/reality-open-problem-7-synthesis.md` (§§1–28, swarms `smxplacod`, `smxpui859`,
`smxpx42rt`, `smxq24e5t`, `smxq3s9eh`, `smxqfzc00`, `smxqhww5w`, `smxqjlyks`, `smxqn0kls`,
`smxqnfraj`, `smxqoiwhk`, `smxqpbpg7`, `smxqrbyrt`, `smxqyjrcp`) and by the follow-up swarm
`smxrzz8m0`. Paper A (`results/tex/signature-mod8.tex`) records Theorem C1 and its context.

**Settled.**

- **Theorem C1 (Milgram–Nikulin–Wall–Zhu).** Every finite metric group $(A,q)$ is
  $\operatorname{disc}(L)=(A_L,q_L)$ of an even lattice $L$, positive definite if desired, and
  $\sigma(L)\equiv c(A,q)\pmod 8$.
- **Theorem C2 (stable functor).** Localising at $E_8,E_8(-1),U$ gives a monoidal functor
  $F:\mathbf{Met}\to\mathbf{Herm}_{\mathbb C}[E_8^{-1}]$ with $\operatorname{sig}F=c\in\mathbb Z/8$,
  $F(A,-q)=\overline{F(A,q)}$, compatible with condensation; equivalently the Brauer–Wall class of
  the graded Clifford algebra.
- **Theorem C3 (condensation = even overlattice).** For isotropic $K\le A=\operatorname{disc}(L)$,
  $M=\pi^{-1}(K)\subset L^\vee$ is even, $[M:L]=|K|$, $M\otimes\mathbb R=L\otimes\mathbb R$,
  $\sigma(M)=\sigma(L)$ exactly, $\operatorname{disc}(M)\cong K^\perp/K$, and
  $G(q_L)=[M:L]\,G(q_M)$ (the phase $c$ is unchanged).
- **Obstructions.** O1: no additive integer lift $s\equiv c\pmod 8$; O2: no strict anti-isometry
  functor; parity law $c(A,q)\equiv\operatorname{rank}_2(A)\pmod 2$.
- **Non-injectivity (Proposition N).** The order-12 form $(\mathbb Z_2^2\times\mathbb Z_3,
  (1/4,1/4,2/3))$ has $\tau=1$, $c=0$, Witt class of order $4$, positive definite realisation
  $A_1^2\oplus E_6$ (rank 8).
- **Q2 (Kawauchi–Kojima graded realisation), Q3 (2-adic Hermitian/Brown lift), Q4 ($s_{\min}$,
  carry cocycle, defect $\tau$), Q5 (anti-isometry extension)** are answered: the graded phases
  $\sigma_k$ of $\tau_{2^k}$ extend canonically but natural graded families are obstructed (Q2); no
  natural Hermitian/Brown reading lifts all finite quadratic modules, with the exact image computed
  for the trace and even readings (Q3); $s_{\min}\in\{r_0,r_0+8\}$ with the Nikulin boundary bit,
  the carry is a canonical 2-cocycle of order 8 and the defect $\tau$ has a closed formula (Q4);
  anti-isometry extension is governed by $B^\perp$ being real, the minimal failure has order 128,
  and Witt cancellation fails for 2-primary groups (Q5).
- **Q1 (Aut-lift splitting) — partial.** Splitting is proved for $F_1$, the order-12 form, $H_3$,
  $H_5$, the anisotropic $(\mathbb Z/3)^2$ form; for rank-1 lattices, irreducible ADE root lattices,
  $E_8^r$ stabilisation, and the indefinite rank-2 pairs; the Kneser–Eichler structure
  $N=O_\#(L)=P\rtimes V_4$ and the non-abelian $H^1$ profile criterion (§16); the first infinite
  family of surjective non-split extensions $U\oplus\langle16p\rangle$, $p\equiv5\pmod 8$ (§17);
  the $Q=C_2$ and $Q=V_4$ criteria (§18); exponent-2 forms with $|\operatorname{Aut}|=2$ (§19);
  the definite rank-10 and rank-14 $A_1^2{}^\pm$ genera (§20, §22); the indefinite
  $\Delta_3^1,\Delta_3^2$ genera (§21); the definite $\Delta_3^1/\Delta_3^2$ genera in ranks 7, 9,
  15 with the first non-surjective definite class (§23); infinite definite non-surjective families
  in ranks $15+8j$ and $17+8j$ (§24, §27); the rank-17 ADE full-root searches up to determinant
  800 (§26, §27.4); and the definite rank-23 $\Delta_3^2$ full-root $\det R\le512$ layer with the
  nine $E_8$-containing classes (§28).

**New in the follow-up swarm `smxrzz8m0`.**

- **Witt-order stratification and minimal ranks (m2, direction d6).** With
  $W_{\mathrm{pt}}=W_{\mathrm{pt}}(2)\oplus W_{\mathrm{odd}}$ and $w=a\,u+b\,k+w_{\mathrm{odd}}$,
  $\operatorname{ord}(w)=\operatorname{lcm}(\operatorname{ord}_2(a,b),\operatorname{ord}_{\mathrm{odd}})$;
  $\operatorname{ord}(w)=8\iff c$ odd, $\operatorname{ord}(w)=4$ if $c\equiv2\pmod4$, and the ratio
  $\operatorname{ord}_{W}/\operatorname{ord}_{F}$ is at most 4, attained exactly at $c=0$,
  $\operatorname{ord}=4$ (the Proposition N class). Local generator lengths:
  $\ell_2^{\min}=3$ only on $(3,0)=3C_1(1)$ and $(5,0)=3C_1(3)$, $\ell_2^{\min}=2$ on the seven
  nonzero even-$a$ classes, $1$ on six cyclic classes; odd local lengths $\le2$. Minimal
  positive-definite rank $r_{\min}(w)\le10$, sharp: $8$ ($c=0$), $1$ or $9$ ($c=1$, according as
  $w\in R_1$, the rank-one squareclass image $\cong\mathbb Q_{>0}^\times/\mathbb Q^{\times2}$),
  $2$ or $10$ ($c=2$, by an explicit Legendre/2-adic boundary invariant $\varepsilon_2(w)$), and
  $c$ for $c=3,\dots,7$; sharp examples $A_2\oplus D_7$ (rank 9) and $D_4\oplus A_6$ (rank 10).
  Anti-isometry $\Rightarrow 2[A,q]=0\Rightarrow$ Witt order $\le2$ and $c\in\{0,4\}$; the
  converse fails ($(\mathbb Z/9,x^2/9)$ is chiral of order 1; a chiral order-2 class occurs at order
  32). Certified on complete boxes of 64/256/1024/4096 classes and a 260-class census of
  $|A|\le32$.
- **Splitting theorems and a correction to §16.1 (m8, direction d1).** For every prime
  $p\equiv5\pmod8$ and $h\ge2$, $U^h\oplus\langle16p\rangle$ splits: an explicit integral
  involution acts as $d=6p+1$ on $\mathbb Z/16p$ and $-I$ acts as $-1$, giving a section for
  $Q\cong V_4=\{\pm1,\pm d\}$; for $h\ge3$ the lattice is in the Kneser–GHS range. So the
  rank-3 surjective non-split family $U\oplus\langle16p\rangle$ of §17 splits after adding one
  hyperbolic plane. Also $U^3\oplus\langle60\rangle$ (rank 7, in $(K)$, $Q\cong(C_2)^3$) splits
  via the commuting involutions $M_{11},M_{19}$ and $-I$. Finally, the equality
  $P=N\cap SO(L)\cap\ker\operatorname{sn}_{\mathbb R}=SO(L)\cap\ker\operatorname{sn}_{\mathbb Q}=O'(L)$
  quoted in synthesis §16.1(1)/GHS Cor.~1.2 fails under the printed Kneser conditions for
  non-unimodular $L$: an explicit $J_0$ on $5U\oplus U$ has $J_0^2=-I$, $\det J_0=1$,
  $\operatorname{sn}_{\mathbb Q}(J_0)=900=30^2$ (exact reflection factorisation) but acts as
  $\operatorname{diag}(3,2)\ne1$ on $H_5$; extended to $L'=5U\oplus U^2$ (which satisfies the
  printed $(K)$) it lies in $SO\cap\ker\operatorname{sn}_{\mathbb Q}$ but not in $N$. The missing
  local hypothesis is at $p=5$ ($\operatorname{rank}_5(L')=4$); perfectness of $P$ via GHS
  Theorem 1.7 is unaffected.
- **Definite full-root genus classifications and a mass correction (m1, direction d2).**
  Rank 17 ($\Delta_3^1$): exhaustive over all 176 rank-17 ADE types with $\det R=8m^2\le7200$,
  $m\ne16$ — exactly the 14 classes of §26, all with $\det R\in\{8,32,128\}$ (11 split,
  3 non-surjective, 0 surjective non-split), complete for $\det R\le1800$; mass
  $227046931/74044581737398272000$. Rank 23 ($\Delta_3^2$): $\det R\le1800$ (528 ADE types)
  gives 99 classes = §28's 92 plus 7 new at $m=9$ (1), $m=10$ (2), $m=12$ (4); the further
  exhaustive layers $m=18,20,24$ add 3 split classes and $m=14,15,21,25,27,28,30$ none, so
  all 763 ADE types with $m\le30$, $m\ne16$ give exactly 102 classes (71 split,
  31 non-surjective, 0 surjective non-split). The 227-vs-329 count is confirmed (329 ADE types
  with $\det R\le512$). Mass correction: Sage's exact `conway_mass` gives the rank-17 genus
  mass $642332179/74044581737398272000$ (20-digit denominator), not the 21-digit value printed
  in §26/§27.3. Still open here: $m=16$ ($\det R=2048$), $m\ge32$, and non-full-root
  lattices.

- **Sharp minimal-rank theory and the carry defect (m3, direction d7).** With $\ell=\ell(A)$
  the length and the accepted formula $s_{\min}=\hat c(c)+8\tau$,
  $\tau=\lfloor(\ell-\hat c(c))/8\rfloor+1-\mathbf 1_{\{\ell\equiv c\ (8)\}}\varepsilon^+_\ell(A)$:
  $\tau(A)=m\ge1$ forces $8m-7\le\ell(A)\le8m+8$, both endpoints attained; the minimal order is
  $\min\{|A|:\tau(A)=m\}=2^{8m-5}$, attained both by
  $A_m=C_1(1)^{\oplus(8m-6)}\oplus C_1(3)$ and by the boundary-obstructed
  $B_m=C_3(5)\oplus E_1^{\oplus(4m-4)}$; equivalently
  $\tau(A)\le\lfloor(\log_2|A|+5)/8\rfloor$. Condensation $A\to A'=K^\perp/K$ is monotone,
  $s_{\min}(A')\le s_{\min}(A)$, $\tau(A')\le\tau(A)$, with arbitrarily large drop
  ($E_1^{\oplus(4m+4)}$ is metabolic with $\tau=m$). For cyclic $A\ne0$:
  $s_{\min}=1$ or $9$ when $c=1$ (1 exactly for discriminant forms of even rank-one lattices),
  and $\hat c(c)$ otherwise.
- **Rank-4 Kneser–Eichler boundary: exact section counts (m5, direction d3).** Writing
  $L_p=pU$: $L_3\oplus U$ has exactly $\mathbf{28}$ $O(L_3\oplus U)$-conjugacy classes of
  sections ($Q_3=V_4$), with a full trace distribution (fixed-point strata on
  $X_0(3)\times X_0(3)$, 56 lifts $\to$ 28); this confirms the earlier unaccepted count 28 and
  refutes the claims 16 and 49. For $L_5\oplus U$ ($Q_5=D_8$) the report claimed at least
  $\mathbf{6}$ conjugacy classes of sections (improving the accepted bound $\ge3$; refuting 3
  and 4); **this is corrected below (swarm `smxs5rthl`, m4): the exact count is 4** and the six
  matrices collapse to four complements. These are the two
  rank-4 lattices where Kneser–GHS condition (K) fails; Nikulin's bound still gives
  surjectivity and genus uniqueness.
- **Completeness of the graded Gauss-sum invariants and refinement rigidity (m4, direction d5).**
  For a fixed nondegenerate symmetric bilinear form $b$ on a finite abelian $A$, two homogeneous
  quadratic refinements $q,q'$ are isometric iff $c(A,q)=c(A,q')\in\mathbb Z/8$ (refinement
  rigidity: $q'=q+\lambda_\alpha$ with $\alpha\in A[2]$,
  $\tau_1(q+\lambda_\alpha)=e^{-2\pi i q(\alpha)}\tau_1(q)$ shifts $c$ by $-8q(\alpha)$, and
  $q(\alpha)=0$ yields the transvection $\tau_\alpha\in\operatorname{Aut}(A,b)$ with
  $q'=q\circ\tau_\alpha$). Hence $(A,b,c)$ determines $(A,q)$. Consequently, for $2$-primary
  forms $(\text{group type},\sigma_0,\sigma_1,\sigma_2,\ldots)$ is a complete invariant
  (Kawauchi–Kojima/Miranda for the polar form, then refinement rigidity), and $\sigma_0$ cannot
  be dropped ($C_1(1)$ vs $C_1(3)$; $E_1$ vs $F_1$). Over general finite metric groups the
  $2$-power sequence is *not* complete: for every odd prime $p$ and even $e\ge2$,
  $O(p,e,1)=(\mathbb Z/p^e,x^2/p^e)$ and $O(p,e,u_p)$ ($u_p$ a quadratic non-residue) are
  non-isometric with $\theta_{2^k}=0$ for all $k\ge0$ (smallest case $O(3,2,1)$ vs $O(3,2,2)$),
  and even-exponent odd-primary blocks are invisible to the whole $2$-power sequence. Adding
  the odd-prime higher Gauss sums $\theta_n(A,q)$ (phase of $\tau_n(q)=\sum_a e^{2\pi i n q(a)}$,
  $\theta_{2^k}=\sigma_k$, $\theta_1=c$) gives a complete invariant of all finite metric groups,
  periodic modulo $2\exp(A)$. Certified: 201 $2$-primary classes through order 64
  ($1,2,9,12,30,48,99$) with no collision, all 166 metric groups of order $\le24$, and odd-prime
  enumeration for $p=3,5,7$.

- **Definite no-go for the Aut-lift in ranks $\le 3$ (m7, direction d4).** For a positive
  definite even lattice $L$ of rank $n\le3$, $\pi_L:O(L)\to\operatorname{Aut}(A_L,q_L)$
  surjective implies it splits; equivalently there is no definite even lattice of rank $\le3$
  whose Aut-lift is surjective and non-split (the indefinite family $U\oplus\langle16p\rangle$
  of §17 is rank $3$, signature $(2,1)$). Proof: rank 1 is direct ($O(L)=\{\pm I\}$); rank 2
  uses the rational-cosine restriction $SO(L)$ cyclic of order $n\in\{2,4,6\}$, excludes
  $C_4,C_6$ by a conjugation reflection, $D_6$ splits all quotients, and the only non-split
  quotient $D_4/\langle r^2\rangle$ is impossible since $O_\#=\langle -I\rangle$ would force
  $A_L$ exponent $2$, hence $L=A_1^2$ where $O_\#$ has order $4$; rank $3$ uses
  $O(L)=SO(L)\times\langle-I\rangle$, the list of subgroups of $SO(3)$ with element orders in
  $\{1,2,3,4,6\}$, a GAP check that every quotient of $H_0\times C_2$ splits for the nine
  order-$4$-free $H_0$, and the classification of rank-3 lattices with an order-$4$ isometry
  as $L_1(a,c)=\operatorname{diag}(2a,2a,2c)$ or $L_2(a,e)$ with Gram matrix
  $\begin{pmatrix}2a&0&a\\0&2a&a\\a&a&a+e\end{pmatrix}$, whose $O(L)$ is $S_4\times C_2$ (all
  quotients split) or $D_4\times C_2$ with $O_\#$ never one of the two dangerous kernels
  $\langle r^2\rangle$, $\langle r^2,z\rangle$. Certificates: exhaustive rank-3
  $\det\le64$ ($90$ classes, $67$ surjective all split), rank-4 $\det\le16$ ($9$ classes,
  all split), full-root ADE ranks $2$–$10$, $\det\le32$ ($106$ surjective, all split);
  rank $\ge4$ remains open.

- **Exact $2$-primary censuses through order 2048 and the minimal order of $\tau=2$ (m6,
  direction d8).** The number of isometry classes of $2$-primary finite metric groups of order
  $2^e$, $e=0,\dots,11$, is $1,2,9,12,30,48,99,150,281,\mathbf{416},\mathbf{715},\mathbf{1046}$
  (new: 416 at order 512, 715 at 1024, 1046 at 2048), proved by an explicit rule-closure
  certificate (1853 isometry matrices; every value-distribution bucket is a single connected
  component under certified isometries). For every $2$-primary form of order $\le2048$ the
  isometry class is determined by $(\text{group type},N_q)$ and by
  $(\text{group type},(\sigma_k)_{k\ge0})$, while $(\sigma_k)_{k\ge1}$ alone is not complete:
  $C_1(1)\oplus C_r(1)$ and $C_1(3)\oplus C_r(1)$ ($r\ge2$) share group type and tail but have
  $c=2$ vs $0$ (140 collision groups at order 512, 51/98/253/359 at orders 128/256/1024/2048).
  The first occurrence of the carry defect $\tau=2$ (equivalently $s_{\min}=17$) is at order
  $2048$, exactly for $C_1(1)^{\oplus10}\oplus C_1(3)$ (realised by the rank-17 lattice
  $A_1^{10}\oplus E_7$) and $C_3(5)\oplus E_1^{\oplus4}$; every form of order $<2048$ has
  $\tau\le1$, $s_{\min}\le16$ (orders 512, 1024 by census; order 1536 by the $832$-class
  product argument). Distributions: $\tau=0^{252}1^{164}$ (512), $0^{401}1^{314}$ (1024),
  $0^{564}1^{480}2^2$ (2048); boundary failures $22,49,56$; maximal $s_{\min}$ $15,16,17$.

**New in the next swarm `smxs5rthl`.**

- **First definite surjective non-split Aut-lift classes (m6, direction d8).** Definite examples
  exist beyond the rank $\le3$ no-go: for $R=A_9\oplus A_9$ and
  $u=2w_1+4w_1'\in R^\vee$ ($w_1,w_1'$ the first fundamental weights, $u^2=18$), the even
  overlattice $L=R+\mathbb Z u$ is positive definite of rank $18$ and determinant $4$, with
  $A_L\cong A_1^2{}^+$ (values $0,\frac14,\frac14,\frac12$, $|\operatorname{Aut}(A_L,q_L)|=2$),
  $O(L)=W(A_9)^2\rtimes C_4$ of order $4(10!)^2$,
  $O_\#(L)=W(A_9)^2\rtimes\langle -I\rangle$, $\pi_L$ surjective, and the extension non-split
  (every element of $O(L)\setminus O_\#(L)$ has $S$-part $at$ or $bt$ with square
  $ab=-I\neq1$, so there is no involution outside $O_\#(L)$). The same mechanism gives an
  infinite family: for every $m>2$ with $k^2\equiv-1\pmod m$, $R=A_{2m-1}\oplus A_{2m-1}$,
  $u=2w_1+2k\,w_1'$, $L_{m,k}=R+\mathbb Z u$ is positive definite even of rank $4m-2$ and
  determinant $4$, with $A_L=A_1^2{}^+$ ($m$ odd) or $A_1^2{}^-$ ($m\equiv2\pmod4$),
  $O(L)\cong W(R)\rtimes C_4$, $\pi_L$ surjective and non-split. Smallest member $m=5$, $k=2$
  (rank $18$); further ranks $38,50,66,78,\dots$ (25 members verified for $m\le120$). This
  settles the existence half of the definite rank $\ge4$ question affirmatively: no definite
  no-go theorem can hold.

- **Rank-16 definite surjective non-split example (m7, direction d3).** Let $R=A_4^{\,4}$ and
  $x=(\frac35,\frac15,\frac45,\frac25;\frac15,\frac25,\frac35,\frac45;\frac15,\frac25,\frac35,\frac45;\frac25,\frac45,\frac15,\frac35)\in R^\vee$
  ($x^2=4$, isotropic class of order 5). Then $L=R+\mathbb Z x$ is positive definite even of
  rank $16$, determinant $25$, root system exactly $A_4^{\,4}$ (80 roots),
  $A_L\cong(\mathbb Z/5)^2$ with $|\operatorname{Aut}(A_L,q_L)|=8$ ($D_8$), $\pi_L$ is
  surjective and non-split: $O(L)=W(A_4)^4\rtimes S$ with
  $S=\operatorname{Stab}_{\operatorname{Out}(A_4^4)}(H)\cong\mathrm{SmallGroup}(16,3)\cong
  (C_4\times C_2){:}C_2$ of order $16$, kernel $K\cong C_2$; a section would force
  $S\cong C_2\times D_8$, but $S$ has 7 involutions and 8 elements of order 4 while
  $C_2\times D_8$ has 11 and 4 (GAP complement classes empty);
  $|O(L)|=16(5!)^4=3\,317\,760\,000$. Uniqueness in the $A_4^4$ layer: of the 36 isotropic
  order-5 subgroups of $A_R$, 24 are full-root and form a single $\operatorname{Out}(R)$-orbit.
  A bounded scan of full-root ADE lattices in ranks 5–14 found no further surjective
  non-split class. This improves the definite rank 18 example above to rank 16.

- **The $m=16$ layer: rank-17 classification complete, 17 new rank-23 classes (m8, direction
  d1).** For rank 17 $\Delta_3^1$, the 13 ADE types with $\det R=2048$ have $297\,477$ totally
  isotropic order-$16$ subgroups $H\le A_R$ ($297\,429$ with $H^\perp/H\cong\Delta_3^1$) and
  none with $H\cap S_R=\varnothing$: the $m=16$ layer is empty, so the rank-17 full-root
  classification is complete for all $m\le30$ ($\det R\le7200$) — the same 14 classes
  ($11$ split, $3$ non-surjective, $0$ surjective non-split). For rank 23 $\Delta_3^2$, the
  86 ADE types with $\det R=2048$ have $1\,231\,278$ isotropic order-$16$ subgroups
  ($1\,223\,094$ with quotient $\Delta_3^2$), $38\,800$ full-root, occurring in six ADE types
  and forming 17 $\operatorname{Out}(R)$-orbits: exactly 17 new classes ($10$ split,
  $7$ non-surjective, $0$ surjective non-split), with explicit Gram matrices and sections.
  Combined with m1's 102 classes this gives 119 full-root rank-23 classes for all $m\le30$
  ($81$ split, $38$ non-surjective, $0$ surjective non-split), mass
  $148186511646980101/3818664606301630112150323200000$. Two independent enumerations
  (canonical DFS and BFS) agree on all 99 types; full reproduction script passes.

- **Exact section count for $L_5\oplus U$: 4, correcting the earlier $\ge6$ (m4, direction d4).**
  With $L=5U\oplus U$, $A_L\cong H_5$ and $Q_5=\operatorname{Aut}(A_L,q_L)\cong D_8$, the map
  $\pi_L:O(L)\to Q_5$ is surjective and $L$ has exactly **4** $O(L)$-conjugacy classes of
  complements (sections). The proof uses $O(L)=P\rtimes K_0$ with
  $P=(\Gamma_0(5)\times\Gamma_0(5))/\{\pm(I,I)\}$, $K_0\cong C_2^3$: a complement is
  determined by a cyclic $C=\langle x\rangle$ of order 4 mapping onto the rotation subgroup
  $\langle d\rangle\subset D_8$ and an involution $y\notin G^+$ with $yxy^{-1}=x^{-1}$; the
  rotation subgroups fall into three $G$-orbits (types $k=1,\tau,\rho\tau$; type $\rho$ is
  empty), contributing 2 (Type I: the equation $B_2\varphi(B_2)=I$ reduces to binary forms of
  discriminants $20$ and $5$, both narrow class number 1, giving the two orbits
  $B_2=I,B_b$) $+1+1=4$. The correction: the six matrices of the earlier `smxrzz8m0` m5
  certificate have $y_1=x y_0$ and $y_3=y_2 x$, hence they give only four distinct
  complements $\langle x,y_0\rangle=\langle x,y_1\rangle$ and
  $\langle x,y_2\rangle=\langle x,y_3\rangle$; the exact count is 4, not $\ge6$.

- **Carry defect, mixed-prime incompleteness, and $N_q$-completeness through $2^{16}$ (m5,
  direction d5).** (1) For every $r\ge1$, $\min\{|A|:\tau(A)=r\}=2^{8r-5}$, attained exactly
  by $Q_r=C_1(1)^{\oplus(8r-6)}\oplus C_1(3)$ and
  $B_r=C_3(5)\oplus E_1^{\oplus(4r-4)}$ (first $\tau=3$ at $2^{19}=524288$; exactly two
  classes at the minimal order). (2) The Kawauchi–Kojima sequence is not complete for mixed
  primes: $(\mathbb Z/15,8x^2/15)$ and $(\mathbb Z/15,x^2/15)$ are non-isometric but both
  have $\sigma_k=2$ for all $k\ge0$; more generally $O(p,1,1)\oplus O(q,1,1)$ and
  $O(p,1,u)\oplus O(q,1,v)$ for distinct primes $p,q\equiv3\pmod 8$ and nonsquares $u,v$
  have $\sigma_k=4$ for all $k$. (3) $N_q$ determines each primary component distribution
  (CRT/Fourier), so global $N_q$-completeness is equivalent to $p$-primary completeness for
  every $p$; odd $p$-primary forms are complete for all orders (recovering $(n_k,D_k)$ from
  the Gauss sums $G(p^j)$). (4) All $2$-primary forms of order $\le2^{16}$ are determined by
  $(A,N_q)$: class counts $1,2,9,12,30,48,99,150,281,416,715,1046,\mathbf{1703},
  \mathbf{2460},\mathbf{3847},\mathbf{5474},\mathbf{8274}$ for $e=0,\dots,16$ (1935
  certified isometry rules). Hence $N_q$ determines every finite metric group whose
  $2$-primary part has order $\le2^{16}$ (odd part arbitrary).

- **Indefinite rank-4 surjective non-split example: $U(2)\oplus U(2)$ (m1, direction d7).** Let
  $L=2\cdot(M_2(\mathbb Z),\det)\cong U(2)\oplus U(2)$, rank 4, signature $(2,2)$, determinant
  $16$. Then $A_L\cong H_2^2=((\mathbb Z/2)^4$, values $0^{10},(\frac12)^6)$ with
  $|\operatorname{Aut}(A_L,q_L)|=|O^+(4,2)|=72$; $O(L)=\Gamma$ is generated by
  $X\mapsto AXB$ and $X\mapsto AX^{\mathsf T}B$ with $A,B\in\mathrm{GL}_2(\mathbb Z)$,
  $\det A\det B=1$; $\pi_L$ is surjective ($|\Gamma_2|=72$) and the extension is non-split:
  the exact mod-8 quotient has $|\Gamma_8|=147456$, $|K_8|=2048$, and GAP finds no complement
  to $K_8$ in $\Gamma_8$ (also none at modulus $16$). This gives a surjective non-split
  Aut-lift in indefinite rank $4$, alongside the definite rank-18 family above.

- **Complete definite rank-17 classification and rank-23 mass obstruction (m2, direction d9).**
  Positive-definite even lattices of rank $17$ with $A_L\cong\Delta_3^1$ form exactly
  $\mathbf{20}$ isometry classes (all $\det L=8$): $14$ full-root, $5$ with root rank $16$,
  and $1$ with root rank $15$ ($A_9\oplus E_6$ with complement
  $\begin{pmatrix}4&6\\6&24\end{pmatrix}$); there is no rootless class and the minimum root
  rank is $15$. Completeness is by the exact mass identity
  $\sum 1/|O(L)|=642332179/74044581737398272000=\mathrm{conway\_mass}$ and pairwise
  non-isometry. Splitting: $15$ split (explicit integral involution sections) and $5$ are
  non-surjective; no surjective non-split class occurs. Consequently the definite rank-17
  $m=16$ and all higher full-root layers contribute no class (agrees with m8). For rank 23:
  every class satisfies $|O(L)|\ge633622$ (mass bound), an explicit class with root system
  $A_1^7$ (14 roots, rootless complement of rank 16 and determinant 256) has
  $|O(L)|=330301440$; Kneser searches over $23\,000$ steps reached root count 14 but no
  rootless class — the existence of a rootless rank-23 class remains open.

**New in the swarm `smxs8vb3e`.**

- **Strict obstructions, stable functor, and minimal graded condensation failures (m4,
  direction d4).** (1) No additive integer signature $s(A\oplus B)=s(A)+s(B)$ with
  $s\equiv c\pmod 8$: for $x=(\mathbb Z/3,x^2/3)$ and $y=(\mathbb Z/3,2x^2/3)$ one has
  $c(x)=2$, $c(y)=6$, but $x\oplus x\cong y\oplus y$ via
  $M=\begin{pmatrix}1&1\\1&2\end{pmatrix}$, $M^{\mathsf T}M\equiv2I\pmod3$, giving
  $2s(x)=2s(y)$ against $s(x)-s(y)\equiv4\pmod 8$. No strict
  anti-isometry-compatible integer signature either: $F_1=D_4$ has $q=-q$ and $c=4$, forcing
  signature $0$. (2) After localizing at $E_8$ the stable mod-8 signature functor is
  monoidal, conjugation-, anti-isometry- and condensation-compatible. (3) For odd-order forms
  every $\sigma_k$ is condensation-invariant, so all graded obstructions are purely
  $2$-primary. (4) $\sigma_1$ carries no extra invariant: $\sigma_1\equiv c\pmod 4$ when
  finite, and all values in each $c$-fibre are condensation-equivalent. (5) Exact minimal
  orders of condensation failures: $m_1=4$, $m_2=8$, $m_k=2^k$ ($k\ge3$), and finite-finite
  $n_1=16$, $n_k=2^{k+1}$ ($k\ge2$), with explicit chains
  ($C_1(1)\oplus C_1(3)\to0$, $F_2\to0$, $C_{k+1}(1)\to C_{k-1}(1)$, …). (6) For every
  $k\ge1$ the condensation comparisons generate the universal relation on
  $\mathbb Z/8\cup\{\infty\}$: no non-constant condensation-invariant of $\sigma_k$ exists
  and no graded stable category with condensation isomorphisms can realise $\sigma_k$.
  (7) $E_8/U$ stabilisation leaves the discriminant form, all $\sigma_k$, the mod-8 signature
  and both strict obstructions unchanged, so it does not remove the graded obstruction.

- **The rank-4 boundary family $pU\oplus U$: splitting exactly for $p\in\{2,3,5,7,13\}$ (m5,
  direction d3).** For every prime $p$, $L_p\oplus U\cong L^{(p)}=\{X\in M_2(\mathbb Z):
  p\mid X_{22}\}$ with $q=\det$ has $A_L\cong H_p=((\mathbb Z/p)^2,xy/p)$,
  $Q_p=\operatorname{Aut}(H_p)\cong D_{2(p-1)}$ ($C_2$ at $p=2$), and $\pi_L$ is surjective;
  $O(L^{(p)})=P\rtimes K_0$ with $P=(\Gamma_0(p)\times\Gamma_0(p))/\{\pm(I,I)\}$ and
  $K_0\cong C_2^3$. The Aut-lift splits iff $p\in\{2,3,5,7,13\}$: a section provides an
  element of order $p-1$ in $G^0=G/\langle -I\rangle$, whose finite-order elements have order
  dividing $12$ (because $P\Gamma_0(p)\le PSL_2(\mathbb Z)\cong C_2*C_3$ has torsion orders
  $1,2,3$), forcing $p-1\mid24$; explicit integral sections exist for the five remaining
  primes. Hence for every prime $p\notin\{2,3,5,7,13\}$ (from $p=11$ on) $L_p\oplus U$ is a
  rank-4 indefinite surjective non-split lattice with exactly $0$ section classes — an
  infinite family. Exact counts: $p=3$: 28, $p=5$: 4 (accepted); certified lower bounds:
  $p=7$ at least 4 (trace-multiset buckets among 696 sections), $p=13$ at least 1, $p=2$ at
  least 1; exact counts for $p=2,7,13$ remain open.

- **Stable Witt theory, local metabolic criterion, and new empty full-root layers (m8,
  direction d8).** (1) In $W_{\mathrm{pt}}=\bigoplus_p W_{\mathrm{pt}}(p)$ the pair
  $(c_p,\pi_p)$ with $\pi_p=v_p(|A_p|)\bmod 2$ is injective on $W_{\mathrm{pt}}(p)$, with
  images $\mathbb Z/8\times\mathbb Z/2$ ($p=2$), $\{(0,0),(2,1),(4,0),(6,1)\}$
  ($p\equiv3\bmod4$, $W_{\mathrm{pt}}(p)\cong\mathbb Z/4$) and
  $\{(0,0),(0,1),(4,1),(4,0)\}$ ($p\equiv1\bmod4$, $(\mathbb Z/2)^2$); hence
  $[A,q]=[B,q']$ in $W_{\mathrm{pt}}$ iff all $c_p$ and order parities agree.
  $\ker c\cong\mathbb Z/2\oplus W_{\mathrm{odd}}$. (2) **Metabolic criterion:** $(A,q)$ is
  metabolic (admits a Lagrangian) iff $c_p(A,q)=0$ and $|A_p|$ is a square for every prime
  $p$ — equivalently its $W_{\mathrm{pt}}$-class is zero (no stable-vs-metabolic gap). (3)
  Global $c=0$ is weaker: the smallest non-metabolic $c=0$ form is $O(5,1,1)$ (order 5); the
  smallest with square order is $F_1\oplus O(3,1,1)^2$ (order 36, local phases $4+4$). (4)
  $3$-primary counts $A(e)=\sum_{\lambda\vdash e}2^{\ell(\lambda)}$ and explicit $M(e)$:
  $1,2,4,8,14,\dots$ and $1,0,3,0,9,0,24,0,57,\dots$. (5) Census checks: $2$-primary
  $(A_2,M_2)$ through $2^{10}$ = $(1,1),(2,0),(9,2),\dots,(715,109)$; among the 1179 metric
  groups of order $\le100$: 166 with $c=0$, 58 metabolic, 24 chiral metabolic. (6)
  **Gluing obstruction:** for an even lattice $L$ overlattice of $R\oplus T$,
  $[A_R]+[A_T]=[A_L]$ in $W_{\mathrm{pt}}$; for a full-root rank-23 $\Delta_3^2$ lattice
  this forces $c_2(A_R)=7$ and $c_p(A_R)=0$ for all odd $p$. Of the 7728 rank-23 ADE types,
  1263 have $\det R=8m^2$ and 828 pass; the empty layers are
  $m\in\{7,11,14,21,28,35,42,56,63,75,84,112,135,240,243,432,768\}$ — the last twelve
  ($m\ge35$) are new empty $m\ge32$ layers. Analogous empty layers occur for ranks
  17, 15, 9, 7.

**Still open.** A general splitting criterion for the Aut-lift (the non-abelian
$H^2(Q,P_u)$ obstruction); exact section counts for $pU\oplus U$ at $p=2,7,13$; the minimal
definite rank of a surjective non-split Aut-lift
(ranks $\le3$ are excluded; the first definite examples are at rank $16$; ranks $4$–$15$ and
larger determinants remain open) and a classification
of definite surjective non-split classes; the complete
definite rank-23 genus classification (rank 17 is now complete: 20 classes; for rank 23
$m\ge32$ and non-full-root/rootless lattices remain open — the Witt obstruction rules out
the twelve further $m\ge32$ layers
$35,42,56,63,75,84,112,135,240,243,432,768$ — while the full-root layers are complete
through $m\le30$);
a
natural graded family of Hermitian/Krein lattices realising $(\sigma_k)$ (the all-prime
sequence $(\theta_n)$ is complete, and the $2$-power sequence is complete on $2$-primary
forms, but it is not complete for mixed primes — order $15$ is the smallest failure — and the
condensation-compatible, equivariant functorial realisation remains obstructed; m4 now
proves the strict integer-signature obstructions, the stable mod-8 functor, the odd-primary
invariance, the exact minimal condensation-failure orders and the universal collapse of every
$\sigma_k$, $k\ge1$); and
completeness of $N_q$ for $2$-primary groups of order $\ge2^{17}$ (conjecturally complete;
mixed-prime $N_q$-completeness reduces to it).

## 7. Update (18 December 2026): answers to the open questions of §4 (swarm `smxshs6e8`)

Swarm `smxshs6e8` was started on the six bridge questions of §4 and on the "Still open"
list at the end of §6. First accepted result (m1, direction d3): **centre factor-swap
signature (reality.tex item 11 / §4 Q5)** answered.

* **Theorem (all product-form factor swaps).** Let $\mathcal C$ be a UMTC and
  $g\in\operatorname{Aut}^{\mathrm{br}}(\mathcal C)$. On
  $\mathbb Z(\mathcal C)=\mathcal C\boxtimes\mathcal C^{\mathrm{rev}}$ put
  $\sigma_g(a,b)=(g^{-1}b,ga)$. Then $\sigma_g$ is an anti-braided involution and for
  every tuple of $\sigma_g$-fixed simples $X_i=(a_i,ga_i)$ one has
  $\dim V=M^2$, $\operatorname{Tr}U=M$ on
  $V=\operatorname{Hom}(\mathbf 1,X_1\otimes\dots\otimes X_n)$, where
  $M=\dim\operatorname{Hom}_{\mathcal C}(\mathbf 1,a_1\otimes\dots\otimes a_n)$;
  hence $(p,q)=\bigl(M(M+1)/2,\,M(M-1)/2\bigr)$. Taking $g=\mathrm{id}$ and
  $a_1=\dots=a_n=a$ is Corollary `cor:centresig`.
* **What the factor-swap signature detects.** It is determined by $M$ alone (hence by the
  fusion ring), is positive semidefinite (zero iff $M=0$, positive definite iff $M=1$,
  indefinite iff $M\ge2$), and detects neither chirality, nor fusion multiplicities beyond
  $M$, nor Frobenius–Schur indicators. Explicit same-fusion-ring examples: on
  $A=\mathbb Z_2^2$, $q_{\mathrm{ch}}=(x^2+y^2)/4$ (chiral, no anti-isometry, global
  FS indicators $1,0,1,4,1,0$) and $q_{\mathrm{hyp}}=xy/2$ (non-chiral, indicators
  $1,4,1,4,1,4$) have identical factor-swap signatures; Ising ($\sigma$, $n=4$: $M=2$)
  and Fibonacci ($\tau$, $n=4$: $M=2$) both give $(3,1)$ despite different fusion rings.
* **Coherence $\alpha$.** For fixed $\sigma$ the operator $U$ on $V$ is independent of
  $\alpha$ (which only enters $U^2=\prod_i\alpha_{a_i}=1$): in the toric code all four
  Kramers characters give the same $(1,0)$/$(0,0)$ signatures while
  $Z(\mathbb{RP}^4)=+1,+1,+1,-1$.
* **Other $\mathbb Z_2^T$ structures.** For an involution $\pi$ permuting factors, the
  trace of $U$ is $\prod_{\text{2-cycles}} d_c\cdot\prod_{\text{fixed }k}\operatorname{Tr}A_k$;
  free factor permutations always give the $M(M\pm1)/2$ family, while fixed factors can
  give negative signatures. For the canonical time-reversal $\tau_T$ on a double $D(G)$,
  a self-dual simple $X=(1,\pi)$ gives $V$ 1-dimensional and $U=\nu_\pi$ (the
  Frobenius–Schur indicator): for $G=Q_8$ and $\pi$ the 2-dimensional Pauli
  representation $\nu=-1$ and the signature is $(0,1)$, against $(1,0)$ for $\pi$ trivial.
  On the same centre $\mathbb Z(D(Q_8))$, the factor swap $\tau_0$ gives $(1,0)$ while
  $\tau_T\boxtimes\tau_T$ gives $(0,1)$ on 1-dimensional fixed spaces.
* **Remaining open.** A classification of all $\mathbb Z_2^T$ structures on
  $\mathbb Z(\mathcal C)$ and of the full multiset of signatures; whether a
  non-factor-permutation structure can detect fusion multiplicities beyond signed
  fixed-point counts or chirality beyond the fusion ring.

Report and exact scripts: `.ultramath/smxshs6e8/m1/report.md`, `verify.py`, `verify.out`
(the script reproduces `verify.out` byte-identically).

## 8. Update (18 December 2026): further answers from swarm `smxshs6e8` (open questions)

Three more results were accepted after verification (in the same swarm that produced §7).

### 8.1 Anti-isometry extension / realification (reality.tex item 8, §4 Q2) — m3

The criterion (`thm:q5crit`: an anti-isometry of $B$ extends iff $C=B^\perp$ is real) and
the minimal failure order $128$ (`thm:q5min`) are re-proved; the order-128 classification
is extended from $2$-primary to all finite metric groups and proved without enumeration
($B\in\{C_1(1)\oplus C_2(3),\,C_1(1)\oplus C_2(7)\}$, $C\in\{C_1(1)\oplus C_3(3),\,C_1(3)\oplus C_3(1)\}$
with ambient classes $A_+$ ($c=4$) and $A_-$ ($c=0$)). New:

* **Realification theorem.** $C$ admits a real $B$ with $B\oplus C$ real iff $C_{\rm odd}$ is
  real and $c(C_2)\in\{0,4\}$; for $2$-primary $C$ iff $c(C)\in\{0,4\}$ iff $2[C]=0$ in
  $W_{\rm pt}(2)$. The Witt condition $2[C]=0$ is not sufficient in general:
  $C=O(3,1,1)\oplus O(3,3,1)$ (order $81$, $c=4$) is chiral, hence not realifiable.
* **Restricted classes.** No failure if $B$ or $C$ is cyclic, $C$ homogeneous, or $B_2$ /
  $C_2$ has at most one cyclic block; minimal defects $|A|=128$, $|B|=8$, $|C|=16$;
  homogeneous $B$: $256$; $|\operatorname{occ}(B)|\le1$: $256$; metabolic $B$: $256$;
  metabolic $C$: $128$; same abstract group type $B\cong C$: $2^{16}$. Two-run formula
  $m(C)=2^{\sigma}$ (gap length even) or $2^{\sigma+b}$ (odd).
* **Lagrangian case.** Minimal odd order of a Lagrangian failure is $25$
  ($(\mathbb Z_{25},a^2/25)$); order $9$ does not fail; the order-$16$ example $E_2$ is
  re-verified. Certificates: 351-class $2$-primary census $\le128$; block-multiset scan
  $|A|\le256$.

### 8.2 General splitting criterion for the Aut-lift (Open Question 6, "Still open") — m2

* **Eilenberg–MacLane form of the obstruction.** For perfect $P\triangleleft E$, extensions
  with fixed outer action $\theta:Q\to\operatorname{Out}(P)$ form a torsor under
  $H^2(Q,Z(P)_\theta)$; a split extension exists iff $\theta$ lifts through
  $\operatorname{Aut}(P)\to\operatorname{Out}(P)$. $Z(P)=1$ alone does not force
  splitting: $1\to A_6\to\operatorname{Aut}(A_6)\to V_4\to1$ is non-split although
  $H^2(V_4,1)=0$.
* **Kneser–GHS range (K).** For $P=O'(L)$ one has $Z(P)\subseteq\{\pm I\}$, with
  $Z(P)=1$ unless $A_L$ is $2$-elementary and the signature has both entries even. The
  Aut-lift $\pi:G\to Q$ splits iff for some profile $u\in\operatorname{Hom}(Q,V_4)$ the
  outer action on the graph $\Gamma_u\cong Q$ lifts to $\operatorname{Aut}(P)$; in the
  exceptional $Z(P)=C_2$ case there is a residual class in $H^2(Q,C_2)$ (automatic for
  $Q$ of odd order).
* Explicit cyclic criterion $N_\theta(p)=g^{-m}$ (proof of synthesis §16.2) and $V_4$
  relator criterion. Certified examples: $D_8$ vs $Q_8$ with $P=C_4$; $2.S_5$ non-split;
  $U(2)\oplus U(2)$: the mod-8 quotient $\Gamma_8\to O^+(4,2)$ is non-split globally
  but splits over both Sylow subgroups and on abelianisations (a global $2$-cocycle).

### 8.3 Two-primary anti-involution criterion (reality.tex item 10, §4 Q4) — m6

* **Order-1024 census.** Among the 715 classes, 71 are real, 53 admit an anti-involution
  and 18 do not (explicit list); reproduces 64: 15/17 and 256: 30/37.
* **Single blocks and pairs.** $E_r$ has an anti-involution for all $r$; $F_r$ iff $r\le2$;
  for $r\ge3$, $C_r(a)\oplus C_r(b)$ is real iff $a+b\equiv0\pmod4$ and admits an
  anti-involution iff $a+b\equiv0\pmod8$. Hence $F_r$ ($r\ge3$) and
  $C_r(1)\oplus C_r(3)$ ($r\ge3$) are infinite families of real square-order $2$-primary
  forms with no anti-involution.
* **Positive criterion.** Every real square-order $2$-primary form whose blocks all have
  exponent $\le2$ (group exponent dividing $4$) admits an anti-involution (zero-sum atom
  decomposition, 23 certified square atoms, doubling lemma).
* **Failure of truncation.** $F_2\oplus F_5$ (order $16384$) has no anti-involution although
  its clamp-to-4 form $F_2\oplus F_4$ does.
* Complexity: the decision problem is in NP (no NP-hardness proved); mixed-exponent criterion
  and the order-4096 census remain open.

## 9. Update (18 December 2026): QSVD Schmidt spectra and the exact section counts for $pU\oplus U$ (swarm `smxshs6e8`)

Two more results accepted after verification (same swarm).

### 9.1 QSVD Schmidt spectra (reality.tex item 12, §4 Q6) — m7

* **Reversal no-go (Theorem A, corrected).** If the tuple satisfies $R^{a_i a_{i+1}}_c =
  R^{a_{i+1}a_i}_c$ for all $i,c$ (in particular for repeated-anyon tuples $a_1=\dots=a_n$,
  pointed categories, and all Ising/Fibonacci tuples in the standard gauge), then
  $\rho_{\mathcal C^{\rm rev},\mathbf a}(\beta)=\rho_{\mathcal C,\mathbf a}(\iota_n(\beta))$
  with $\iota_n(s_i)=s_i^{-1}$ a length-preserving bijection of $B_n$; the braid orbit and
  every length-filtered Schmidt-spectrum multiset are identical for $\mathcal C$ and
  $\mathcal C^{\rm rev}$. Without the hypothesis the matrix identity fails:
  Proposition A2 gives $D(S_3)$, $X=(1,\mathrm{sign})$, $Y=(C_2,\mathrm{triv})$,
  $Z=X\otimes Y=(C_2,\mathrm{sign})$ with $\theta_Z=-1$, $R^{XY}_Z=+1$, $R^{YX}_Z=-1$,
  where $\rho_{C^{\rm rev}}(s_1)=-1\ne1=\rho_C(\iota(s_1))$; mixed-tuple chirality
  detection is left open.
* **Doubling no-go (Theorem B).** For every UMTC and tuple,
  $\mathcal C\boxtimes\mathcal C^{\rm rev}$ with $(\mathbf a,1,\dots,1)$ has the same
  braid matrices as $\mathcal C$ with $\mathbf a$; reality is invisible to all
  Schmidt-spectral statistics.
* **Density (Theorem C).** Fibonacci $B_4$: projective image dense in $PU(2)$, so
  $t(\beta)$ is dense in $[0,1]$, gap infimum $0$; exact values
  $t=5.3961536\cdot10^{-11}$ ($n=90481$) and $6.4566356\cdot10^{-12}$ ($n=311219$)
  from powers of $s_1s_2^{-1}$.
* **Clifford quantization (Theorem D).** Ising $B_4$: image is the one-qubit Clifford
  group of order $192$; spectra only $\{1,0\}$ or $\{\tfrac12,\tfrac12\}$
  (counts $64/128$, $t$-values $32/128/32$); Ising $B_6$: two-qubit Clifford,
  $755/26$ over the $781$ words of length $\le4$.
* **Finite precision / complexity (Proposition E).** Additive-error estimates cannot
  distinguish the $\varepsilon$-close spectra; classical exact cost $O(Ld^3)$; QSVD is
  approximate and cannot certify exact rank or order.

Scripts: `run_all.sh` reproduces all numbers.

### 9.2 Exact section counts for $pU\oplus U$ at $p=2,7,13$ (Open Question 7 / "Still open") — m8

The number of $O(pU\oplus U)$-conjugacy classes of sections of $\pi_p$ is

| $p$ | 2 | 3 | 5 | 7 | 13 | $\ge17$ |
|---|---:|---:|---:|---:|---:|---:|
| classes | **6** | 28 | 4 | **10** | **2** | 0 |

The new values $p=2$: $6$, $p=7$: $10$, $p=13$: $2$ settle the question completely
($p=3,5$ and non-splitting for $p\ge17$ were known). Method: $G_p=P\rtimes K_0$ with
$P=(\Gamma_0(p)\times\Gamma_0(p))/\{\pm I\}$, $K_0=C_2^3$, $\pi_p(A,B)=
\mathrm{diag}(\chi^{-1},\chi)$, $\chi=A_{22}B_{22}$; for a complement $H$,
$x=s_H(t(g)^{-1})$ with $C_H=H\cap P=\langle x\rangle$, and solving $y^2=1$,
$(yx)^2=1$ exactly (Gröbner bases over $\mathbb Q$, class numbers $h(8)=h(-8)=1$, narrow
class number $2$ of discriminant $28$) modulo explicit normalizers gives $6$, $10$, $2$
classes. Certificates: `final2.py`, `final7.py`, `final13.py`, `normalizer_check.sage`,
`check_delta_minus_run.sage`, `enum_elliptic2.sage`, `phi_orbits2.sage`.

## 10. Update (18 December 2026): the value distribution $N_q$ of a finite metric group (swarm `smxshs6e8` m4)

The last item of the "Still open" list of §6 — completeness of $N_q$ for $2$-primary forms of
order $\ge 2^{17}$ — is settled for all orders, and the literal version without the group
type is false with exact threshold $32$. For a finite metric group $(A,q)$ write
$N_q(v)=|\{a\in A:q(a)=v\}|$ ($v\in\mathbb Q/\mathbb Z$) and
$G(t)=\sum_{a\in A}e^{2\pi i\,t\,q(a)}$ ($t\in\mathbb Z$).

* **Theorem A (completeness with group type; all orders).** For every finite metric group
  $(A,q)$, the pair $(A,N_q)$ determines the isometry class of $(A,q)$; equivalently
  $(A,(\theta_n)_{n\ge1})$ is a complete invariant, and $(A,(\sigma_k)_{k\ge0})$ is a
  complete invariant for $2$-primary groups. Proof: $N_q$ determines
  $G(t)=\sum_v N_q(v)e^{2\pi i t v}$ for all $t$ (Fourier), hence every $\theta_n$ (including
  the vanishing cases); `smxrzz8m0/m4` Theorem 5.1 — or Theorem 3.1 for $p=2$ together with
  `smxs5rthl/m5` Theorem D for odd $p$ — then gives the class. This is a short deduction from
  accepted results; its point is that no order bound remains.
* **Localization lemma.** $N_q$ alone (no $A$ assumed) determines $|A|$, the primes dividing
  $|A|$, each $|A_p|$ and each local distribution $N_{q_p}$. Indeed, if $D$ is the l.c.m. of
  the denominators of the support of $N_q$ and $m_p$ is its $p$-part, then for $t_p=D/m_p$
  one has $G(t_p)=(|A|/|A_p|)G_p(t_p)$ and $|G_p(t_p)|=\sqrt{|A_p|}$ (Milgram), so
  $|A_p|=(|A|/|G(t_p)|)^2$; CRT isolation of each $p$ then gives all $G_p(s)$ and Fourier
  inversion gives $N_{q_p}$.
* **Theorem B (sharp failure of $N_q$ alone; minimal order $32$).** $N_q$ alone determines
  the isometry class of $(A,q)$ if and only if $32\nmid|A|$. The smallest collision is at
  order $32$: $X=C_1(1)\oplus E_2$ (group $\mathbb Z/2\times(\mathbb Z/4)^2$) and
  $Y=C_1(1)\oplus E_1^{\oplus2}$ (group $(\mathbb Z/2)^5$) are not isometric, both with
  $N_q(0)=10,\ N_q(\tfrac14)=10,\ N_q(\tfrac12)=6,\ N_q(\tfrac34)=6$. Adding
  $C_1(1)^{\oplus(e-5)}$ gives equal-distribution non-isometric pairs at order $2^e$ for
  every $e\ge5$, and adding any fixed odd-primary form gives every order divisible by $32$.
  Conversely, if $32\nmid|A|$ then $|A_2|\le16$: the $54$ $2$-primary classes of orders
  $1,2,4,8,16$ have pairwise distinct $N_q$ (finite certificate; at order $32$ there are
  $48$ classes and $46$ distributions, the two collisions being
  $\{C_1(1)\oplus E_2,\ C_1(1)\oplus F_2\}\sim C_1(1)\oplus E_1^{\oplus2}$ and the same
  with $C_1(3)$ in place of $C_1(1)$), odd $p$-primary forms are separated by $N_q$ for all
  orders (`smxs5rthl/m5` Theorem D), and localization lifts this to all mixed groups. Thus
  the literal conjecture "$N_q$ is complete" is false; it needs the group type (Theorem A)
  or the restriction $32\nmid|A|$ (Theorem B).
* **Theorem C (carry-defect census at orders $2^{12},\dots,2^{16}$).** For all $2$-primary
  classes of orders $4096,\dots,65536$ (class counts $1703,2460,3847,5474,8274$, matching
  `smxs5rthl/m5` Theorem E) the exact distributions of the carry defect $\tau$, of
  $s_{\min}$ and the boundary failures are computed:

  | $e$ | $|A|=2^e$ | classes | $\tau=0$ | $\tau=1$ | $\tau=2$ | boundary failures | $\max s_{\min}$ |
  |---:|---:|---:|---:|---:|---:|---:|---:|
  | 12 | 4096 | 1703 | 851 | 845 | 7 | 412 | 20 |
  | 13 | 8192 | 2460 | 1176 | 1270 | 14 | 546 | 19 |
  | 14 | 16384 | 3847 | 1699 | 2110 | 38 | 911 | 21 |
  | 15 | 32768 | 5474 | 2310 | 3096 | 68 | 1220 | 21 |
  | 16 | 65536 | 8274 | 3234 | 4887 | 153 | 1934 | 22 |

  Throughout this range $\tau\in\{0,1,2\}$ and the maximal $s_{\min}$ is $22$ (at order
  $2^{16}$), consistent with $\min\{|A|:\tau(A)=3\}=2^{19}$.

Report and certificates: `.ultramath/smxshs6e8/m4/report.md`, `scripts/nq_minimal.py`
(orders $<32$ injective, $48$ classes / $46$ distributions at order $32$),
`scripts/verify_fourier.py` (exact Fourier check on the $632$ $2$-primary classes of order
$\le2^8$), `scripts/census_tau.py` with output `scripts/census_tau_12_16.json`.

## 11. Update (18 December 2026): all-prime graded family — quotient forms, condensation criterion and sharp obstructions (swarm `smxskszle` m7)

For a finite metric group $(A,q)$ and $n\ge1$ let $\tau_n(q)=\sum_{a\in A}e^{2\pi i n q(a)}$
and $\theta_n(A,q)\in\mathbb Z/8\cup\{\infty\}$ be its phase (so $\theta_1=c$ and
$\theta_{2^k}=\sigma_k$); put $M_n=\{(A,q):\theta_n(A,q)\ne\infty\}$.

* **Theorem 1.1 (all-prime quotient forms).** $\theta_n(A,q)\ne\infty$ iff $nq$ vanishes on
  $A[n]=\{x:nx=0\}$; then $\widetilde q_n(\bar x)=nq(x)$ is a well-defined non-degenerate
  form on $A/A[n]$ and $\tau_n(q)=|A[n]|\,G(\widetilde q_n)$, so
  $\theta_n(A,q)=c(Q_n(A,q))$ with $Q_n(A,q)=(A/A[n],\widetilde q_n)$. $Q_n$ is functorial
  for isometries and anti-isometries, $Q_n(A,-q)=-Q_n(A,q)$, monoidal on $M_n$, periodic in
  $n$ modulo $2\exp(A)$; for $n\mid m$ the projections $Q_n\to Q_m$ are similarities of
  factor $m/n$. Hence $F_n=F_0\circ Q_n$ is a monoidal functor to Wall's stable category
  with $\operatorname{sig}\circ F_n=\theta_n$, and every finite $\theta_n$ is realised by
  a positive-definite even lattice (Theorem C1).
* **Theorem 2.1 (condensation).** If $\gcd(n,\exp A)=1$, then $\theta_n(A)=\theta_n(Q)$
  for every condensation $A\to K^\perp/K$; for $n=1$ this holds for all forms. For every
  $n>1$ it fails, and the minimal order of a failing $A$ is
  $$m_{\mathrm{cond}}(n)=\min\Bigl(\varepsilon_2(v_2(n)),\ \min_{p^e\parallel n,\ p\ \text{odd}}p^{e+1}\Bigr),\quad
  \varepsilon_2(0)=\infty,\ \varepsilon_2(1)=4,\ \varepsilon_2(2)=8,\ \varepsilon_2(k)=2^k\ (k\ge3),$$
  with explicit minimal examples ($C_1(1)\oplus C_1(3)$, $C_3(1)$, $C_k(1)$,
  $O(p,e+1,u)$); for $n=2^k$ this is $m_k=4,8,2^k$ of `smxs8vb3e/m4` Theorem F.
* **Theorems 3.1–3.3 (sharp strict obstructions).** For every $n\ge1$ there is no additive
  $s:M_n\to\mathbb Z$ with $s\equiv\theta_n\pmod 8$: the forms $C_{k+2}(1)$ and
  $C_{k+2}(5)$ ($k=v_2(n)$, order $2^{k+2}$) satisfy
  $C_{k+2}(1)^{\oplus2}\cong C_{k+2}(5)^{\oplus2}$ with $\theta_n$ differing by $4$ (via
  $\bigl(\begin{smallmatrix}1&2\\-2&1\end{smallmatrix}\bigr)$), and $O(p,1,1)$, $O(p,1,u)$
  ($p\nmid n$ odd, $u$ a non-residue) do at order $p$; $2^{k+2}$ is minimal for the
  2-primary class. No strict family is anti-isometry compatible: real forms with
  $\theta_n=4$ exist, the minimal $2$-primary order being $2^{2(k+1)}$ (attained by
  $m^{-1}F_{k+1}$), and over all forms the minimum is $4$ for $n$ odd ($F_1$) and $5$ for
  $n$ even with $5\nmid n$ ($O(5,1,u)$). Consequently no monoidal family of even lattices
  (even indefinite) with $A_{L_n(A)}\cong Q_n(A)$ or
  $\operatorname{sig}L_n(A)\equiv\theta_n\pmod 8$ exists; the parity law
  $\theta_n\equiv\operatorname{rank}_2(Q_n)\pmod2$ obstructs $|A|$- and
  $|Q_n(A)|$-dimensional models; tensor compatibility with $\langle2\rangle$ is obstructed
  by a prime $p\equiv3\pmod8$, $p\nmid n$ (then
  $\theta_n(O(p,1,2))\equiv-\theta_n(O(p,1,1))\in\{2,6\}$).
* **Theorem 4.1 (canonical positive realisation).** The lexicographically least Wall–Durfee
  block multiset of $X$, with a fixed even positive-definite lattice $L(b)$ for each block,
  gives $L(X)$ depending only on the isometry class with $A_{L(X)}\cong X$ and
  $\operatorname{sig}L(X)\equiv c(X)\pmod 8$; $L_n(A,q)=L(Q_n(A,q))$ is the corresponding
  positive-definite lattice realising $\theta_n$. It is non-equivariant, non-monoidal and
  (for $n>1$) non-condensation, sharp by the obstructions above.

Scripts: `.ultramath/smxskszle/m7/report.md`, `certify.py` (exact cyclotomic certificate,
CERTIFICATE OK, parts A–G), `q2lib.py`.

## 12. Update (18 December 2026): non-pointed anomaly signature and metaplectic non-quantisation (swarm `smxskszle` m8)

Item 9 of the open problems (`reality.tex`) / §4 Q3 asks for a non-pointed generalisation of
Proposition `prop:anomsig`. Let $(\sigma,\alpha)$ be a $\mathbb Z_2^T$ structure on a UMTC
$\mathcal C$, $K=K_\sigma$ the fixed simples, and $\eta:K\to\{\pm1\}$ a Kramers character.

* **The naive diagonal does not generalise (Lemma 2.2).** For $a\in K$ one has
  $\theta_a\in\{\pm1\}$; for self-dual fixed $a$, $\alpha_a\in\{\pm1\}$, but for
  non-self-dual fixed $a$ the coherence $\alpha_a$ can be a non-real phase: on
  $\mathrm{Vec}_{\mathbb Z_3}\boxtimes\mathrm{Vec}_{\mathbb Z_3}^{\mathrm{rev}}$ with factor
  swap and $\alpha_{(x,y)}=\psi(x)\psi(y)$, $\alpha_{(a,a)}=\zeta_3^{2a}$. Even with
  $\alpha_a=\pm1$, $\alpha$ need not satisfy the Kramers relation: for $A=\mathbb Z_4^2$,
  $q=(x^2+3y^2)/8$, $\sigma(x,y)=(2x+y,x+2y)$ one has
  $K=P=\{(0,0),(1,3),(2,2),(3,1)\}$ and the Kramers character has $\eta=-1$ on $(1,3),(3,1)$
  (where $\theta=-1$), while $\alpha\equiv1$ is coherent. The correct input is the Kramers
  character.
* **Theorem A (Kramers signature).** With
  $D_\eta=\operatorname{diag}(\theta_a\eta_a)_{a\in K}$ on
  $V_\sigma=\bigoplus_{a\in K}\operatorname{End}(a)\cong\mathbb C^{|K|}$: $D_\eta$ is a
  Hermitian involution with signature $(p,q)$ satisfying $p+q=|K|$,
  $p-q=\sum_{a\in K}\theta_a\eta_a\in\mathbb Z$; for pointed categories this is
  `prop:anomsig`.
* **Theorem B (weights).** For $w:K\to\mathbb R_{\ge0}$, $P_w-Q_w=\sum_K w_a\varepsilon_a$
  with $\varepsilon_a=\theta_a\eta_a$. Weight $1$ gives Theorem A; weight $d_a$ gives the
  Wang–Levin numerator $\sum_K d_a\theta_a\eta_a=D\,Z_{\mathrm{WL}}(\mathbb{RP}^4)$ with
  $Z_{\mathrm{WL}}(\mathbb{RP}^4)=\frac1D\sum_{a\in K}d_a\theta_a\eta_a$ (the non-pointed
  generalisation; an honest signature when all $d_a\in\mathbb Z$, e.g. pointed categories,
  doubles $D(G)$, metaplectic $\mathrm{SO}(N)_2$ with $N$ a square); weight $d_a^2$ gives an
  honest signature for weakly integral UMTCs but is **not** the anomaly.
* **Theorem C ($d^2$ is not the anomaly).** For 16 doubles $D(G)$ (with Kitaev signs
  $\eta=\nu_\pi$) all $Z_{\mathrm{WL}}(\mathbb{RP}^4)=Z(\mathbb{CP}^2)=1$, while
  $S_2=\sum_{a\in K}d_a^2\varepsilon_a$ varies: $2,3,4,4,6,\mathbf{10},8,8,\mathbf{42},
  \mathbf{18},\mathbf{20},8,8,\mathbf{20},\mathbf{24},\mathbf{748}$ for
  $C_2,C_3,V_4,C_4,C_6,S_3,D_8,Q_8,A_4,D_{10},D_{12},C_2^3,C_4\times C_2,S_3\times C_2,D_{16},A_5$
  (e.g. $S_2(D(S_3))=10\ne6=D(S_3)$). The unweighted and $d$-weighted signatures refine the
  constant sign: e.g. $D(S_3)$ has unweighted signature $(5,1)$ and $d$-weighted $(9,3)$;
  $D(C_4)$ and $D(A_4)$ collide at weight $1$ as $(6,2)$ but differ at weight $d$
  ($(6,2)$ vs $(18,6)$); $D(G)$ signatures are $(12,4)$ for $Q_8$, $(14,6)$ for $D_8$,
  $(20,8)$ for $D_{16}$, $(10,2)$ for $A_5$.
* **Integrality and metaplectic non-quantisation (Theorem 7.1).** If
  $D Z_{\mathrm{WL}}(\mathbb{RP}^4)\notin\mathbb Z$ no Hermitian involution can have that
  trace. For $\mathrm{SO}(p)_2$, $p\equiv5\pmod8$: using the twists of Hastings–Nayak–Wang
  arXiv:1303.1202 ($h_X=r/8$, $h_{X'}=(r+4)/8$, $h_{Y_j}=j(p-j)/(2p)$, $r=(p-1)/2$), the
  unique twist-conjugation permutation is $\sigma(X)=X'$, $\sigma(Y_j)=Y_{uj}$
  ($u^2\equiv-1\bmod p$), with fixed set $K=\{1,Z\}$; hence $D=2\sqrt p$ and
  $Z_{\mathrm{WL}}(\mathbb{RP}^4)=(1+\eta_Z)/(2\sqrt p)\in\{0,1/\sqrt p\}$ for either
  Kramers sign. Thus the Wang–Levin indicator (arXiv:1610.04624 eq. (2), conjectured to be
  $\pm1$) is never $\pm1$ on this family; the unweighted signature is $(2,0)$ or $(1,1)$
  and $p-q\in\{0,2\}$. For $p=17$ the fixed set is $\{1,Z,X,X'\}$ and formal values include
  irrational ones. Ising, Fibonacci and $\mathrm{SU}(2)_k$ are chiral and admit no $T$
  structure; the centre factor swap gives positive-definite signatures only. Scope: the
  coherence/Kramers sign of the metaplectic involution is not computed from $F,R$ data;
  either sign gives non-quantised values.

Scripts: `.ultramath/smxskszle/m8/report.md`, `pointed_checks.py`, `dg2.g` (GAP, exact
character tables), `meta_check.py`, `smat_test.py`.

## 13. Update (18 December 2026): splitting of the Aut-lift for $pU\oplus U^k$ ($k\le4$) and new surjective non-split lattices in the Kneser–GHS range (swarm `smxskszle` m1)

For $L_{p,k}=pU\oplus U^k$ (rank $2k+2$, signature $(k+1,k+1)$, $\det=(-1)^{k+1}p^2$) the
discriminant form is $H_p=((\mathbb Z/p)^2,xy/p)$ with $|\operatorname{Aut}(H_p)|=2(p-1)$
(odd $p$), $\pi_{p,k}:O(L_{p,k})\to\operatorname{Aut}(H_p)$ is surjective (Nikulin's rank
bound), and $S_k=\{p\text{ prime}: L_{p,k}\text{ splits}\}$.

* **Theorem A (torsion bound).** $p\in S_k\Rightarrow\varphi(p-1)\le 2k+2$. More precisely,
  for $p\ge3$ a section gives an isometry $x\in O(k+1,k+1;\mathbb Z)$ (preserving the
  unimodular overlattice $U^{k+1}$) of order $p-1$ with $\Phi_{p-1}\mid\chi_x$; hence
  $S_k$ is finite.
* **Lemma 2 (signature refinement).** If $x\in O(r_+,r_-;\mathbb R)$ has finite order with
  characteristic polynomial $\prod_d\Phi_d^{e_d}$, then
  $(r_+,r_-)=(2a+e_1,2b+e_2)$ with $a+b=\sum_{d\ge3}\frac{\varphi(d)}2 e_d$. In
  particular $\chi_x=\Phi_m$ ($m\ge3$) forces $r_+,r_-$ even.
* **Theorem B ($k=2$, rank 6).** $S_2=\{2,3,5,7,11,13\}$. New: $11U\oplus U^2$ splits
  (explicit section: index-11 lattice $L\subset U^3$ with Gram $Q$, $x$ of order 10,
  inverting involution $y$, $|\langle x,y\rangle|=20=|\operatorname{Aut}(H_{11})|$);
  $19U\oplus U^2$ does not split ($\chi_x=\Phi_{18}$ forced, contradicting signature
  $(3,3)$); $p\ge23$ by the torsion bound.
* **Theorem C ($k=3$, rank 8).** $S_3=\{2,3,5,7,11,13,19,31\}$; explicit sections for
  $19U\oplus U^3$ and $31U\oplus U^3$; $17U\oplus U^3$ does not split by the
  $2$-adic parity obstruction: there is no even unimodular $\mathbb Z[\zeta_{16}]$-lattice
  (equivalently $O(4,4;\mathbb Z)$ has no element of order $16$). For $x$ of order 16,
  $\chi_x=\Phi_{16}=t^8+1$, $K=\mathbb Q(\zeta_{16})$ and the invariant form is
  $B_v(y,z)=\operatorname{Tr}(iv\pi^{-24}y\bar z)$ with $v\in\mathcal O_{K^+}^\times$,
  $\pi=\zeta_{16}-1$; evenness forces the constant coefficient $c_0$ of $v\bmod 2$ to
  vanish, while units of $\mathcal O_{K^+}/2=\mathbb F_2[\eta]/(\eta^4)$ have $c_0=1$;
  $p\ge37$ by the torsion bound.
* **Theorem D ($k=4$, rank 10).** $S_4=\{2,3,5,7,11,13,17,19,31\}$; explicit section for
  $17U\oplus U^4$; $23U\oplus U^4$ does not split ($\chi_x=\Phi_{22}$ forced, contradicting
  signature $(5,5)$); $p\ge37$ by the torsion bound.
* **Consequences.** $S_1=\{2,3,5,7,13\}\subsetneq S_2\subsetneq S_3\subsetneq S_4$

  (splitting is not downward closed: $11U\oplus U$ is non-split while $11U\oplus U^2$
  splits), and new infinite families of surjective non-split lattices inside the
  Kneser–GHS range (K): $pU\oplus U^2$ ($p\ge19$), $pU\oplus U^3$ ($p=17$ or $p\ge37$),
  $pU\oplus U^4$ ($p=23$ or $p\ge37$).
* Scope: exact section/conjugacy-class counts for $k\ge2$ with $p\in S_k$ and the
  splitting sets for $k\ge5$ remain open; the non-splitting proofs are
  torsion/signature/parity obstructions, not evaluations of $\mathrm{ob}(u)$.

Scripts: `.ultramath/smxskszle/m1/report.md`, `run_all.sh` (reproduces `verify.out`,
~13 s), `certificate_11.py`, `certificate_k3.py`, `obstruction_order16.sage`,
`certificate_k4.py`, `torsion_obstructions.py`.

## 14. Update (18 December 2026): outer action of $P=O'(L)$ — equivalence with splitting and an index-2 correction (swarm `smxskszle` m4)

Let $G=O(L)$, $N=O_\#(L)$, $Q=\operatorname{Aut}(A_L,q_L)$, $P=SO^+_\sim(L)=N\cap SO(L)\cap\ker\operatorname{sn}_{\mathbb R}$, and $\theta:G/P\to\operatorname{Out}(P)$ the outer action.

* **Lemma 1 (general).** $\theta$ lifts to $\operatorname{Aut}(P)$ iff there is
  $H\le G$ with $HP=G$ and $H\cap P\subseteq Z(P)$.
* **Lemma 2.** Under (K) with $\pi:G\to Q$ surjective, $\Phi:G/P\to V_4\times Q$,
  $gP\mapsto((\det g,\operatorname{sn}_{\mathbb R}g),gN)$ is an isomorphism (the
  reflections $s_{e\mp f}$ generate $V_4\le N$), and $N/P\cong V_4$ is central in $G/P$.
* **Theorem 1 (equivalence).** Under (K), $\pi$ surjective: if $Z(P)=1$ then $\theta$ lifts
  **iff** $1\to N\to G\to Q\to1$ splits; if $Z(P)=C_2$ then $\theta$ lifts iff
  $1\to P/Z(P)\to G/Z(P)\to G/P\to1$ splits, and $G\to Q$ splits iff $\theta$ lifts and
  the Eilenberg–MacLane class in $H^2(Q,C_2)$ vanishes. Thus the outer-action question is
  exactly the splitting problem in the range.
* **Theorem 2 (index-2 correction).** For $L=L_{16}\oplus U^2$ ($L_{16}$ the positive-definite
  rank-16 surjective non-split lattice of `smxs5rthl` m7): $L$ is in the strong
  Kneser–GHS range ($\operatorname{rank}_2=\operatorname{rank}_3=20$,
  $\operatorname{rank}_5=18$, signature $(18,2)$, represents $-2$), $Q_L\cong D_8$,
  $|G/P|=32$, $[P\cdot O(L_{16}):P]=16$, hence
  $$[\,G:P\cdot O(L_{16})\,]=2,\qquad G\ne P\cdot O(L_{16}).$$
  So the informal two-step reduction $G=P\cdot O(M)$ with $M=L_{16}$ is false, although
  $G/P\cong V_4\times Q$ remains true. Certified by `G80.sage` (permutation model on the
  80 roots of $A_4^4$: $|O(M)|=16\cdot120^4$, $|O_\#(M)|=2\cdot120^4$,
  $|P\cap O(M)|=120^4$, $O(M)/P_M\cong\mathrm{SmallGroup}(16,11)$ has no complement,
  likewise $PO(M)\to Q$ and $PO(M)\to V_4$) and `lattice_L.sage`.
* Open: whether $\theta$ lifts for every $L$ in (K) is equivalent (for $Z(P)=1$) to the
  splitting of every (K) Aut-lift and is not decided; the $Z(P)=C_2$ class and a corrected
  structural theorem for non-unimodular $L_1$ remain open.

Scripts: `.ultramath/smxskszle/m4/report.md`, `G80.sage`/`G80.out` (reproduces, ~2 s),
`lattice_L.sage`.

## 15. Update (18 December 2026): 2-primary anti-involutions — order-4096 census and complete two-block classification (swarm `smxskszle` m3)

Extending §8.3 (M6). An **anti-involution** is $\sigma\in\operatorname{Aut}(A)$ with $\sigma^2=\mathrm{id}$ and $q(\sigma x)=-q(x)$; blocks $C_r(t),E_r,F_r$ as in §8.3.

* **Theorem 1 (order-4096 census).** Among the **159** isometry classes of real $2$-primary forms of order $4096$ (reproducing M6's 159 value-distribution buckets), exactly **107** admit an anti-involution and **52** do not. *(Erratum, see §28: these buckets were keyed with the modulus list in block order; de-duplicated by sorted group type and $N_q$ the counts are 137 classes, 93 YES, 44 NO.)* Every YES class has an explicit matrix verified over all $4096$ elements; every NO class is certified by UNSAT of a bit-blasted CNF (Glucose4 and Cadical195), cross-checked with M6's backtracking solver on all 146 cases where it terminated (103 YES, 43 NO, 0 mismatches); the 13 former timeouts resolve as 4 YES (indices 76, 77, 82, 95) and 9 NO (36, 38, 48, 49, 60, 61, 83, 107, 108). Distribution by exponent multiset: $(1^{12})$ 4/4, $(1^8,2^2)$ 16/16, $(1^6,3^2)$ 12/14, $(1^5,2^2,3)$ 0/6, $(1^4,2^4)$ 20/20, $(1^4,4^2)$ 8/16, $(1^3,2,3,4)$ 0/4, $(1^2,2^2,3^2)$ 22/25, $(1^2,5^2)$ 6/12, $(1,2^4,3)$ 0/4, $(1,2,4,5)$ 0/4, $(2^6)$ 6/6, $(2^2,4^2)$ 9/14, $(2,3^2,4)$ 0/4, $(3^4)$ 2/6, $(6^2)$ 2/4 (admitting/real). At order $8192=2^{13}$ there are 206 real classes, all excluded by the square-order obstruction.
* **Theorem 2 (consecutive cyclic exponents).** For every $r\ge2$ and all odd $a,b$, $C_r(a)\oplus C_{r-1}(b)$ admits no anti-involution (hand proof from the involution and anti-isometry congruences; covers the infinite mixed-exponent family containing the order-8 minimal example $C_2(3)\oplus C_1(1)$).
* **Theorem 3 ($E$–$F$ and $F$–$F$ pairs).** For $s,r\ge1$: (i) $E_s\oplus F_r$ admits an anti-involution iff $r\le2$ or $(s,r)=(1,3)$; (ii) $F_s\oplus F_r$ ($s\le r$) admits one iff $r=s$, $r=s+2$, or $(s,r)=(1,2)$. Proof: no $D\in M_2(\mathbb Z/8)$ satisfies $D^2=I$, $D^{\mathsf T}GD=-G$ (Lemma 8, exhaustive), reduction of the congruence systems modulo 8 to finite UNSAT systems (Glucose4 + Cadical195) in the cases $r\ge s+3$, $s\ge r\ge3$, $r=s+e$ ($e=1,2$), $F_s\oplus F_{s+1}\to F_2\oplus F_3$, and the explicit family $\sigma(e)=u_sMe+4f$, $\sigma(f)=-e+v_sMf$ with $M=\bigl(\begin{smallmatrix}1&2\\-2&-1\end{smallmatrix}\bigr)$, $w^2\equiv-5/3\pmod{2^{s+2}}$ for $F_s\oplus F_{s+2}$.
* **Corollary 4 (two-block classification).** Together with M6's single-block and equal-exponent cyclic-pair theorems this classifies anti-involutions for every $2$-primary form with a Wall–Durfee decomposition into at most two blocks: single $E_r$ all, $F_r$ iff $r\le2$, $C_r(a)$ never; $C_r(a)\oplus C_r(b)$ yes iff $r\le2$ and $a+b\equiv0\ (4)$, or $r\ge3$ and $a+b\equiv0\ (8)$; $C_r(a)\oplus C_{r-1}(b)$ never; $|r-s|\ge2$ cyclic pairs and $C\oplus E$, $C\oplus F$ never; $E_s\oplus E_r$ always; $E_s\oplus F_r$ and $F_s\oplus F_r$ as in Theorem 3. Verified on 647 isometry classes of exponent sum $\le12$ (0 inconsistencies) and against all 26 census classes in range.
* **Remark 5 (correction of M6 §6).** Clamping exponents to 3 is invalid for mixed exponents: the order-4096 class $C_2(1)\oplus C_2(3)\oplus C_4(1)\oplus C_4(3)$ (index 116) admits an anti-involution while its clamp-to-3 $C_2(1)\oplus C_2(3)\oplus C_3(1)\oplus C_3(3)$ does not; likewise $F_2\oplus F_4$ admits while $F_2\oplus F_3$ does not. Only scaling-matched reductions are valid.

Open: the general criterion for $\ge3$ blocks; order $16384$ (307 real buckets, 296 resolved: 190 YES, 106 NO, 11 high-rank open); complexity (in NP, no polynomial algorithm or NP-hardness); a purely hand proof of the overlap identities. Scripts: `.ultramath/smxskszle/m3/report.md`, `certify_all.py` (reproduces `certify_all.out` in ~23 s), `bitsolve.py`, `limit_systems.py`, `validate_two_block.py`, `family_FsFs2.py`.

## 16. Update (18 December 2026): anti-isometry-stable Lagrangians — all odd order and 2-primary through 4096 (swarm `smxskszle` m2)

Conjecture `conj:lstab` of `reality.tex` (item 6): every real finite metric group with a Lagrangian admits an anti-isometry stabilising some Lagrangian. Previously proved for odd $p\equiv1\pmod4$ and verified for 2-primary block multisets through $|A|\le1024$ and some odd prime powers.

* **Theorem A (all odd order).** Every real finite metric group of odd order with a Lagrangian admits an anti-isometry-stable Lagrangian. New case $p\equiv3\pmod4$: in the Wall decomposition into $O(p,k,u)$ blocks (all multiplicities $m_k=2r_k$ even), Lemma 1 gives $[O(p,k,u)]=0$ in $W_p\cong\mathbb Z/4$ for $k$ even and $[O(p,k,u)]=[O(p,1,u)]$ for $k$ odd (explicit Lagrangian $\langle(p^{(k-1)/2},1)\rangle$ in $O(p,k,u)\oplus O(p,1,-u)$). Pairing the $2r_k$ blocks at each odd $k$ into hyperbolic pairs $H_k=O(p,k,1)\oplus O(p,k,-1)$ and non-hyperbolic pairs $N_k=O(p,k,1)^2$ gives $c_p/2\equiv2N\pmod4$ ($N$ = number of non-hyperbolic pairs), so the Lagrangian hypothesis is $N$ even. Stable Lagrangians: for even $k$ the characteristic $L_k=p^{k/2}\mathbb Z/p^k$; on $H_k$ the diagonal $L=\{(x,x)\}$ fixed by the swap; on two non-hyperbolic pairs at levels $k\le k'$ the norm-form construction in $K=\mathbb Q_p(\zeta)$, $\zeta^2=-1$: $L=\{(z,p^m\alpha z+p^{k+m}v)\}$ with $N(\alpha)\equiv-1$, $m=(k'-k)/2$, and $\sigma(z,w)=(w\mapsto\beta z,\beta w)$ with $N(\beta)=-1$.
* **Theorem B (2-primary, certified through order 4096; extended to $2^{16}$ in §31).** Every real finite 2-primary metric group of order $\le 2^{12}=4096$ with a Lagrangian admits an anti-isometry-stable Lagrangian; hence `conj:lstab` holds whenever the 2-primary part has order $\le4096$ (odd part arbitrary, by Theorem A and primary reduction). Proof by atom decomposition and exact enumeration: at order $2^{12}$ there are $18258$ block multisets, $2462$ real, $1240$ passing the accepted criteria (square order and $c_2=0$), $23$ reduced-empty and $1217$ non-empty reduced multisets splitting into $435$ atoms (orders $4,16,64,256,1024,4096$: $1,3,14,41,116,260$); all $435$ atoms verified to admit an anti-isometry fixing some Lagrangian (`checkreps2`, total=435 fix=435 counter=0 nolag=0). The counts for orders $4$–$1024$ reproduce `tab:lstab` ($2,8,29,108,379$).

Open: 2-primary groups of order $\ge 2^{14}=16384$ and a structural proof for 2-groups; anti-involution-stable Lagrangians (strictly stronger: $(\mathbb Z_{25},a^2/25)$ has a unique Lagrangian fixed by every anti-isometry, but all anti-isometries have order 4); pointwise-fixed Lagrangians and transitivity. Scripts: `.ultramath/smxskszle/m2/REPORT.md`, `lstab2.cpp`, `analyze12.py`, `splitall.py`, `checkreps2.cpp`, `normcheck.py`, `p3_lag.py`, `p3_anti.py`.

## 17. Update (18 December 2026): QSVD Schmidt spectra beyond symmetric $R$ — gauge-free reversal invariance, a mixed-tuple $D(S_3)$ detection, and metaplectic braid matrices (swarm `smxskszle` m6)

Refines and extends §9.1 (`smxshs6e8` m7).

* **Theorem 1 (gauge-free reversal invariance).** For a braided fusion category $\mathcal C$, tuple $\mathbf a$ and $\psi\in V_{\mathbf a}=\operatorname{Hom}(\mathbf 1,a_1\otimes\cdots\otimes a_n)$, in the canonical braid action groupoid on $\bigsqcup_{\pi\in S_n}V_{\pi\cdot\mathbf a}$ one has
  $$\rho_{\mathcal C^{\mathrm{rev}},\mathbf a}(\beta)=\rho_{\mathcal C,\mathbf a}(\iota(\beta)),\qquad \iota(s_i)=s_i^{-1},$$
  for every braid word $\beta$ (the generator in $\mathcal C^{\mathrm{rev}}$ is $c^{\mathrm{rev}}_{b_i,b_{i+1}}=c_{b_{i+1},b_i}^{-1}$, which is the groupoid morphism $(s_i^{-1},\mathbf b)$). Since $\iota$ is a length- and permutation-preserving automorphism of $B_n$, the orbits of $|\psi\rangle$ in $\mathcal C$ and $\mathcal C^{\mathrm{rev}}$ are **identical subsets**, and every length-filtered Schmidt-spectrum multiset over the orbit agrees. This holds for every tuple **without** the hypothesis $R^{ab}_c=R^{ba}_c$ of §9.1's Theorem A; the previously recorded Proposition A2 failure is a gauge-identification artifact (the groupoid elements agree, while the fixed-tuple matrix comparison conflates $V_{XYZ}$ and $V_{YXZ}$).
* **Proposition 2 (fixed-word mixed-tuple detection in $D(S_3)$).** With $A=(e,\mathrm{std})$, $B=((12),\mathrm{triv})$, $C=((123),\mathrm{triv})$, the tuple $\mathbf a=(A,B,B,C)$ has $\dim V_{\mathbf a}=2$ (fusion channels $B$, $\widetilde B=((12),\mathrm{sign})$, Gram $\operatorname{diag}(6,8)$). For $|\psi_0\rangle=v_6+v_7$ the middle generator $s_2$ acts by
  $$M_{\mathcal C}=\begin{pmatrix}-\frac12&1\\-\frac34&-\frac12\end{pmatrix},\qquad M_{\mathcal C^{\mathrm{rev}}}=M_{\mathcal C}^{-1}=\begin{pmatrix}-\frac12&-1\\ \frac34&-\frac12\end{pmatrix},\qquad M_{\mathcal C}^3=I,$$
  and the $2|2$ Schmidt spectra are exactly
  $$\operatorname{Spec}_{\mathcal C}(s_2|\psi_0\rangle)=\Bigl(\frac{25}{84}^{\times3},\frac1{28}^{\times3}\Bigr),\qquad
  \operatorname{Spec}_{\mathcal C^{\mathrm{rev}}}(s_2|\psi_0\rangle)=\Bigl(\frac9{28}^{\times3},\frac1{84}^{\times3}\Bigr),$$
  of ratio $25/3$ versus $27$ (individual basis vectors give equal spectra $(1/4^{\times3},1/12^{\times3})$ in both categories). This answers the literal mixed-tuple fixed-word question left open in §9.1 positively; by Theorem 1 it is not an orbit invariant ($s_2^{-1}$ lies in the $\mathcal C$-orbit). The Prop A2 scalars are $c_{X,Y}=+1$, $c_{Y,X}=-1$ with $\rho_{\mathcal C^{\mathrm{rev}}}(s_1)=-1=\rho_{\mathcal C}(s_1^{-1})$.
* **Metaplectic categories $\mathrm{SO}(N)_2$.** Exact implementation of the Ardonne–Finch–Titsworth $F$/$R$ data (arXiv:1608.03762) verified in cyclotomic fields for $p=1,2,3$: unitarity and all pentagon/hexagon equations hold ($3307/14634/39829$ pentagons, $329/882/1747$ hexagons, 0 failures); $R^{ab}_c=R^{ba}_c$ on all triples for $p\le5$. On $\psi_+^{\otimes4}$ ($\dim V=p+1$): explicit braid matrices, exact projective/full braid image orders $12/96$, $60/120$, $168/1344$ for $p=1,2,3$; Schmidt spectrum of $s_2|0\rangle$ is $(2/N)^{p},1/N$ with $N=2p+1$; full-image distribution $(1/N,2/N^{\times p})$ on a fraction $(N+1)/(N+2)$ of the image and $(1,0,\dots,0)$ on the rest (counts $72/24$, $100/20$, $1176/168$). The general-$p$ formulas are conjectural extrapolations.
* **Additional observations (numerical/labeled).** For $p=2$ the four AFT variants $(r,\kappa)$ have the same Schmidt-spectrum multisets over words of length 3 from $|0\rangle$ (80 and 136 words); Fibonacci $B_6$: the Lie algebra of the logarithms of the five braid generators on $\operatorname{Hom}(\mathbf 1,\tau^{\otimes6})$ has dimension 25 (numerical), extending the $B_4$ density phenomenon.

Scripts: `.ultramath/smxskszle/m6/report.md`, `ds3_certificate.py`, `verify_meta_exact_fast.py`, `meta_order_exact.py`, `meta_full_order.py`, `meta_spectra_group.py`, `check_asym_R.py`, `meta_orbit_spectra.py`.

## 18. Update (18 December 2026): minimal definite rank of a surjective non-split Aut-lift — full-root ADE search through rank 13 (swarm `smxshs6e8` m5)

Open Question 8 (§4 item 8): for a positive-definite even integral lattice $L$ with $A_L=L^\vee/L$, $q_L(x)=\tfrac12 x^2\bmod 1$ and $\pi_L:O(L)\to\operatorname{Aut}(A_L,q_L)$, find the minimal rank $n$ with $\pi_L$ surjective and non-split. Ranks $n\le3$ are excluded (`.ultramath/smxrzz8m0/m7/report.md`) and $n=16$ is attained ($R=A_4^4$, `.ultramath/smxs5rthl/m7/report.md`); the ranks $4$–$15$ were open.

* **Theorem 1 (complete ranks $4$–$13$ for lattices with roots).** Let $L$ be positive definite even of rank $4\le n\le13$ with at least one root (norm-$2$ vector). Then either $\pi_L$ is not surjective or $\pi_L$ splits. Hence the minimal positive-definite rank among lattices **with roots** is at least $14$ (and at most $16$). *Reduction:* $R=R(L)$ (ADE) is the root lattice, $H=L/R\le A_R=R^\vee/R$ is totally isotropic and full-root ($H\cap S_R=\{0\}$, $S_R=\{[v]\in A_R\setminus\{0\}:v^2=2\}$), and $O(L)=W(R)\rtimes\operatorname{Stab}_{\operatorname{Out}(R)}(H)$; by §27.4 of `reality-open-problem-7-synthesis.md` a full-root surjective non-split class needs an element of order $4$ in $\operatorname{Stab}_{\operatorname{Out}(R)}(H)$, so only ADE multisets with an order-$4$ element in $\operatorname{Out}(R)$ matter (exactly $955$ in ranks $4$–$15$, $398$ in ranks $4$–$13$). For each, `work/orb2.sage` enumerates the $\operatorname{Out}(R)$-orbits of full-root totally isotropic $H\le A_R$ (GAP orbit/stabiliser + set-conjugacy, including $H=0$), computes $A_L=H^\perp/H$, $|\operatorname{Aut}(A_L,q_L)|$ exactly (elementary $p$-form order formulas, capped exact basis-image counting) and tests splitting with `ComplementClassesRepresentatives`. Every type has empty image or splits.
* **Theorem 2 ($A_1^n$, $n\le14$).** For $R=A_1^n$ the full-root isotropic $H$ are binary doubly-even self-orthogonal codes of length $n$ with minimum weight $\ge8$. Up to permutation: one nonzero orbit for $n=8,9$, none for $n<8$; for $n=10,\dots,14$ every orbit (including $H=0$) gives non-surjective $\pi_L$; the two exceptional cases $n=8,9$ are surjective, have trivial kernel and split ($|\operatorname{Aut}(A_L)|=8!=40320$ in both). Certificate `work/a1family.sage`.
* **Proposition 3 (rootless examples, rank $4$–$6$, split).** $2A_4$ (rank $4$, $|O(L)|=|\operatorname{Aut}(A_L)|=240$), $2D_4$ ($1152$), $2D_5$ ($3840$), $2E_6$ ($103680$) and $2A_k$ ($k=2,\dots,5,7$) have surjective $\pi_L$ and split with one complement class; the lift is an isomorphism. Certificates `work/test_split2.sage`, `work/test_scaled2.sage`.
* **Partial ranks $14$–$15$.** Rank $14$: all $136$ types with $\det R\le600$ ($65$ surjective, all split), $79$ of the $81$ types with $600<\det R\le4096$, and $A_1^{14}$ (non-surjective); open: $10$ types ($A_1^2A_2^6$, $A_2^7$ and $8$ types with $\det>4096$). Rank $15$: all $163$ types with $\det R\le600$ ($82$ surjective, all split) and $6$ further types of determinant $1536$–$4096$; $169$ of $331$ types; open: $162$ types. Totals over the seven scan files: $687$ types, $359$ surjective, $359$ split, $0$ non-split (`python3 work/summarize.py`).

Open: the remaining rank-$14$ and rank-$15$ ADE types, rootless lattices of ranks $4$–$15$ beyond scaled ADE, and the exact minimal rank, now in $[14,16]$. Scripts: `.ultramath/smxshs6e8/m5/work/orb2.sage`, `final_scan.sage`, `summarize.py`, `a1family.sage`, `qmfree.sage`, `elemaut.sage`, `autany.sage`.

## 19. Update (18 December 2026): the realification index $m(C)$ — closed form for arbitrary runs (swarm `smxt17dko` m8)

Extends §8.1 (`smxshs6e8` m3). For a finite metric group $C$ put $m(C)=\min\{|B|:\ B\text{ real},\ B\oplus C\text{ real}\}$ ($m(C)=\infty$ if none). The extension criterion (`thm:q5crit`) gives $m(C)=1$ for real $C$; by the realification theorem of §8.1, for chiral $C$ the index is finite iff $C_{\mathrm{odd}}$ is real and $c(C_2)\in\{0,4\}$, and then $m(C)=m(C_2)$. The two-run case ($C_1$-run at exponents $[a,b]$, $[c,d]$) was Proposition 4.4 of `smxshs6e8/m3`.

* **Theorem 1 (closed form).** Let $C$ be $2$-primary chiral realifiable with cyclic runs $I_j=[a_j,b_j]$ ($j=1,\dots,k$) of the occupied exponent set, run sums $s_j\equiv\sum_{r_i\in I_j}t_i\pmod 4$, prefix sums $P_j=s_1+\cdots+s_j\pmod 4$ ($P_k\equiv0$), and gap costs $E_j=\sum_{r=b_j+1}^{a_{j+1}-1}r+\mathbf 1_{\{a_{j+1}-b_j\text{ even}\}}\,b_j$. Then
  $$m(C)=2^{D(C)},\qquad D(C)=\sum_{\substack{1\le j\le k-1\\ P_j\not\equiv0\ (4)}} E_j .$$
  So the *forced* gaps ($P_j\not\equiv0\bmod 4$) each contribute their own cost and *optional* gaps ($P_j\equiv0$) contribute zero: for $k\ge3$ no gluing of gaps is ever strictly better. $m(C)$ depends only on the run geometry and the run sums mod $4$ (not on multiplicities, $E/F$ blocks or the individual labels).
* **Proof.** Block criterion (BC') of `reality.tex` (`blockcrit`): $B\oplus C$ is real iff the sum of the $C$-labels in every run of $\operatorname{occ}(B)\cup\operatorname{occ}(C)$ is $0\bmod4$ (Lemma 2.2: exactly the gaps completely filled by $B$ disappear). Lemma 2.3: a real $B$-run containing a gap hull $H(p,q)$ has exponent sum $\ge E(p,q)$ (the run has an even number of odd labels, so an odd-length hull needs one extra block, cheapest at $b_p$). Lemma 2.4: $E(p,q)\ge E(p,m)+E(m+1,q)$, with equality only when every intermediate run has length $1$ and the parity cases tie. The canonical minimal realifier uses one block at every exponent of each extended hull $\widetilde H_j$ (include $b_j$ iff the gap has odd length), with half the labels $1$ and half $3$; its order is $2^{D(C)}$.
* **Corollary 1.1.** The minimal support is canonical: every minimiser has cyclic support $\bigcup_{j\ \mathrm{forced}}\widetilde H_j$, multiplicity one, labels free subject to run sum $0\bmod4$; optional gaps are never filled; ties occur only in the degenerate configurations of Lemma 2.4.
* **Theorem 2 (sharp extremal index).** For a chiral realifiable $2$-primary $C$ of order $2^e$, $e\ge4$: $D(C)\le\frac{(e-2)(e-1)}2$ for $e$ even and $\le\frac{(e-2)(e-1)}2-1$ for $e$ odd, attained by $C=C_1(1)\oplus C_{e-1}(3)$ (so $m(C)=2^{\binom{e-1}{2}}$ resp. $2^{\binom{e-1}{2}-1}$).
* **Certificates** (`verify_all.py`, ~13 s, `ALL CERTIFICATES PASSED`): Part A — all $131\,680$ $2$-primary multisets of exponent $\le14$: closed formula $=$ independent shortest-path DP (which allows arbitrary gluing) $=$ explicit minimal $B$; $14\,960$ chiral realifiable, max $D=78$ at $e=14$; Part B — brute force over all $1800$ chiral realifiable $C$ and $2175$ real cyclic $B$ (exponent $\le11/12$): least working exponent $=D(C)$; Part C — $E/F$ blocks in $B$ never help; Part D — $351$-class census through order $128$: $51$ real, $38$ chiral realifiable (all two-run), $m$-distribution $2^3{:}6, 2^5{:}16, 2^7{:}8, 2^{10}{:}4, 2^{14}{:}4$; Part E — extremal $D$ for $e=4,\dots,14$: $3,5,10,14,21,27,36,44,55,65,78$; Part F — three- and four-run examples.

Scope: conditional on the block criterion (BC') as in §8, §15, §16; does not touch the Lagrangian cocycle system, the anti-involution criterion or anti-isometry-stable Lagrangians. Scripts: `.ultramath/smxt17dko/m8/realindex.py`, `verify_all.py`, `verify_all.out`.

## 20. Update (18 December 2026): all $\mathbb Z_2^T$ structures on $Z(\mathcal C)$ — pointed classification, odd-order blindness, and the $D(A_4)$ multiplicity example (swarm `smxt17dko` m7)

Extends §7 (m1). Questions §4 Q5 / `reality.tex` item 11: classify the $\mathbb Z_2^T$ structures on $Z(\mathcal C)$ and decide what their centre signature detects.

* **Proposition 1 (BrPic torsor reduction).** Anti-braided autoequivalences of $Z(\mathcal C)=\mathcal C\boxtimes\mathcal C^{\mathrm{rev}}$ form the coset $\operatorname{BrPic}(\mathcal C)\cdot\tau_0$. Writing $\sigma=h\tau_0$ and $\theta=\mathrm{Ad}(\tau_0)$, $\sigma$ is an anti-involution iff $h\theta(h)=1$; coherences $\alpha$ form a torsor and do not change any fixed-tuple signature. Monomial anti-braided involutions split into **swap type** $\tau_0(\alpha^{-1}\boxtimes\alpha)$ (signature $M(M\pm1)/2$) and **preserve type** $\sigma_1\boxtimes\sigma_2$ with $d_{\mathbf a}d_{\mathbf b}$-formula (1.2)–(1.3): $\dim V=d_{\mathbf a}d_{\mathbf b}$, $\operatorname{Tr}U=t_{\mathbf a}t_{\mathbf b}$; the rest are exotic.
* **Theorem A (pointed centres).** For every pointed UMTC $(M,Q)$ and every $\mathbb Z_2^T$ structure $(\sigma,\alpha)$: on fixed tuples, $\dim V=1$ iff $X_1+\cdots+X_n=0$, and $U=+\mathrm{id}$. Hence the signature is $(1,0)$ or $(0,0)$ and the full multiset at length $n$ is $\{|K_\sigma|^{n-1}\times(1,0),\ (|K_\sigma|^n-|K_\sigma|^{n-1})\times(0,0)\}$, $K_\sigma=M^\sigma$; it depends on $(\sigma,\alpha)$ only through $|K_\sigma|$ (in particular not on $\alpha$ or on $Q$).
* **Theorem B (odd order is blind).** If $|M|$ is odd then $|K_\sigma|=\sqrt{|M|}$ for every anti-isometry involution $\sigma$ ($M=K\oplus K_-$ with both isotropic). For a pointed $\mathcal C=(A,q)$ with $|A|$ odd every $\mathbb Z_2^T$ structure on $Z(\mathcal C)$ has $|K_\sigma|=|A|$ and the same signature multiset: no structure (factor-permutation or not) detects chirality in odd order.
* **Theorem C ($2$-primary exact census, $|A|\le9$ and $A=\mathbb Z_2^3$).** For $A=\mathbb Z_2^2$ there are $5$ classes with exact $|K_\sigma|$-profiles: class $0$ ($q_{\mathrm{hyp}}$) and class $3$: $\{4{:}15,8{:}6,16{:}1\}$; classes $1$ (non-chiral), $2$ and $4$ (chiral, $q_{\mathrm{ch}}$): $\{4{:}5,8{:}1\}$. All swap-type structures have $|K_\sigma|=|A|=4$ (blind to chirality); exotic anti-involutions exist for classes $0,1,2,4$ with the same profile $\{4,8\}$; a preserve-type structure separates $q_{\mathrm{ch}}$ from $q_{\mathrm{hyp}}$ ($\{4,8\}$ vs $\{4,8,16\}$), but the profile is **not complete**: non-chiral class $1$ and chiral classes $2,4$ share $\{4{:}5,8{:}1\}$. The centre forms $Q=q\oplus(-q)$ on $\mathbb Z_2^4$ fall into exactly two isometry classes $\{0,3\}$ and $\{1,2,4\}$ — the same partition — so the failure is forced by $Z(\mathcal C)$ itself. For $\mathbb Z_2^3$ all four (chiral) classes share $\{8{:}96,16{:}27,32{:}1\}$; for $\mathbb Z_4\times\mathbb Z_2$ all classes share $\{8{:}4\}$; odd cyclic groups have $|K|=|A|$. (Table 1–2 of the report gives all groups of order $\le 9$.)
* **Non-pointed: multiplicity detection.** For $\mathcal C=D(A_4)$ with $\pi$ the $3$-dimensional standard representation and the fixed-factor structure $\tau_T\boxtimes\tau_T$: at $n=3$, $\dim V=N_{\pi,\pi}^{\pi}=2$ (symmetric cubic and alternating volume form, reversal acts $+1,-1$) gives signature $(1,1)$; at $n=4$, $(d,t)=(7,3)$ gives $(5,2)$; on the centre the diagonal tuple gives $(2,2)$ at $n=3$ and $(29,20)$ at $n=4$. So non-pointed centres do produce signatures whose dimension is a genuine fusion multiplicity and whose trace is not a signed fixed-point count.

Limits: the exotic part of $\operatorname{BrPic}(\mathcal C)$ is not classified for general non-pointed $\mathcal C$; chirality detection is settled completely only in the pointed sector (and there it is partial). Certificates (`work/`): `certify_pointed.py` (23 s, reproduces `pointed_census.out`), `nonpointed_cert.py` (`nonpointed_cert.out`), `centre_iso_z22.py` (`[[0, 3], [1, 2, 4]]`), `orbits_z22.py` (`orbits_z22.out`), all exact rational arithmetic. Files: `.ultramath/smxt17dko/m7/report.md`, `work/`.

## 21. Update (18 December 2026): splitting sets for $pU\oplus U^k$, $k=5,\dots,9$, and a cyclotomic signature obstruction (swarm `smxt17dko` m1)

Extends §13 ($k\le4$) and settles the $k=5$ open list. Let $L_{p,k}=pU\oplus U^k$ (rank $2k+2$, signature $(k+1,k+1)$, $A_L\cong H_p=((\mathbb Z/p)^2,xy/p)$, $\operatorname{Aut}(H_p)\cong D_{2(p-1)}$) and $S_k=\{p\text{ prime}:L_{p,k}\text{ splits}\}$.

* **Theorem A (complete $S_k$, $k=5,\dots,9$).** $S_5=S_6=\{2,3,5,7,11,13,17,19,23,29,31,37,43\}$, $S_7=S_8=S_9=\{2,3,5,7,11,13,17,19,23,29,31,37,41,43,61\}$. By $S_k\subseteq S_{k+1}$ and the candidate lists (torsion bound $\varphi(p-1)\le 2k+2$ from §13 plus the signature compatibility of finite-order isometries), these are exactly the allowed primes for $k=5,6,7,8$; for $k=9$ the candidate $67$ is excluded. New: $23,29,37,43\in S_5$; $41,61\in S_7$; $67\notin S_9$. At $k=10$ only $p=67$ is undecided. *(Erratum, see §30: $67\in S_9$, so $S_9=S_{10}=C_9$; the exclusion of 67 was a precision artefact.)*
* **Theorem 2 (cyclotomic section criterion).** For $p=m+1$ prime, $\varphi(m)=2k+2$, $K=\mathbb Q(\zeta_m)$: if $\alpha\in K^+$ generates $D_K^{-1}$ with $B_\alpha(v,w)=\operatorname{Tr}(\alpha v\bar w)$ even unimodular on $O_K$ of signature $(k+1,k+1)$, and $\beta$ generates $P/\bar P$ with $\beta\bar\beta=1$, then $x(v)=\zeta_m v$, $y(v)=\beta\bar v$ give $\langle x,y\rangle\cong D_{2m}$ mapping onto $\operatorname{Aut}(H_p)$ on $P\subset O_K$: a section. Certified for $(m,p,k)=(28,29,5),(36,37,5),(42,43,5),(40,41,7),(60,61,7)$ by explicit matrices (`build_analytic.sage`), plus random-search certificates for $p=23,k=5$ and $p=43,k=6$.
* **Theorem 3 (non-splitting at the top layer) — retracted in §30.** $67\notin S_9$ (claimed; actually $67\in S_9$, see §30): a section would force $K=\mathbb Q(\zeta_{66})$ (degree 20 = rank) to act on $U^{10}$ with class number 1, so the invariant form is $B_{\alpha_0 w}$ with $w\in O_{K^+}^\times$; $\alpha_0$ has 3 positive places and the unit sign image (size 512) gives distribution $\{0{:}64,1{:}192,2{:}192,3{:}64\}$ of positive places — never 5, so signature $(10,10)$ is impossible.
* **Certificates** (all rerun): `verify_certs.sage` — 7 certificates with $Q$ even, $\det=\pm p^2$, signature $(k+1,k+1)$, SNF $(1^{d-2},p,p)$, isotropic order-$p$ element, $M^{\mathsf T}QM=Q$ of order $p-1$, $Y^2=1$, $Y^{\mathsf T}QY=Q$, $YMY^{-1}=M^{-1}$, quotient dihedral of order $2(p-1)$; `torsion_candidates.py` (candidate lists); `non_split_67_9.sage` (obstruction). Convergence: $\theta$ lifting in (K) is false in general (both split and non-split members lie in (K) with $Z(P)=1$), so §14's equivalence is trivial as stated; the $Z(P)=C_2$ class remains the open part. Scripts: `.ultramath/smxt17dko/m1/`, `certs/`, `search/`.

## 22. Update (18 December 2026): QSVD Schmidt spectra of metaplectic braid states — orbit classification, quantised gap, and the level-$N$ theta representation (swarm `smxt17dko` m4)

Settles Target 9 / `reality.tex` item 12 for the whole AFT metaplectic family $\mathcal M(p;r,\kappa,\lambda)$, all odd $N=2p+1$, on $V=\operatorname{Hom}(\mathbf 1,\psi_+^{\otimes4})$ (dimension $p+1$) with the $2|2$ cut.

* **Theorem 1 (Weil normal form).** With $\zeta_0=R^{\psi_+\psi_+}_{\mathbf 1}$, $a\equiv r/4$, $c\equiv(r+N)/2\pmod N$: $\rho(s_1)=\rho(s_3)=\zeta_0 T_a$, $\rho(s_2)=\zeta_0S_cT_aS_c^{-1}$, $H=\kappa S_c$, where $T_b=\operatorname{diag}(w^{bi^2})$, $w=e^{2\pi i/N}$, and $(S_c)_{ij}=\frac{2}{\sqrt N}\cos(2\pi cij/N)$ ($i,j\ge1$), $(S_c)_{00}=N^{-1/2}$, $(S_c)_{0j}=\sqrt{2/N}$.
* **Theorem 2 (braid image).** The projective braid image is $PSL(2,\mathbb Z/N)$ (order $\frac{N^3}2\prod_{q\mid N}(1-q^{-2})$) and $|G|=|PSL(2,\mathbb Z/N)|\cdot\operatorname{ord}(\zeta_0)$ (with $\operatorname{ord}\zeta_0=8$ when $N\equiv3\bmod4$). Orders reproduced: $N=3$: 96; $N=5$: 120/240; $N=7$: 1344; $N=9$: 648/1296; $N=13$: 1092/4368.
* **Lemma O and Theorem 3 (orbit and spectra).** The orbit of the vacuum state is in bijection with $\mathbb P^1(\mathbb Z/N)$ (size $N\prod_{q\mid N}(1+1/q)$); the state of type $Q\mid N$ has Schmidt spectrum $\kappa_Q=(\tfrac1Q,(\tfrac2Q)^{(Q-1)/2},0^{(N-Q)/2})$, multiplicity $M(Q)=\prod_{q^k\parallel N}\phi_q(e_q)$ and counts $C(Q)=\frac{N\varphi(N)}2\operatorname{ord}(\zeta_0)M(Q)$ in the finite braid image. For prime $N$: fractions $1/(N+1)$ and $N/(N+1)$ — correcting the fraction $(N+1)/(N+2)$ printed in §17 to $N/(N+1)$ (as its own counts $24/72,20/100,168/1176$ give).
* **Consequences.** The minimal non-zero squared Schmidt coefficient is exactly $1/N$ (a genuine gap, unlike the dense Fibonacci $B_4$ case) and distinct spectra are $\ge 1/N^2$ apart: additive-error QSVD at precision $<1/(2N)$ decides "product vs entangled" and $<1/(2N^2)$ identifies the spectrum. Exactly, a word of length $L$ gives a $2\times2$ matrix in $SL(2,\mathbb Z/N)$ (multiply $L$ matrices), and $Q=N/\gcd(C,N)$ from its first column ($O(L)$ ring ops instead of $O(LN^3)$). No orbit-level Schmidt statistic distinguishes the AFT parameters beyond $(N,\operatorname{ord}\zeta_0)$ — the §17 length-3 observation holds for all words.
* **Certificates** (rerun): `verify_ident.sage` (30 cases, `ALL CHECKS PASSED`), `orbit_exact_general.sage`, `orbit_p1_check.py` (`matches True` for all listed $N$), plus `orders_fp.py`, `distribution_check.sage`, `complexity_check.sage` recorded. Assumed input: the classical level-$N$ theta/Weil representation (Lemma W), verified only in finite instances. Limits: only $\psi_+^{\otimes4}$ with the $2|2$ cut; word-length ball distribution open. Scripts: `.ultramath/smxt17dko/m4/`, `work/`.

## 23. Update (18 December 2026): two-primary anti-involutions — the complete order-16384 census and a criterion beyond two blocks (swarm `smxt17dko` m2)

Extends §15 (order-4096 census, two-block classification, open items).

* **Theorem 1 (order-16384 census; completes §15).** Among the **307** isometry classes of real $2$-primary metric groups of order $2^{14}$, exactly **190** admit an anti-involution and **117** do not. *(Erratum, see §28: 249 classes, 154 YES, 95 NO.)* All 11 classes left open in §15 are resolved: 9 by Cadical195 UNSAT, 2 (indices 46, 58: $E_1^4+C_3(5)+C_3(7)$ and $E_1^3+F_1+C_3(5)+C_3(7)$) by Theorem 2. YES certificates: 125 explicit matrices verified by full enumeration of the 16384 elements + 65 by the exponent-$\le4$ criterion.
* **Theorem 2 (arbitrary $E_1/F_1$ sum + two $C_R$ blocks, $R\ge3$).** If $B$ is an orthogonal sum of $E_1,F_1$ blocks (arbitrary rank) and $a,b$ are odd, then $B\oplus C_R(a)\oplus C_R(b)$ admits an anti-involution iff $a+b\equiv0\pmod8$. For $a+b\equiv4\pmod8$ this gives an infinite family with arbitrarily many blocks. *Proof:* write $\sigma$ in block coordinates, reduce to the congruences $P\in O(Q_B)$, $P^2=I$, $P\widetilde Q=\widetilde Q\bar S$, $S^2+2^{R-1}\widetilde R\widetilde Q=I\bmod 2^R$, and the value condition $g_S(v)=q_C(Sv)+q_C(v)=-q_B(Qv)$; a mod-4 check over $M_2(\mathbb F_2)$ forces $\bar S=J=\bigl(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\bigr)$; then $S^2+2^{R-1}\gamma J\equiv I\pmod{2^R}$; base check at $R=3$ (all $64$ matrices with $g_S\in\{0,\frac12\}$ have $\bar S=J$, none of the $32$ isometries satisfies the congruence, and the $8$ with $g\equiv0$ have $S^2=I+4J$ or $-I$) plus descent $R\to R-1$.
* **Theorems 3–4 and Corollary 5 (exponent-2 low part).** For $2B=0$, $R\ge3$, $a+b\equiv4\pmod8$: $B\oplus C_3(a)\oplus C_3(b)$ admits an anti-involution iff $B$ has a $C_1$ block (Theorem 3; sufficiency via the atoms $A_1=C_1(1)\oplus C_1(3)$, $A_2=C_1(1)^4$, $A_3\cong A_2$ with explicit matrices), while for $R\ge4$ it never does (Theorem 4, base check $R=4$: 512 matrices, none with $S^2\equiv I$ or $I-8J\bmod16$). Combined: $B\oplus C_R(a)\oplus C_R(b)$ admits an anti-involution iff $a+b\equiv0\pmod8$, or $R=3$, $a+b\equiv4\pmod8$ and $B$ has a $C_1$ block.
* **Theorem 6 (overlap calculus).** The 764 block multisets with at most two blocks and total exponent $\le12$ fall into 647 isometry classes and all 117 overlap relations are certified by explicit integer isometry matrices (`overlap_certs_cost12.json`).
* **Observation 7 (verified, not proved).** In the 603 raw real buckets (523 canonical classes, §28) of order $\le2^{14}$, every YES class has an even number of cyclic factors of maximal order; all 82 classes with odd top count are NO.
* **Complexity.** The decision problem is in NP; Theorems 2–4 give polynomial criteria on the families above; no NP-hardness.

Certificates rerun: `theorems234_check.py`, `assemble16384.py` (`classes 307 YES 190 NO 117 open 0 bad 0`), `verify_yes_numpy.py` (`125 bad 0`), `overlap_certs.py 12` (`117 edges`, `bad 0`), `parity_check.py` (`TOTAL real 603 YES 407 odd_top 82 odd_YES 0`). Files: `.ultramath/smxt17dko/m2/`.

## 24. Update (18 December 2026): rank-23 determinant-8 lattices — rootless construction, Niemeier obstruction, theta-space analysis and the Golay-gluing $m=1024$ layer (swarm `smxt17dko` m5)

Partial results on Target 2 (§6 "Still open"): the definite rank-23 $\Delta_3^2$ genus.

* **Rootless rank-23 determinant-8 lattice.** An explicit positive-definite even rootless lattice $L_{\rm rootless}$ of rank 23 and determinant 8: the index-2 sublattice of the orthogonal complement of a root in the Niemeier lattice $N(A_1^{24})$. Discriminant group cyclic $\mathbb Z/8$ (SNF $[8]$), discriminant form $C_3(7)$: values $0^2,(7/16)^2,(3/4)^2,(15/16)^2$. Certificate `rootless_A1_24.json` / `a1_24_rootless.py`.
* **Niemeier codim-1 obstruction.** If $N$ is rank-24 even unimodular (any Niemeier lattice) and $L\subset N$ has rank 23, $\det L=8$ and no roots, then $A_L$ is cyclic ($\mathbb Z/8$), never $(\mathbb Z/2)^3$. So no rootless rank-23 determinant-8 lattice with discriminant form $\Delta_3^2$ embeds in a rank-24 even unimodular lattice. Proof: with $M=N\cap(L\otimes\mathbb Q)=w^\perp$, $8=\det L=[M:L]^2 w^2$ gives either $[M:L]=1$ (cyclic) or $w$ a root with $R(M)=A_1^m$, which forces $N=N(A_1^{24})$, $R(M)=A_1^{23}$ and the explicit cyclic lattice above.
* **Theta-series space.** The six forms $\theta_0^{23-4b}F^b$ ($b\le5$) span a 6-dimensional space $V$ of weight $23/2$ level 4; $\theta_{G_0}$ of $G_0=\operatorname{diag}(A_1,D_6,E_8,E_8)$ lies in $V$: coefficients $(1,496,72192,2547712,5570560,3145728)$ giving $1+542q+92052q^2+\dots$; the coefficient matrix over $q^0,\dots,q^{40}$ has SNF $\operatorname{diag}(1,\dots,1)$. An integer form in $V$ with $a_1=0$, $a_2=9264$ and nonnegative coefficients through $q^{80}$ exists ($\theta_0^{23}-46\theta_0^{19}F+10^4\theta_0^{15}F^2+10^4\theta_0^{11}F^3+10^4\theta_0^7F^4-10^4\theta_0^3F^5$): theta positivity alone cannot rule out a rootless $\Delta_3^2$ class.
* **The Golay-gluing $m=1024$ sublayer (complete).** With $C_{23}$ the shortened extended binary Golay code, the 10-dimensional doubly-even self-orthogonal $H\subset C_{23}$ with $\min\mathrm{wt}\ge8$ form exactly **3** $S_{23}$-orbits, represented by $H_k=\{c\in C_{23}:\ \sum_{i=1}^k c_i=0\}$, $k=1,2,3$, with orbit sizes $23,253,1771=\binom{23}{k}$ and weight enumerators $(A_8,A_{12},A_{16})=(330,616,77),(266,616,141),(250,648,125)$. All three lattices $L_{H_k}=A_1^{23}+H_k$ have rank 23, det 8, 46 roots ($A_1^{23}$), discriminant form $\Delta_3^2$; $|\operatorname{Aut}(H_k)|=887040,80640,5760$, $|O(L)|=2^{23}|\operatorname{Aut}(H_k)|$; $k=1,2$ are surjective and split, $k=3$ non-surjective; mass $83/3720515420160$.
* **Sampled non-full-root classes.** 67 pairwise non-isometric $\Delta_3^2$ lattices found by Kneser neighbour walks (root ranks $7$–$21$; one class with $A_1^7$); 23 mass-dominant classes have $|O(L)|$ computed exactly, total mass $1.1358339\times10^{-6}\approx72\%$ of the genus mass (census, not completeness).

Open: the full rank-23 $\Delta_3^2$ classification and the rootless question (neither a rootless $\Delta_3^2$ lattice nor a proof of nonexistence); $m\ge32$ layers other than the Golay-gluing sublayer; non-Golay doubly-even $[23,10,8]$ codes. Certificates rerun: `a1_24_rootless.py`, `m1024_codes3.py`, `m1024_full.py`, `verify_m1024.py`, `theta_seed.sage`, `satlat.sage`, `milp_roots.py`. Files: `.ultramath/smxt17dko/m5/`.

## 25. Update (19 December 2026): QSVD Schmidt spectra — word-length balls, the six-anyon $\mathrm{Sp}(4)$ Weil model, and product categories (swarm `smxtlhid8` m2)

Extends §22 (which treated $\psi_+^{\otimes4}$ with the $2|2$ cut) and settles the word-length ball item and the six-anyon computation for $N=3,5,7,9$.

* **Theorem 1.1 (universality of the generating pair).** For every odd $N=2p+1$ and admissible $r$ (any $\kappa,\lambda$), the projective braid generators on $V=\operatorname{Hom}(\mathbf 1,\psi_+^{\otimes4})$ are $A=E_{12}(u)$, $B=E_{21}(v)$ with $u=2a$, $v=-2a\,c^{-2}$, and $uv\equiv-1\pmod N$; hence $(A,B)$ is conjugate in $\mathrm{GL}(2,\mathbb Z/N)$ to $(E_{12}(1),E_{21}(-1))$. Consequently the Cayley graph, word metric, diameter and every ball/random-walk spectral distribution depend only on $N$, not on $(r,\kappa,\lambda)$ (verified for all admissible $r$ and odd $N\le29$).
* **Theorem 2.2 (growth series).** With $S=\{E_{12}(1)^{\pm1},E_{21}(-1)^{\pm1}\}$ the shells of $\mathrm{PSL}(2,\mathbb Z)$ are $1,4,12,25,48,96,192,\dots$, $\mathrm{shell}_d=3\cdot2^d$ ($d\ge4$), and $|B_d|=3\cdot2^{d+1}-6$ ($d\ge3$), via the normal-form length formula (Lemma 2.1).
* **Finite quotients (Prop. 3.1–3.2, census).** $d_0(N)=\lceil g(N)/2\rceil$ and $g(N)\in\{2d_0-1,2d_0\}$; $\lceil\log_\varphi N\rceil\le g(N)\le2\lceil\log_2((|G_N|+6)/3)\rceil$ ($\varphi=(1+\sqrt5)/2$). Exact shells, diameter, $d_0$, girth and $Q$-type distributions for all $3\le N\le120$ (`wl_census.json`, `wl_summary.csv`): e.g. $d_0=13$ only at $N=103$; the ball $Q$-distribution converges to the uniform distribution over $G_N$; exact random-walk total-variation tables for $N=3,5,7,9,15$, $L\le12$.
* **Six-anyon sector $\psi_+^{\otimes6}$ (Theorem 4.3).** $\dim\operatorname{Hom}(\mathbf 1,\psi_+^{\otimes6})=(N^2+1)/2$; exact $B_6$ braid matrices for $p=1,2,3,4$ are unitary and satisfy the braid relations; the vacuum orbit has size $(N+1)(N^2+1)=|\mathbb P^3(\mathbb Z/N)|$ for $N=3,5,7$ ($40,156,400$) and $1080$ for $N=9$, and spans $V$; for $N=3$ the projective braid image has order $25920=|\mathrm{PSp}(4,3)|$. All $3|3$ Schmidt spectra are rational and flat on their support $r\mid N$: $\kappa_r^{(6)}=(1/r)^{\times r}\oplus0^{N-r}$ with multiplicities $N=3:\{1{:}16,\,3{:}24\}$, $N=5:\{1{:}36,\,5{:}120\}$, $N=7:\{1{:}64,\,7{:}336\}$, $N=9:\{1{:}144,\,3{:}288,\,9{:}648\}$. Conjecture: for all odd $N$ the vacuum orbit is in bijection with the Lagrangian subgroups of $(\mathbb Z/N)^4$ and the projective image is $\mathrm{PSp}(4,\mathbb Z/N)$.
* **Other tuples and categories.** For $N=3,5,7,9$ the all-$\psi_-$ four-anyon orbit has the same orbit size and Schmidt-spectrum distribution as $\psi_+^{\otimes4}$. For $\mathrm{Ising}\boxtimes\mathrm{Ising}$: orbit of $6$ states, $2$ product and $4$ maximally entangled $(1/4)^{\times4}$; weighted by the $192$ Ising group elements, counts $64/128$. A product-category Schmidt tensor rule gives gap $\ge$ product of the factor gaps.
* **Complexity/query remark (Prop. 6.1).** On the four-anyon $2|2$ cut, $\rho_0=|\mathbf 0\rangle\langle\mathbf 0|$ and any type-$Q=N$ orbit state have fidelity $F(\rho_0,\rho_1)=\langle\mathbf 0|\rho_1|\mathbf 0\rangle=1/N$; Helstrom error $P_e=(1-\sqrt{1-1/N})/2\le1/(2N)$ (and $\le\frac12N^{-k}$ for $k$ copies). The precision $\eta=\Theta(1/N)$ is intrinsic to eigenvalue estimation, not a state-copy lower bound; chirality is invisible to every orbit-level Schmidt statistic by §17 Theorem 1.

**Open:** a general proof of the $\mathrm{PSp}(4,\mathbb Z/N)$ / Lagrangian-orbit conjecture and of the multiplicities at composite $N$; mixed tuples $(\psi_+,\psi_+,\psi_-,\psi_-)$ (need the full $4$-anyon Racah matrix); $n>6$ and other cuts; general non-product categories; unconditional quantum query lower bounds; an exact diameter/girth formula for $\mathrm{PSL}(2,\mathbb Z/N)$.

Scripts (all rerun, outputs identical): `.ultramath/smxtlhid8/m2/work/` — `psl2z_formula.py`, `universality_check.py`, `wl_census.py` (json/csv), `wl_randomwalk.py`, `braid6.py`, `verify6_braid.sage`, `certify6_cut33.sage`, `group6_p1.sage`, `psi4_compare.sage`, `ising_prod.sage`.

## 26. Update (19 December 2026): $\mathbb Z_2^T$ structures on centres beyond the pointed and swap sectors (swarm `smxtlhid8` m3)

Extends §20 ("Limits": exotic part of $\operatorname{BrPic}(\mathcal C)$ for non-pointed $\mathcal C$; chirality detection beyond the pointed sector) and §7.

* **Theorem A (centre blindness to chirality in the non-pointed sector).** For every UMTC $\mathcal D$ put $\mathcal C=\mathcal D\boxtimes\mathcal D$ and $\mathcal C'=\mathcal D\boxtimes\mathcal D^{\mathrm{rev}}$. Then $\mathcal C$ and $\mathcal C'$ have isomorphic Grothendieck fusion rings, $\mathcal C'$ is non-chiral ($(\mathcal C')^{\mathrm{rev}}=\mathcal D^{\mathrm{rev}}\boxtimes\mathcal D\cong\mathcal D\boxtimes\mathcal D^{\mathrm{rev}}$), and $Z(\mathcal C)\cong Z(\mathcal C')\cong\mathcal D\boxtimes\mathcal D^{\mathrm{rev}}\boxtimes\mathcal D\boxtimes\mathcal D^{\mathrm{rev}}$ as braided categories (factor swaps). For $\mathcal D$ one of the eight Ising-type categories or Fibonacci, $\mathcal C$ is chiral (twist multiset not conjugation-invariant: $\zeta^{-\nu}\notin\{1,-1,\zeta^\nu,-\zeta^\nu,\zeta^{2\nu}\}$; $\{1,\xi,\xi^2\}$ with $\xi=e^{4\pi i/5}$ respectively). Hence for these non-pointed chiral $\mathcal D$ the two categories $\mathcal D\boxtimes\mathcal D$ (chiral) and $\mathcal D\boxtimes\mathcal D^{\mathrm{rev}}$ (non-chiral) have identical centre data — same $\mathbb Z_2^T$ structures, coherences and fixed-tuple signature multisets — so no centre signature detects chirality in the non-pointed sector. (The general statement "if $\mathcal D$ is chiral then $\mathcal D\boxtimes\mathcal D$ is chiral" is proved for these families only.)
* **Theorem B (rigidity of the smallest non-pointed centres).** $\operatorname{BrPic}(\mathrm{Ising}_\nu)=1$ ($\nu$ odd) and $\operatorname{BrPic}(\mathrm{Fib})=1$. Proof: (i) the twist-preserving permutation group $\operatorname{Aut}_{\mathrm{perm}}(d^2,\mathrm{twist},\mathrm{fusion})$ of $Z(\mathrm{Ising}_\nu)$ and of $Z(\mathrm{Fib})$ is trivial; (ii) the soft braided autoequivalence coherence system for $Z(\mathrm{Ising})$ has $nv=100$, rank $91$, trivial Smith torsion, nullity $9$, and gauge image of full rank $9$ (solution torus $=$ gauge), so no nontrivial soft braided autoequivalence; for Fibonacci $u=v^2$ is exactly the gauge locus; (iii) Ising and Fibonacci have a unique indecomposable module category (the regular one: Ising's $M_\sigma^2=I+M_\psi$ forces every connected component to be the 3-vertex star; Fibonacci's $M_\tau^2=I+M_\tau$ has only the rank-2 solution; enumeration through rank 6 confirms), so $\operatorname{BrPic}=\operatorname{Aut}^\otimes=1$. Consequently the only anti-braided autoequivalence of $Z(\mathcal C)$ is $\tau_0$ up to natural isomorphism; every $\mathbb Z_2^T$ structure is swap-type, and the complete fixed-tuple signature multisets are those of $\operatorname{sig}(M)=(M(M+1)/2,M(M-1)/2)$: for Ising $M$-distribution ($n=1..6$) $n=4$: $48\times(0,0),32\times(1,0),1\times(3,1)$; $n=6$: $396\times(0,0),272\times(1,0),60\times(3,1),1\times(10,6)$; for Fibonacci $n=10$: $10\times0,166\times1,210\times2,252\times3,210\times5,120\times8,45\times13,10\times21,34\times1$.
* **Theorem C (exotic non-pointed $\mathbb Z_2^T$ structures from pointed factors).** Let $P=(A,q)$ be pointed with an exotic anti-involution $\sigma_P$ of $Z(P)$ and $D$ a UMTC with $\operatorname{BrPic}(D)=1$. Then $\mathcal C=P\boxtimes D$ is non-pointed and $\sigma=\sigma_P\boxtimes\tau_0^D$ is an exotic anti-braided involution on $Z(\mathcal C)=Z(P)\boxtimes Z(D)$; its fixed simples are $(x,(a,a))$ with $x\in K=\operatorname{Fix}(\sigma_P)$, $a\in\operatorname{Irr}(D)$, and on a fixed tuple the signature is $\bigl(M(M+1)/2,M(M-1)/2\bigr)$ if $\sum_i x_i=0$ and $(0,0)$ otherwise, where $M=\dim\operatorname{Hom}_D(\mathbf 1,a_1\otimes\cdots\otimes a_n)$ (so the multiset at length $n$: $|K|^{n-1}$ copies of $\operatorname{sig}(M)$ for each fixed $D$-tuple — $\operatorname{sig}(0)=(0,0)$ — plus $|K|^n-|K|^{n-1}$ copies of $(0,0)$ per $D$-tuple). For $A=\mathbb Z_2^2$ the pointed census reproduces §20: $q_{\mathrm{hyp}}$ has $22$ anti-involutions ($16$ exotic, $4$ preserve, $2$ swap; exotic profile $\{4{:}12,8{:}4\}$), $q_{\mathrm{ch}}$ has $6$ ($4$ exotic, $2$ swap; $\{4{:}3,8{:}1\}$), with explicit exotic $|K|=8$ matrices. For $P=(\mathbb Z_2^2,q_{\mathrm{hyp}})$, $D=\mathrm{Ising}$, the signature multisets at $n=1,2,3$ are: swap type (pointed factor $|K_P|=4$; the centre $\tau_0^{\mathcal C}$ has $12=|{\rm Irr}\,\mathcal C|$ fixed simples) $\{(0,0){:}11,(1,0){:}1\}$; $\{(0,0){:}132,(1,0){:}12\}$; $\{(0,0){:}1568,(1,0){:}160\}$; exotic $|K_P|=8$: $\{(0,0){:}23,(1,0){:}1\}$; $\{(0,0){:}552,(1,0){:}24\}$; $\{(0,0){:}13184,(1,0){:}640\}$; preserve $|K_P|=16$: $\{(0,0){:}47,(1,0){:}1\}$; $\{(0,0){:}2256,(1,0){:}48\}$; $\{(0,0){:}108032,(1,0){:}2560\}$. So exotic non-pointed structures exist and have signature multisets distinct from the swap-type ones.
* **Theorem D (exact $\operatorname{Aut}^\otimes$ of $\mathrm{Ising}^{\boxtimes2}$).** $|\operatorname{Aut}^{\otimes}(\mathrm{Ising}_\nu)|=|\operatorname{Aut}^{\otimes}(\mathrm{Fib})|=1$ and $|\operatorname{Aut}^{\otimes}(\mathrm{Ising}^{\boxtimes2})|=16$: the $8$ fusion-ring automorphisms are all feasible, each with coherence solution $\mathbb T^9\times\mathbb Z/2$ modulo a full-rank ($9$) gauge image, giving $8\cdot2$. The factor-preserving subgroup has order $2$, so there are $8$ exotic (non-factor-preserving) tensor autoequivalence cosets; $16\le|\operatorname{BrPic}(\mathrm{Ising}^{\boxtimes2})|$.
* **Permutation-symmetry census (§6).** $|\operatorname{Aut}_{\mathrm{perm}}(d^2,\mathrm{twist},\mathrm{fusion})|$ / $|\operatorname{Aut}_{\mathrm{perm}}(d^2,\mathrm{fusion})|$ (upper bounds for $|\operatorname{Aut}^{\mathrm{br}}(Z(\mathcal C))|$): Ising $1/8$; Fib $1/2$; $\mathrm{Ising}^{\boxtimes2}$ $32/98304$; $\mathrm{semion}\boxtimes\mathrm{Ising}$ $16/12288$; $\mathrm{Fib}\boxtimes\mathrm{Ising}$ $1/16$; $\mathrm{semion}^{\boxtimes2}\boxtimes\mathrm{Ising}$ $64/196608$. For $Z(\mathrm{Ising}^{\boxtimes2})$ the twist-preserving fusion symmetry bound is $32$ while $|\operatorname{Aut}^\otimes|=16$: fusion/twist data overcount.

**Open:** the exact $\operatorname{BrPic}$ of $\mathrm{Ising}^{\boxtimes2}$ (whether the 8 exotic autoequivalences yield exotic anti-braided involutions needs the $\theta$-action $h\mapsto\tau_0h\tau_0^{-1}$); chirality detection for non-pointed pairs other than $\mathcal D\boxtimes\mathcal D$ vs $\mathcal D\boxtimes\mathcal D^{\mathrm{rev}}$; full signature multiset for arbitrary non-pointed centres; products with $\operatorname{BrPic}(D)\ne1$.

Scripts (all rerun, outputs identical): `.ultramath/smxtlhid8/m3/scripts/` (`01_ising_pentagon.sage`, `02_aut_perm_tables.sage`, `03_aut_tensor.sage`, `04_module_categories.py`, `05_pointed_exotic.py`, `06_signature_tables.py`, `07_soft_braided.sage`), outputs in `out/`.

## 27. Update (19 December 2026): the rank-23 $\Delta_3^2$ genus — no rootless lattice, det-2 Niemeier reduction and complete type-level determination for $m\ge16$ (swarm `smxtlhid8` m1)

Answers the rootless question of §24 negatively and extends the full-root layer classification.

* **Theorem 1 (no rootless $\Delta_3^2$ lattice).** Every positive-definite even rank-23 lattice $L$ with $A_L\cong\Delta_3^2$ contains a root. Proof: choose nonzero isotropic $x\in A_L$ and $M=\pi^{-1}(\langle x\rangle)$; then $M$ is even of rank 23 and $\det M=2$. Gluing $M$ with $\langle2\rangle$ along the diagonal gives a Niemeier lattice $N$ with $M=w^\perp$ for a root $w$. A character $f:M\to\mathbb Z/2$ with $f(r)=1$ on all roots satisfies $f|_{Q(M)}$ sends every root to $1$; since adjacent simple roots $\alpha,\beta$ of any non-$A_1$ ADE component have $\alpha+\beta$ a root, $1=f(\alpha+\beta)=f(\alpha)+f(\beta)=0$, so $R(M)$ is a union of $A_1$'s; among the 32 Niemeier complements only $A_1^{24}\to A_1^{23}$ qualifies, so $M=A_1^{23}+\tfrac12C_{23}$ (shortened Golay). For every $f$ with $f(q_i)=1$ one has $f(x)=(x,v)\bmod2$ with $v=\tfrac12\sum b_iq_i$, all $b_i$ odd, $v^2=\tfrac12\sum b_i^2\equiv\tfrac12\pmod1$; then $L=\ker f$ has $L^\vee=M^\vee+\mathbb Z(v/2)$ with $v/2\bmod L$ of order $8$, so $A_L\cong\mathbb Z/8\ne\Delta_3^2$. (Certificates: all $2^{11}$ extensions checked, SNF $(8)$ each.)
* **Theorem 2 (Niemeier codim-1 classification).** Every even positive-definite rank-23 lattice $M$ of determinant $2$ is $w^\perp\subset N$ for a root $w$ of a Niemeier lattice; the possible root systems are the 32 pairs $C^\perp\oplus(R(N)\setminus C)$, of which 19 have full rank ($A_1^{23}$, $A_1^3D_4^5$, $A_1^3A_5^4$, $A_1A_3A_7^2D_5$, $A_1D_4D_6^3$, $A_1D_6D_8^2$, $A_5E_6^3$, $A_1A_9^2D_4$, $A_1A_{11}D_5E_6$, $A_5A_{11}D_7$, $A_1A_{15}D_7$, $A_{17}D_6$, $A_1D_8E_7^2$, $D_6D_{10}E_7$, $A_1D_{10}D_{12}$, $A_1D_{14}E_8$, $D_{16}E_7$, $A_1D_{22}$, $E_7E_8^2$).
* **Theorem 3 (det-2 parameterisation).** Every $L$ in the $\Delta_3^2$ genus is an index-2 sublattice $L=\ker f\subset M$ of a det-2 lattice $M$; $A_L\cong\Delta_3^2$ iff $f(x)=(x,v)\bmod2$ for some $v\in M$, and $A_L\cong\mathbb Z/8$ otherwise.
* **Full-root reduction.** For full-root $L$ the pair $(m,R(L))$ with $\det R(L)=8m^2$ lies in an explicit list of **192 pairs** (so $m\in\{1,2,3,4,6,8,9,10,12,16,18,20,24,32,36,64,128,256,512,1024\}$), eliminating 1071 of the 1263 rank-23 ADE types; 75 of the 192 types are realised by explicit Glue/Gram constructions (`fullroot_realized.json`, 19 matrices `M_*.json`).
* **Theorem 4 (complete type-level classification for $m\ge16$).** Exactly 17 root-system types occur: six at $m=16$ ($A_1^5D_4D_6D_8$ 206 roots; $A_1^5D_6^3$ 190; $A_1^3D_4^3D_8$ 190; $A_1^3D_4^2D_6^2$ 174; $A_1A_3A_7^2D_5$ 166; $A_1D_4^4D_6$ 158), four at $m=32$ ($A_1^7D_4D_6^2$ 158; $A_1^5D_4^3D_6$ 142; $A_1^3A_3^2A_7^2$ 142; $A_1^3D_4^5$ 126), and one each at $m=36$ ($A_1^3A_5^4$), $64$ ($A_1^9D_4^2D_6$ 126; $A_1^7D_4^4$ 110 — two at $m=64$), $128$ ($A_1^{11}D_4^3$), $256$ ($A_1^{15}D_4^2$), $512$ ($A_1^{19}D_4$), $1024$ ($A_1^{23}$); the other 41 candidate pairs with $m\ge16$ are empty. (Exclusions use uniqueness up to isometry of the parent det-2 lattices, certified by Niemeier glue-code symmetry scripts; the Weyl transitivity on full-rank index-2 subsystems is checked.)
* **Theorem 5 ($m=1024$ layer).** The only isometry classes are the three shortened-Golay codes $H_1,H_2,H_3$ of §24 (there is no non-Golay doubly-even $[23,10,8]$ code class in this layer); the parent $M=A_1^3D_4^5$ reproduces $H_3$.

Open: exact multiplicities of isometry classes within each realised $(m,R)$ type (the earlier exhaustive count stays 102 classes for $m\le30$, $m\ne16$, plus the three at $m=1024$); the non-full-root part of the genus (reduced to $\operatorname{Aut}(M)$-orbits on $M/2M^\vee$ for the 32 det-2 root systems); splitting/surjectivity of the new full-root classes. Scripts: `.ultramath/smxtlhid8/m1/` (`explore_det2.py`, `det2_list.py`, `det2_check.py`, `zero_candidates.py`, `run_all_fullroot.py`, `verify_m1024.py`, `check_W_transitive.py`, `check_sym_Niemeier.py`, `check_orbit_D10E72.py`); all rerun.

## 28. Update (19 December 2026): anti-involutions beyond two blocks, correction of the §15/§23 census counts, order $2^{16}$ and the homogeneous four-block theorem (swarm `smxtlhid8` m7)

* **Erratum: corrected census counts (§15, §23).** The bucket key in `census4096.cpp`/`census16384.cpp` concatenated the group-type modulus list in block-generation order, so isometric forms with different block decompositions (e.g. $C_1(3)^8\oplus C_2(1)\oplus C_2(3)$ vs $C_1(3)^6\oplus E_1\oplus C_2(1)^2$, with an explicit isometry matrix checked on all 4096 elements) fell in different buckets. Re-bucketing the stored representatives by (sorted group type, $N_q$) — complete by §10 Theorem A — gives: order $2^{12}$: **137** classes (**93** YES, **44** NO), not 159 (107/52); order $2^{14}$: **249** classes (**154** YES, **95** NO), not 307 (190/117); totals $\le2^{14}$: **523** classes (357 YES, 166 NO), not 603 (407/196). Orders $2^e$, $e\le10$, are unchanged ($1,3,8,17,37,71$; $53/18$ at $2^{10}$), and verdicts agree inside every collision group.
* **Order $2^{15}$:** non-square order, so no form admits an anti-involution. **Order $2^{16}$:** $22\,856$ real block multisets collapse to **442** canonical real classes: **253** admit an anti-involution (44 by the exponent-$\le4$ criterion, 209 explicit matrices verified over all $65536$ elements) and **189** do not (187 Cadical195 UNSAT, 2 by §23 Theorem 2: $E_1^5C_3(5)C_3(7)$, $E_1^4F_1C_3(5)C_3(7)$). (Rerun: 440/442 verdicts reproduced identically; the two remaining are exactly the Theorem-2 cases.)
* **Theorem 4.1 (homogeneous four-block cyclic forms).** For $r\ge3$ and odd $t_1,\dots,t_4$, $C_r(t_1)\oplus C_r(t_2)\oplus C_r(t_3)\oplus C_r(t_4)$ admits an anti-involution iff $\#\{i:t_i\equiv1\pmod4\}=2$ and $t_1t_2t_3t_4\equiv1\pmod8$, equivalently $\{t_i\bmod8\}\in\{(1,1,3,3),(1,1,7,7),(1,3,5,7),(3,3,5,5),(5,5,7,7)\}$; in particular $C_r(t)^{\oplus4}$ admits none for $r\ge3$. Necessity: the reduction mod 8 of an anti-involution solves $M^2\equiv I$, $M^{\mathsf T}TM\equiv-T\pmod8$, feasible exactly for those five multisets (exact $\mathbb F_2$ Hensel lifting, 20 matrices mod 2 lifted mod 4 and 8); sufficiency by the doubling/swap lemma ($B\oplus B$, $B\oplus(-B)$). Cross-checked against the census at $r=3,4$ (38 real reps, 0 mismatches).
* **Overlap identities:** 92 of the 117 cyclic–cyclic edges of §23 Theorem 6 are proved by the two explicit parametric families $C_r(a)\oplus C_r(b)\cong C_r(a+4b)\oplus C_r(4a+bc^2)$ ($c\equiv-ab^{-1}\bmod 2^r$) and $C_r(a)\oplus C_s(b)\cong C_r(a+2^db)\oplus C_s(2^da+bc^2)$ ($d=s-r\ge1$); the remaining 25 (22 $C$–$E/F$ adjacent, 3 $F\oplus F\leftrightarrow E\oplus E$) stay matrix-certified.
* **Parity and symmetries (verified up to $2^{16}$):** every YES class of order $\le2^{16}$ has an even number of cyclic factors of maximal order (66 odd-top classes at $2^{16}$, all NO; strengthens §23 Observation 7); multiplication by an odd unit (trivial), $t\mapsto t+4$ at one exponent level, and the global exponent shift $+1$ when all exponents are $\ge3$ preserve the verdict (14 counterexamples at minimum exponent $2$).

Open: general criterion for arbitrary block multisets with $\ge3$ blocks; proof of the symmetries and of the parity theorem; complexity (in NP; no polynomial algorithm or NP-hardness); hand proof of the 25 non-cyclic overlap identities. Scripts: `.ultramath/smxtlhid8/m7/work/` (`correction.py`, `census16.cpp`, `verify_buckets.cpp`, `solve16.py`, `verify_full.cpp`, `weak8_4blocks.py`, `theorem_C4.py`, `overlap_families.py`).

## 29. Update (19 December 2026): the block criterion (BC′) and the realification index — proved modulo the §10 completeness theorem, mixed-prime factorisation, and explicit anti-isometries through order 4096 (swarm `smxtlhid8` m8)

* **Theorem 1 ((BC′) is a theorem modulo the $2$-primary classification).** For every finite metric group $(A,q)$: real $\iff$ twist-real ($N_q(v)=N_q(-v)$) $\iff$ all $\tau_n(q)\in\mathbb R$. Proof: real $\Rightarrow$ twist-real is trivial; twist-real $\iff$ all $\tau_n$ real is Fourier inversion; twist-real $\Rightarrow$ real: $N_{-q}=N_q$ and $(A,N_q)$ determines the isometry class (§10 Theorem A), so $(A,q)\cong(A,-q)$. For $2$-primary groups this is the block congruence (BC) (explicit block Gauss sums). Consequently §§8.1, 15, 16, 19 hold **unconditionally modulo the Kawauchi–Kojima/Miranda classification** (Geiko–Moore Theorem 4.2 is no longer needed); the remaining input is isolated as the normal-form statement NF (same group type and same $\theta_\ell$ for all gaps $\implies$ isometric), equivalent to the $2$-primary half of §10 Theorem A.
* **Theorem 2 (mixed/odd realification index).** With $C=\bigoplus_p C_p$: $m(C)=\prod_p m_p(C_p)$, where $m_p=1$ if $C_p$ is real, $m_p=\infty$ if $p$ is odd and $C_p$ chiral, and $m_2=m(C_2)$ is given by §19 (unconditional by Theorem 1).
* **Certified computations.** (BC) $\Leftrightarrow$ $N_q$-symmetry and NF hold for all $71\,197$ block multisets of total exponent $\le13$ (order $\le8192$), $10\,319$ criterion-satisfying, $0$ mismatches. Explicit integer anti-isometry matrices are produced and verified for every criterion-satisfying cyclic-block multiset of total exponent $\le12$ (order $\le4096$): $2174$ forms, $359$ atoms (57 of size 2, 246 of size 4, 56 of size 6; assembled block-diagonally); closed-form anti-isometries for all $E_r$ ($(x,y)\mapsto(x,-y)$) and $F_r$ ($\begin{pmatrix}1&-y\\y&1+y\end{pmatrix}$, $y^2+y+2\equiv0\bmod 2^{r+1}$) for $r\le10$. Single-level proposition: $\bigoplus_i C_r(t_i)$ is real iff $\sum_it_i\equiv0\pmod4$. The closed form $D(C)$ of §19 is checked by exhaustive minimisation over all real cyclic $B$ with $\log_2|B|\le14$ for all 48 chiral realifiable cyclic-block $C$ of exponent $\le7$ (0 mismatches); odd/mixed checks on 85 odd-$p$ multisets (0 mismatches).
* **Infinite atom family.** $A_a=3C_a(1)\oplus C_{a+1}(3)\oplus2C_{a+2}(1)$ ($a\ge1$) satisfies (BC) and is an atom for every $a$: no partition into two nonempty criterion-satisfying sub-multisets exists. Hence no finite list of real atoms can exist, obstructing naive inductive proofs of (BC′).

Open: a self-contained proof of NF/(BC′) avoiding Kawauchi–Kojima/Miranda (equivalently, of the classification by $(\text{type},\theta)$); the anti-involution block criterion is a separate question (§15, §23, §28). Scripts: `.ultramath/smxtlhid8/m8/certs/` (`cert_gauss.py`, `cert_criterion.py`, `cert_anti.py`, `cert_atoms.py`, `cert_EF.py`, `cert_atom_family.py`, `cert_realindex.py`, `cert_mixed.py`), `verify_all.sh`; all rerun.

## 30. Update (19 December 2026): Aut-lift splitting for $pU\oplus U^k$ — correction $67\in S_9$, certified sections up to $k=19$, and $59\notin S_{13}$ (swarm `smxtlhid8` m5)

* **Correction of §21 Theorem 3: $67\in S_9$.** The earlier non-splitting claim came from default-precision real embeddings applied to large coefficients and an incomplete unit sign image. Recomputing at 1000-bit precision and verifying the inertia by exact rational congruence gives: for $\alpha_0$ a generator of $D_K^{-1}$ ($K=\mathbb Q(\zeta_{66})$), $\#\mathrm{pos}(\alpha_0)=7$ of 10, unit sign image of size 512 with distribution $\{1{:}10,3{:}120,5{:}252,7{:}120,9{:}10\}$; an even $\alpha$ with 5 positive places exists and its trace form has exact inertia $(10,10,0)$. The explicit certificate `cert_m66_p67_k9.json` (rank 20, signature $(10,10)$, SNF $(1^{18},67,67)$, $M_x$ of order 66, involution $M_y$ inverting it, quotient image of order $132=|\mathrm{Aut}(H_{67})|$) gives a section. Hence $S_9=S_{10}=C_9=\{2,3,5,7,11,13,17,19,23,29,31,37,41,43,61,67\}$ is complete.
* **Certified sections.** Twelve explicit certificates $(Q,M_x,M_y)$ (even $Q$, $\det Q=p^2$, SNF $(1^{d-2},p,p)$, signature $(k+1,k+1)$, isotropic order-$p$ class, $M_x^{\mathsf T}QM_x=Q$, $M_y^{\mathsf T}QM_y=Q$, $M_y^2=I$, $M_yM_xM_y=M_x^{-1}$, quotient dihedral of order $2(p-1)$) for $(p,k)=(67,9)$, $(53,11),(71,11),(73,11),(79,11)$, $(97,15),(103,15)$, $(109,17),(127,17)$, $(89,19),(101,19),(151,19)$; by Nikulin uniqueness (indefinite, rank $2k+2\ge\ell+2$) each is $pU\oplus U^k$. Candidate lists $C_k$ from the torsion bound and signature compatibility: $C_9=C_{10}=\{2,\dots,61,67\}$, $C_{11}=C_{12}=C_9\cup\{47,53,71,73,79\}$, $C_{13}=C_{14}=C_{11}\cup\{59\}$, $C_{15}=C_{16}=C_{13}\cup\{97,103\}$, $C_{17}=C_{18}=C_{15}\cup\{109,127\}$, $C_{19}=C_{20}=C_{17}\cup\{83,89,101,151\}$.
* **Splitting sets (bounds).** $S_9=S_{10}=C_9$; $C_{11}\setminus\{47\}\subseteq S_{11},S_{12},S_{13}$; $C_{11}\setminus\{47\}\cup\{97,103\}\subseteq S_{15},S_{16}$; $\cup\{109,127\}\subseteq S_{17},S_{18}$; $C_{19}^{\ne47,59,83}\subseteq S_{19}\subseteq C_{19}$. Unresolved below $k=19$: $47$ (from $k=11$), $59$ (from $k=14$), $83$ at $k=19$.
* **$59\notin S_{13}$.** For $m=58$, $K=\mathbb Q(\zeta_{58})$ has class group $C_2^3$; for all 8 ideal classes the ideal $D_K^{-1}/(I\bar I)$ is principal with generator ratio exponent odd ($29,7,31,3,21,35,17,33$) while every unit ratio $u/\bar u$ has even exponent. Hence no real $\alpha$ with $\alpha I\bar I=D_K^{-1}$, no $x$-invariant even unimodular $\mathbb Z[\zeta_{58}]$-lattice, so $59U\oplus U^{13}$ does not split.
* **Non-unimodular $J_0$ check (§14/§16.1).** For $L'=5U\oplus U^2$ the explicit $J_0\in SO(L')\cap\ker\mathrm{sn}_{\mathbb Q}=O'(L')$ acts as $\mathrm{diag}(2,3)\ne1$ on $A_{L'}\cong H_5$, hence $J_0\notin N=O_\#(L')$: $P=N\cap SO\cap\ker\mathrm{sn}_{\mathbb R}\subsetneq O'(L)$ is possible under the printed (K) (local defect at $p=5$, $\mathrm{rank}_5(L')=4$); the consequences $P$ perfect, $N=P\rtimes V_4$, $G/P\cong V_4\times Q$ are unaffected. Non-vacuity in (K): $23U\oplus U^5$ splits while $47U\oplus U^5$ is non-split ($\varphi(46)=22>12$), both in (K) with $Z(P)=1$; so "$\theta$ lifts for every $L$ in (K)" is false and §14 Theorem 1 is a genuine criterion.

Open: $47\in S_{11}$ (slack-2 gluing), $59\in S_k$ for $k\ge14$, $83\in S_{19}$, further candidates ($139$ at $k=21$; $113,131,157,181,211$ at $k=23$), the residual $Z(P)=C_2$ class and a corrected GHS structural theorem for non-unimodular $L_1$. Scripts: `.ultramath/smxtlhid8/m5/` (`verify_all.sage`, `correct_67_k9.sage`, `obstruct_59.sage`, `check_J0.sage`, `candidates.py`, certificates `cert_m*_p*_k*.json`); all rerun.

## 31. Update (19 December 2026): anti-isometry-stable Lagrangians through $2^{16}$, anti-involution/pointwise variants, and failure of transitivity at order 4096 (swarm `smxtlhid8` m4; report on disk, direction ended before submission)

* **Theorem 1 (stable-Lagrangian census through $2^{16}$).** Every real $2$-primary metric group of order $\le2^{16}=65536$ with a Lagrangian admits an anti-isometry-stable Lagrangian (extends §16 Theorem B from $2^{12}$ to $2^{16}$). Certified atom decomposition: at order $2^{16}$ there are $188\,340$ block multisets, $22\,856$ real, $11\,458$ passing (real, square order, $c_2=0$), $54$ reduced-empty and $2421$ atoms (orders $4,16,64,256,1024,4096,16384,65536$: $1,3,14,41,116,260,646,1340$); all $2421$ atoms carry an explicit Lagrangian and anti-isometry verified over all elements (`verify_all_atom_certs.py`: `2421 bad: 0`).
* **Theorem 2 (anti-involution-stable and pointwise-fixed).** Pointwise-fixed $\Rightarrow$ anti-involution-stable $\Rightarrow$ anti-isometry-stable. Atom level through $2^{14}$: $234$ of $1081$ atoms admit an anti-involution, and all $234$ admit anti-involution-stable and pointwise-fixed Lagrangians ($847$ UNSAT for anti-involution). Block-multiset level: orders $\le1024$: $524$ passing, $365$ anti-involution YES, all $365$ pointwise-fixed; order $4096$: $1240$ passing, $691$ YES, all $691$ pointwise-fixed. (The report's class-level $2^{14}$ numbers $161/106/55$ use the raw $307$-bucket census superseded by §28; with the canonical $249$ classes the metabolic count is $132=88$ YES $+44$ NO, recomputed here.)
* **Theorem 3 (transitivity fails at order $4096$).** For $A=C_1(3)\oplus C_1(3)\oplus C_1(1)\oplus C_1(1)\oplus E_4$ ($|A|=4096$) the Lagrangians $L_+=\langle(1,1,1,1,0,0),(0,1,1,0,4,0),(1,0,1,0,0,2)\rangle$ and $L_-=\langle(0,1,0,1,0,0),(1,0,1,0,4,0),(1,0,0,0,2,2)\rangle$ are both $\cong\mathbb Z/2\times\mathbb Z/4\times\mathbb Z/8$ (element orders $1^1 2^7 4^{24} 8^{32}$) but the coset distribution of $32q\bmod8$ differs: $L_+$: $\{0\}{:}24,\{0,4\}{:}16,\{2,6\}{:}16,\{4\}{:}8$; $L_-$: $\{0\}{:}16,\{0,4\}{:}32,\{2\}{:}8,\{6\}{:}8$ ($0$ versus $8$ cosets with $32q\equiv2$ identically). The $8$ Lagrangians of this type form two orbits of size $4$; transitivity held at orders $4,16,64,256$ but fails at $4096$.
* **Theorem 4 (infinite separation and odd cases).** (a) For every odd $r\ge3$, $C_r(1)\oplus C_r(3)$ has an anti-isometry-stable Lagrangian $L=\langle(2^{h+1},0),(2^h,2^h)\rangle$ ($r=2h+1$) preserved by $M=\begin{pmatrix}2&-3c\\c&2\end{pmatrix}$, $c^2=-5/3$ in $\mathbb Z_2$, $\det M=-1$, but admits no anti-involution (since $1+3=4\not\equiv0\bmod8$); these are irreducible atoms, an infinite atom family. (b) For $p\equiv1\pmod4$ and $m\ge1$, $(\mathbb Z/p^{2m},x^2/p^{2m})$ has the unique Lagrangian $p^m\mathbb Z/p^{2m}$ and exactly two anti-isometries $\pm u_0$, $u_0^2\equiv-1$, both of order $4$: no anti-involution and no pointwise-fixed Lagrangian (the $(\mathbb Z/25,a^2/25)$ phenomenon). For $(\mathbb Z/9)^2$, $q=(x^2+y^2)/9$: $24$ anti-isometries of orders $4,8,24$, one Lagrangian, no anti-involution.

Open: structural proof for all $2$-groups; order $2^{18}$ ($2586$ further atoms, uncertified); anti-involution criterion for $\ge3$ blocks; equivalence of pointwise-fixed and anti-involution-stable for $2$-groups; orbit classification of Lagrangians and whether a smaller $2$-primary order than $4096$ can fail transitivity. Certificates rerun: `verify_census16.py`, `verify_all_atom_certs.py allatoms16_certs.jsonl` (`2421 bad: 0`), `verify_class16384.py`, `verify_group_census.py`, `transitivity_counterexample.py`, `family_Cr1_Cr3.py`, `odd_cases.py` — `.ultramath/smxtlhid8/m4/`.
