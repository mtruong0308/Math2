# Zeta-regularized spectral determinants and multiplicative anomalies of Kaluza--Klein towers

**Swarm `smxvgo1ze`, member `m7`, direction `d6`.**

All files referred to below are in `.ultramath/smxvgo1ze/m7/`.  The main
reproducible script is [`determinants_checks.py`](determinants_checks.py)
with saved output [`determinants_output.txt`](determinants_output.txt).
The report builds on, and cites rather than reproves, the accepted local
models in `.ultramath/smxvenfuf/m2/report.md` (p-adic compact circle),
`.ultramath/smxvenfuf/m3/report.md` (multiplicative adelic $C_{\mathbb Q}^1$),
`.ultramath/smxvenfuf/m5/report.md` and `.ultramath/smxveokvc/m8/report.md`
(additive adelic quotient), and
`.ultramath/smxveokvc/m2/report.md` (p-adic ball operator and Casimir
energy).  The prime-tower analytic structure is quoted from
`results/kk_findings/primetower_deep_dive/report.md` and
`results/prime_tower_deep_dive.md`.  The circle determinant $L^2$, the
p-adic infinite-level determinant $p^{\alpha/(p-1)}$ and the adelic
determinant formula (4.3) are already contained in [m3] and
[smxveokvc/m2]; we restate them in a uniform normalization.  The new
results of this report are the shifted/massive/level determinant formulas,
the vanishing composition and non-vanishing tensor anomaly theorems, the
gluing and prime-product identities, and the determinant obstructions.

---

## 0. Summary of results

The zeta-regularized determinant is a global spectral invariant.  We compute
it exactly for every compact local KK model appearing in the dossier, test
whether it factorizes over places/levels, and isolate the precise anomalies
and obstructions.  The main new statements are:

1. **Exact determinant dictionary (Propositions 1.1--1.4; formulas (2.3), (3.3), (4.3), (5.2); Theorems 3.1, 3.2, 5.1).**
   For the models normalized as in the dossier:
   $$ \det{}'\Delta_{S^1(L)}=L^2, \qquad
      \det{}_\zeta D_{\alpha,L\mathbb Z_p}
        =|L|_p^{\alpha}p^{\alpha/(p-1)}, \qquad
      \det{}'\Delta_{C_{\mathbb Q}^1,R}
        =R^{8/3}\exp\!\Big(-8\zeta'(-1)+\frac83\zeta'(0)\Big)
        =R^{8/3}A^8e^{-2/3}(2\pi)^{-4/3}, $$
   where $A=1.2824271291\ldots$ is the Glaisher--Kinkelin constant, and
   $$ \det{}'\Delta_{\mathbb A_{\mathbb Q}/(\mathbb Q+K)}
        =N^2\qquad (K=N\widehat{\mathbb Z}). $$
   For a finite level $n$ of the p-adic circle the zeta is entire and
   $$ \zeta_{\alpha,n}(0)=p^n-1,\qquad
      \det{}_\zeta D_{\alpha,n}
      =p^{\alpha\frac{1-(n+1)p^n+np^{n+1}}{p-1}}. $$
   The zero-mode factors (including/excluding the constant mode, the trivial
   character, or a mass) are governed by the universal rule
   $\det(cA)=c^{\zeta_A(0)}\det(A)$ and multiply the determinant by the
   zero eigenvalue.

2. **Mass-shifted determinants (Theorems 2.1, 3.3, 4.2).**
   On the circle and on the p-adic circle the massive determinants have
   closed forms,
   $$ \det{}_\zeta(\Delta_{S^1(L)}+m^2)=4\sinh^2(mL/2),\qquad
      \det{}_\zeta(D_{\alpha,\mathbb Z_p}+c)
        =p^{\alpha/(p-1)}\exp\!\Big(\sum_{j\ge1}\frac{(-1)^{j+1}c^j}{j}
           \frac{p-1}{p^{\alpha j}-p}\Big) $$
   in the mean-zero sector for $|c|<p^\alpha$ (and an explicit level factor
   for $L\mathbb Z_p$).  For the multiplicative adelic operator the massive
   determinant is governed by the pole of $D(s)=\zeta(2s-1)/\zeta(2s)^2$
   at $s=1$; for $u=m^2R^2$ with $|u|<1$,
   $$ \det{}_\zeta^{\mathrm{full}}(\Delta_{C_{\mathbb Q}^1,R}+m^2)
      =\det{}_\zeta^{\mathrm{full}}(\Delta_{C_{\mathbb Q}^1,R})
       \exp\!\Big(u\big(2r\log R+c_0\big)
          -\sum_{j\ge2}\frac{(-u)^j}{j}\frac{\zeta(2j-1)}{\zeta(2j)^2}\Big), $$
   with $r=1/(2\zeta(2)^2)$ and
   $c_0=\zeta(2)^{-2}\big(\gamma-2\zeta'(2)/\zeta(2)\big)$; this is a
   pole-induced linear term, not an analytic power series in $m^2$ alone.

3. **Vanishing of same-space composition anomalies (Theorems 2.3, 3.4).**
   In these one-dimensional/fractal models the zeta determinant is
   multiplicative for operators built from one local self-adjoint operator:
   $$ \det{}_\zeta\big((D_{S^1}^2)(D_{S^1}+m)\big)
      =\det{}_\zeta(D_{S^1}^2)\,\det{}_\zeta(D_{S^1}+m), $$
   and, for $\alpha,\beta>1$, $|c|<p^\alpha$, $|d|<p^\beta$,
   $$ \det{}_\zeta\big((D_\alpha+c)(D_\beta+d)\big)
      =\det{}_\zeta(D_\alpha+c)\,\det{}_\zeta(D_\beta+d). $$
   This is consistent with Wodzicki's residue formula: in dimension one the
   logarithm squared has order at most $-2$, so its Wodzicki residue
   vanishes.  In particular, a non-zero multiplicative anomaly in the KK
   unification cannot come from composing local operators on one space.

4. **Non-zero tensor-product anomaly (Proposition 1.3 and §6.2).**  For
   positive self-adjoint $A,B$ with spectral zetas analytic at $0$,
   $$ \zeta_{A\otimes B}(s)=\zeta_A(s)\zeta_B(s),\qquad
      \det{}_\zeta(A\otimes B)
        =(\det{}_\zeta A)^{\zeta_B(0)}(\det{}_\zeta B)^{\zeta_A(0)}, $$
   so the multiplicative anomaly is
   $$ \mathfrak a_\otimes(A,B):=
      \frac{\det_\zeta(A\otimes B)}{\det_\zeta A\,\det_\zeta B}
      =(\det{}_\zeta A)^{\zeta_B(0)-1}
       (\det{}_\zeta B)^{\zeta_A(0)-1}. $$
   It is non-zero and explicit for all pairs of KK models, e.g.
   (circle)$\times$(circle): $L_1^{-4}L_2^{-4}$;
   (circle)$\times$(p-adic): $L^{-4}p^{-2\alpha/(p-1)}$;
   (p-adic)$\times$(p-adic): $p^{-2(\alpha+\beta)/(p-1)}$;
   (adelic)$\times$(circle): $(\det{}'\Delta_{C_{\mathbb Q}^1,R})^{-2}L^{-14/3}$;
   (adelic)$\times$(p-adic): $(\det{}'\Delta_{C_{\mathbb Q}^1,R})^{-2}
      p^{-7\alpha/(3(p-1))}$.
   This is a sharp obstruction to a naive product formula for adelic
   determinants: the exponent is the zeta dimension $\zeta_v(0)$ of the
   local model, not $1$.

5. **Gluing and cutoff anomalies (Theorems 3.2, 5.1, 6.1).**
   The finite-level p-adic determinant and the infinite-level zeta
   determinant differ by the exact factor
   $$ \frac{\det{}_\zeta D_{\alpha,n}}{\det{}_\zeta D_{\alpha}}
      =p^{\alpha\,p^n(n(p-1)-1)/(p-1)},\qquad
      \log\frac{\det{}_\zeta D_{\alpha,n}}{\det{}_\zeta D_{\alpha}}
      \sim \frac{\alpha\log p}{p-1}\,n\,p^{n+1}\longrightarrow+\infty. $$
   The product of local p-adic determinants has the exact asymptotic
   (assuming the prime number theorem)
   $$ \prod_{p\le X}\det{}_\zeta D_{\alpha,p}
      =\exp\!\Big(\alpha\sum_{p\le X}\frac{\log p}{p-1}\Big)
      =X^\alpha e^{-\alpha\gamma}\big(1+o(1)\big), $$
   which is not the global adelic determinant; the finite part
   $e^{-\alpha\gamma}$ is a pure Mertens constant, independent of the prime
   sum $C_p=\sum_p\frac{\log p}{p(p-1)}=\sum_{n\ge2}\mu(n)\frac{\zeta'(n)}{\zeta(n)}$.
   On the other hand, the *finite-level adelic quotient* satisfies the exact
   gluing identity
   $$ \det{}'\Delta_{\mathbb A_{\mathbb Q}/(\mathbb Q+N\widehat{\mathbb Z})}
      =N^2
      =\prod_{p^{k_p}\parallel N}
        \frac{\det_\zeta D_{2,\mathbb Z_p}}
             {\det_\zeta D_{2,p^{k_p}\mathbb Z_p}}. $$

6. **Sharp determinant obstructions (Theorems 7.1, 7.2).**
   The prime-restricted archimedean tower has no zeta determinant: its zeta
   $2R^{2s}P(2s)$ has a natural boundary at $\operatorname{Re}s=0$
   (Estermann), so $s=0$ is not reachable and $P(0)$ diverges.  Its finite
   prime truncations have determinant
   $$ \det{}_\zeta D_{P,X}=\exp\!\big(4\theta(X)-4\pi(X)\log R\big)
      =\exp\!\big(4X+o(X)\big)\longrightarrow+\infty, $$
   so no canonical level-by-level determinant exists.  For the additive
   renormalized adelic operators $\Delta_{E_2}$ and $\Delta_{E_{\log}}$ the
   spectral zeta diverges for every $s\in\mathbb C$ (cited from
   [m5, Theorem 5.1, Corollary 5.2] and [m8', Theorem 4.1]), hence
   $\zeta_A(0)$ and $\zeta'_A(0)$ do not exist and no zeta-regularized
   determinant or anomaly formula is defined.  We also record the exact
   Fredholm-determinant distinction: $e^{-t\Delta_{E_2}}$ is trace class,
   so $\det_F(I-z e^{-t\Delta_{E_2}})$ is entire in $z$ (with a zero of
   order $3$ at $z=1$ from the kernel), while
   $\det_F(e^{-t\Delta_{E_2}})=0$ and the zeta determinant is undefined.

### Ledger (proved / computed / open)

A detailed ledger is in §9.  The new results proved in this report are
Propositions 1.1--1.4, Lemma 2.2, Theorems 2.1, 2.3, 3.1--3.4, 4.1--4.2,
5.1, 6.1, 6.3, 7.1--7.2 and Corollary 6.2.  All numerical values quoted in the text are reproduced to at
least 30 significant digits in `determinants_output.txt` by
`determinants_checks.py` (mpmath at 70 decimal digits; truncation and tail
bounds are given in §8).

---

## 1. Determinant calculus

### 1.1 Definition

Let $A$ be a nonnegative self-adjoint operator on a separable Hilbert space
with compact resolvent and discrete spectrum $0=\lambda_0\le\lambda_1\le
\cdots$, $\lambda_n\to\infty$, with finite multiplicities.  Let
$$ \zeta_A(s):=\sum_{\lambda_n>0}\lambda_n^{-s} $$
for $\operatorname{Re}s$ large, continued meromorphically to a neighborhood
of $0$.  If $\zeta_A$ is analytic at $s=0$, the zeta-regularized determinant
is
$$ \det{}_\zeta A:=\exp\big(-\zeta_A'(0)\big)\in\mathbb C^\times. $$
We write $\det{}' A$ when the zero eigenvalue(s) are excluded from the
spectral zeta; the notation is stated explicitly whenever there can be
ambiguity.  All operators in this report have positive spectra after
removing finitely many zero modes, and their zetas are meromorphic with
isolated poles away from $0$ unless explicitly stated.

### 1.2 Elementary laws

**Proposition 1.1 (scaling law).**  If $c>0$ and $\zeta_A$ is analytic at
$0$, then $\zeta_{cA}(s)=c^{-s}\zeta_A(s)$ and
$$ \det{}_\zeta(cA)=c^{\zeta_A(0)}\det{}_\zeta A . $$
**Proof.**  $\zeta'_{cA}(0)=-\log c\,\zeta_A(0)+\zeta'_A(0)$; exponentiate
$-\zeta'_{cA}(0)$. $\square$

**Proposition 1.2 (direct sums).**  $\zeta_{A\oplus B}=\zeta_A+\zeta_B$,
hence $\det{}_\zeta(A\oplus B)=\det{}_\zeta A\,\det{}_\zeta B$ whenever
both determinants are defined.

**Proposition 1.3 (tensor products and the multiplicative anomaly).**
Let $A,B$ be positive self-adjoint with discrete spectra
$0<\lambda_i$, $0<\mu_j$ (finite multiplicities), and suppose $\zeta_A(s)$,
$\zeta_B(s)$ are analytic at $s=0$.  Then for $\operatorname{Re}s$ large
$$ \zeta_{A\otimes B}(s)=\sum_{i,j}(\lambda_i\mu_j)^{-s}
   =\zeta_A(s)\zeta_B(s), $$
and the right-hand side gives a meromorphic continuation; at $0$,
$$ \zeta_{A\otimes B}(0)=\zeta_A(0)\zeta_B(0),\qquad
   \zeta'_{A\otimes B}(0)=\zeta'_A(0)\zeta_B(0)
      +\zeta_A(0)\zeta'_B(0). $$
Consequently
$$ \det{}_\zeta(A\otimes B)
   =(\det{}_\zeta A)^{\zeta_B(0)}(\det{}_\zeta B)^{\zeta_A(0)}
   \in\mathbb C^\times, \tag{1.1} $$
and the tensor multiplicative anomaly
$$ \mathfrak a_\otimes(A,B):=
   \frac{\det_\zeta(A\otimes B)}{\det_\zeta A\,\det_\zeta B}
   =(\det{}_\zeta A)^{\zeta_B(0)-1}
    (\det{}_\zeta B)^{\zeta_A(0)-1} \tag{1.2} $$
is defined whenever the individual determinants are non-zero. $\square$

**Proposition 1.4 (zero-mode bookkeeping).**  Suppose $A\ge0$ has a zero
eigenvalue of multiplicity $m_0\in\mathbb Z_{\ge0}$ and let $A_+$ be its
restriction to the orthogonal complement of the kernel.  For $c>0$,
$$ \det{}_\zeta(A+c)=c^{m_0}\det{}_\zeta(A_++c). \tag{1.3} $$
In particular, including rather than excluding a zero mode multiplies the
determinant by $c$, and changing the operator on the kernel multiplies it
by the ratio of the kernel eigenvalues.  This is bookkeeping, not a
pseudodifferential anomaly. $\square$

**Remark 1.5 (which product is meant).**  In an adelic KK reduction on a
product of local internal spaces, the additive kinetic operator is usually
$A\otimes 1+1\otimes B$, whose eigenvalues are $\lambda_i+\mu_j$; its
zeta is not the product $\zeta_A\zeta_B$, and we do not compute its
determinant in general.  The tensor product $A\otimes B$ (eigenvalues
$\lambda_i\mu_j$) is the operator selected by a *multiplicative*
factorization of local spectral data (Euler products, product of local
partition functions).  Proposition 1.3 is the exact determinant law for
that multiplicative factorization, and (1.2) is the obstruction to
reading it as the product of the local determinants.  The distinction is
the same one that separates additive and multiplicative Euler products in
the dossier.

**Remark 1.6 (Wodzicki residue).**  For classical elliptic operators $A,B$
of positive orders $a,b$ on a compact manifold $M$ of dimension $d$,
Wodzicki's formula (in the commuting or scalar-principal-symbol case) gives
$$ \log\mathfrak a(A,B)=\frac{1}{2ab(a+b)}
   \operatorname{res}\Big(\big(\log(A^bB^{-a})\big)^2\Big), $$
where $\operatorname{res}$ is the Wodzicki residue (density of order
$-d$).  On a one-dimensional circle, for two operators which are functions
of the same Dirac/Laplacian symbol, $A^bB^{-a}$ has principal symbol $1$,
so $\log(A^bB^{-a})$ has order at most $-1$ and its square has order at
most $-2$; the Wodzicki residue picks order $-1$ and therefore vanishes.
The explicit vanishing statements below (Theorems 2.3, 3.4) verify this in
the present models without invoking the general theorem.  For the
tensor product there is no such vanishing: (1.2) is non-trivial and, as
we shall see, explicit.  This is the structural origin of the difference
between composition anomalies (zero here) and tensor/gluing anomalies
(non-zero).

---

## 2. The archimedean circle

Let $S^1(L)=\mathbb R/L\mathbb Z$, $L>0$, $R=L/(2\pi)$.  The Laplacian
$-\partial_x^2$ has eigenvalues $(2\pi k/L)^2=(k/R)^2$, $k\in\mathbb Z$,
with multiplicity $2$ for $k\ne0$ and zero mode $k=0$.

### 2.1 Spectral zeta and fractional powers

For $\operatorname{Re}s>1/2$,
$$ \zeta_{S^1(L)}(s)=\sum_{k\ne0}(k^2/R^2)^{-s}
  =2R^{2s}\zeta(2s). \tag{2.1} $$
This function is meromorphic with a simple pole at $s=1/2$.  At $s=0$,
using $\zeta(0)=-1/2$ and $\zeta'(0)=-\tfrac12\log(2\pi)$,
$$ \zeta_{S^1(L)}(0)=-1,\qquad
   \zeta'_{S^1(L)}(0)=2\big(2\log R\,\zeta(0)+2\zeta'(0)\big)
      =-2\log(2\pi R)=-2\log L. \tag{2.2} $$
Therefore
$$ \det{}'\Delta_{S^1(L)}=\exp\big(-\zeta'_{S^1(L)}(0)\big)=L^2. \tag{2.3} $$
This agrees with the standard formula and with Proposition 1.1: scaling
$L\to\lambda L$ multiplies all eigenvalues by $\lambda^{-2}$, and since
$\zeta(0)=-1$ the determinant is multiplied by
$(\lambda^{-2})^{\zeta(0)}=\lambda^2$.

More generally, for $\alpha>0$ let $D_\alpha$ be the fractional Laplacian
with eigenvalues $|k|^\alpha/R^\alpha$ on nonzero modes.  Then
$$ \zeta_\alpha(s)=2R^{\alpha s}\zeta(\alpha s),\qquad
   \zeta_\alpha(0)=-1,\qquad
   \zeta'_\alpha(0)=-\alpha\log(2\pi R)=-\alpha\log L,
$$
so
$$ \det{}_\zeta D_\alpha=L^\alpha. \tag{2.4} $$
In particular for $\alpha=1$, the first-order operator
$D_{S^1}=\sqrt{\Delta'}$ with eigenvalues $|k|/R$ has
$$ \det{}_\zeta D_{S^1}=L=2\pi R. \tag{2.5} $$

### 2.2 Mass-shifted circle

Let $m>0$ and $a=mR$.  The operator $\Delta+m^2$ has eigenvalues
$$ (k/R)^2+m^2=\frac{k^2+a^2}{R^2},\qquad k\in\mathbb Z, $$
including the constant mode $k=0$ with eigenvalue $m^2$.

**Theorem 2.1 (massive circle determinant).**
$$ \det{}_\zeta(\Delta_{S^1(L)}+m^2)=4\sinh^2(mL/2)
   =4\sinh^2(\pi mR). \tag{2.6} $$
For the operator on non-constant modes only,
$$ \det{}_\zeta(\Delta'_{S^1(L)}+m^2)
   =\frac{4\sinh^2(mL/2)}{m^2}. \tag{2.7} $$
Equivalently, in terms of the first-order operator $D_{S^1}+m$ on
non-constant modes (eigenvalues $|k|/R+m=(|k|+a)/R$),
$$ \det{}_\zeta(D_{S^1}+m)
   =2\pi R\,\frac{R^{2a}}{\Gamma(a+1)^2}
   =\frac{2\pi R^{2mR+1}}{\Gamma(mR+1)^2}. \tag{2.8} $$
**Proof.**  For (2.6), let
$\zeta_a(s)=R^{2s}\sum_{k\in\mathbb Z}(k^2+a^2)^{-s}$.  Differentiating
with respect to $a^2$ and using absolute convergence for
$\operatorname{Re}s$ large gives
$$ \frac{\partial}{\partial a^2}\big[-\zeta'_a(0)\big]=\zeta_a(1), $$
where $\zeta_a(1)$ is the finite value $\sum_{k\in\mathbb Z}(k^2+a^2)^{-1}
=\pi\coth(\pi a)/a$ (summation by residues or Poisson summation).  Since $\partial_{a^2}=(2a)^{-1}\partial_a$, this gives
$\partial_a\log\det=2\pi\coth(\pi a)$, hence
$\log\det=2\log\sinh(\pi a)+\mathrm{const}$.  As $a\to0$,
$4\sinh^2(\pi a)\sim4\pi^2a^2=m^2L^2$, which matches
$m^2\det'\Delta_{S^1(L)}$ from Proposition 1.4 and (2.3); therefore the
constant is $\log 4$ and (2.6) follows.  Alternatively, the product formula
$\prod_{k\ge1}(1+a^2/k^2)=\sinh(\pi a)/(\pi a)$ together with (2.3)
yields the same result after zeta regularization.  Formula (2.7) follows
from Proposition 1.4; formula (2.8) follows from
$\zeta_{D+m}(s)=R^s\cdot 2\zeta(s,a+1)$ (Hurwitz zeta),
$\zeta(0,a+1)=-a-1/2$ and
$\zeta'(0,a+1)=\log\Gamma(a+1)-\tfrac12\log(2\pi)$:
$\det=\exp(-2[\log R\,(-a-1/2)+\log\Gamma(a+1)-\tfrac12\log2\pi])$.
$\square$

### 2.3 Mixed-order product $D^2$ and $D+m$

Let $D=D_{S^1}$ be the first-order operator on non-constant modes with
eigenvalues $|k|/R$ ($k\ne0$, multiplicity $2$).  Consider
$$ A=D^2=\Delta',\qquad B=D+m, $$
both on the orthogonal complement of constants.  Their product $AB$ has
eigenvalues $(k/R)^2(k/R+m)$ for $k\ge1$ with multiplicity $2$.

**Lemma 2.2.**  For $a=mR\ge0$, let
$$ F(s,a):=\sum_{k\ge1} k^{-2s}(k+a)^{-s}. $$
Then $F(s,a)$ continues meromorphically to a neighborhood of $s=0$, and
$$ F(0,a)=-\frac12-\frac a3,\qquad
   F'(0,a)=\log\Gamma(a+1)-\frac32\log(2\pi). \tag{2.9} $$
**Proof.**  For $|a|<1$,
$$ F(s,a)=\sum_{j\ge0}(-1)^j\binom{s+j-1}{j}a^j\zeta(3s+j), $$
absolutely convergent for $\operatorname{Re}s$ large and locally uniformly
in $s$ in a neighborhood of $0$ (after treating the $j=1$ term via the
Laurent expansion of $\zeta$ at $1$).  At $s=0$, the $j=0$ term is
$\zeta(0)=-1/2$, the $j=1$ term is $-a/3$, and all $j\ge2$ terms vanish
because $\binom{s+j-1}{j}=O(s)$.  Differentiating at $s=0$: the $j=0$ term
gives $3\zeta'(0)=-\tfrac32\log(2\pi)$; the $j=1$ term gives $-a\gamma$;
and for $j\ge2$ we use
$\frac{d}{ds}\binom{s+j-1}{j}|_{s=0}=1/j$, obtaining
$\sum_{j\ge2}(-1)^j\frac{a^j}{j}\zeta(j)$.  By the Taylor expansion of
$\log\Gamma(1+a)$ this sum plus $-a\gamma$ equals $\log\Gamma(1+a)$ for
$|a|<1$.  Thus (2.9) holds for $0\le a<1$.  Both sides are real analytic
in $a>0$ (for fixed $s$ near $0$ the series is uniformly convergent on
compact $a$-sets after the usual subtraction of the first asymptotic
terms), so (2.9) extends to all $a\ge0$. $\square$

**Theorem 2.3 (mixed-order circle determinant).**  For $a=mR$,
$$ \zeta_{AB}(s)=2R^{3s}F(s,a), $$
and
$$ \det{}_\zeta(AB)
  =R^{2a+3}\frac{(2\pi)^3}{\Gamma(a+1)^2}
  =\det{}_\zeta(D^2)\,\det{}_\zeta(D+m). \tag{2.10} $$
Consequently the multiplicative anomaly
$\mathfrak a(D^2,D+m)=\det(AB)/(\det A\det B)$ equals $1$.
**Proof.**  By (2.9),
$$ \zeta'_{AB}(0)=2\big(3\log R\,F(0,a)+F'(0,a)\big)
 =-(2a+3)\log R+2\log\Gamma(a+1)-3\log(2\pi), $$
so
$$ \det{}_\zeta(AB)=R^{2a+3}\Gamma(a+1)^{-2}(2\pi)^3. $$
On the other hand, by (2.3) and (2.8),
$$ \det{}_\zeta A=(2\pi R)^2,\qquad
   \det{}_\zeta B=\frac{2\pi R^{2a+1}}{\Gamma(a+1)^2}, $$
whose product is the same expression. $\square$

**Remark 2.4.**  The vanishing of the anomaly in Theorem 2.3 is not an
accident of the particular operator $D+m$: it is the one-dimensional
instance of the Wodzicki-residue vanishing discussed in Remark 1.6.
Formula (2.10) nevertheless provides an independent elementary proof in
the present KK model.

**Remark 2.5 (tensor products of circles).**  If $A=\Delta'_{S^1(L_1)}$
and $B=\Delta'_{S^1(L_2)}$, then $\zeta_A(0)=\zeta_B(0)=-1$,
$\det A=L_1^2$, $\det B=L_2^2$, and Proposition 1.3 gives
$$ \det{}_\zeta(A\otimes B)=L_1^{-2}L_2^{-2},\qquad
   \mathfrak a_\otimes(A,B)=L_1^{-4}L_2^{-4}\ne1. \tag{2.11} $$
This is the first explicit non-zero anomaly in the determinant calculus of
KK models: it is a tensor-product phenomenon, not a composition anomaly.

---

## 3. The compact p-adic circle

Let $p$ be prime, $L\in\mathbb Q_p^\times$, $S^1_p(L)=L\mathbb Z_p$, and
$D_{\alpha,L}$ the Vladimirov operator with symbol $|\xi|_p^\alpha$ on the
dual $\mathbb Q_p/L^{-1}\mathbb Z_p$.  We use the normalization of
[m2, §4]: $|p|_p=p^{-1}$, $|L|_p=p^{-m}$ if $L=p^m$ ($m=v_p(L)\in\mathbb Z$).

### 3.1 Infinite-level determinant

By [m2, Theorem 5 and Proposition 7],
$$ \zeta_{\alpha,L}(s)=|L|_p^{\alpha s}\zeta_\alpha(s)
   =|L|_p^{\alpha s}\frac{p-1}{p^{\alpha s}-p}
   =p^{-m\alpha s}\frac{p-1}{p^{\alpha s}-p}, \tag{3.1} $$
with spectrum $\{0\}\cup\{|L|_p^{-\alpha}p^{\alpha r}:r\ge1\}$ and
multiplicities $\varphi(p^r)=(p-1)p^{r-1}$.  It has simple poles at
$s_k=\frac1\alpha+\frac{2\pi i k}{\alpha\log p}$ and no zeros.

**Theorem 3.1 (general-level p-adic determinant).**  For every
$L=p^m\in\mathbb Q_p^\times$ and $\alpha>0$,
$$ \zeta_{\alpha,L}(0)=-1,\qquad
   \zeta'_{\alpha,L}(0)=\alpha\log p\Big(m-\frac1{p-1}\Big), \tag{3.2} $$
and therefore
$$ \det{}_\zeta D_{\alpha,L\mathbb Z_p}
   =p^{\alpha(1/(p-1)-m)}
   =|L|_p^{\alpha}\,p^{\alpha/(p-1)}. \tag{3.3} $$
In particular at $L=\mathbb Z_p$ ($m=0$),
$\det{}_\zeta D_\alpha=p^{\alpha/(p-1)}$, recovering
[smxveokvc/m2, Theorem 4.1].  Under $L\mapsto pL$ (eigenvalues multiplied
by $p^\alpha$) the determinant is multiplied by $p^{-\alpha}$, in
agreement with Proposition 1.1 since $\zeta(0)=-1$.
**Proof.**  Evaluate (3.1) at $0$: $p^0\frac{p-1}{1-p}=-1$.  Differentiate
$\log\zeta_{\alpha,L}(s)=-m\alpha s\log p+\log(p-1)-\log(p^{\alpha s}-p)$:
at $s=0$ the last derivative is $-\alpha\log p/(1-p)=\alpha\log p/(p-1)$;
since $\zeta(0)=-1$, the logarithmic derivative equals
$\zeta'(0)/\zeta(0)=-m\alpha\log p+\alpha\log p/(p-1)$, so
$\zeta'(0)=\alpha\log p(m-\frac1{p-1})$.  Exponentiate $-\zeta'(0)$.
$\square$

### 3.2 Finite level and the cutoff anomaly

At level $n\ge1$ (spectrum truncated to $r=1,\dots,n$; cf. [m2, Theorem 6]),
$$ \zeta_{\alpha,n}(s):=\sum_{r=1}^n (p-1)p^{r-1}p^{-\alpha rs}
   =\frac{p-1}{p^{\alpha s}-p}\big(1-p^{n(1-\alpha s)}\big). \tag{3.4} $$
It is entire; its zeros lie on $\operatorname{Re}s=1/\alpha$.

**Theorem 3.2 (finite-level determinant and cutoff anomaly).**  For $n\ge1$,
$$ \zeta_{\alpha,n}(0)=p^n-1, \tag{3.5} $$
$$ \det{}_\zeta D_{\alpha,n}
   =p^{\alpha\sum_{r=1}^n r(p-1)p^{r-1}}
   =p^{\alpha\,\frac{1-(n+1)p^n+np^{n+1}}{p-1}}. \tag{3.6} $$
Moreover
$$ \frac{\det{}_\zeta D_{\alpha,n}}{\det{}_\zeta D_\alpha}
   =p^{\alpha\,p^n(n(p-1)-1)/(p-1)}, \tag{3.7} $$
and, for fixed $p,\alpha$,
$$ \log\frac{\det{}_\zeta D_{\alpha,n}}{\det{}_\zeta D_\alpha}
   =\frac{\alpha\log p}{p-1}\,n\,p^{n+1}
     \Big(1-\frac{n+1}{np}\Big)
   \sim\frac{\alpha\log p}{p-1}\,n\,p^{n+1}\longrightarrow+\infty. \tag{3.8} $$
For general $L=p^m$, multiplying all eigenvalues by $p^{m\alpha}$ gives
$$ \det{}_\zeta D_{\alpha,n,L}=p^{\alpha m(p^n-1)}\det{}_\zeta D_{\alpha,n}. \tag{3.9} $$
**Proof.**  (3.5): $\zeta_{\alpha,n}(0)=\sum_{r=1}^n(p-1)p^{r-1}=p^n-1$.
For (3.6), $\zeta'_{\alpha,n}(0)=-\alpha\log p\sum_{r=1}^n
r(p-1)p^{r-1}$, so
$\det=\exp(-\zeta'(0))=p^{\alpha\sum r(p-1)p^{r-1}}$.  The finite sum is
$\sum_{r=1}^n r p^{r-1}=\frac{1-(n+1)p^n+np^{n+1}}{(1-p)^2}$; multiplying
by $(p-1)$ gives the exponent in (3.6).  Subtracting the exponent
$\alpha/(p-1)$ of (3.3) gives (3.7).  (3.8) is immediate algebraic
rearrangement; the last asymptotic is $n p^{n+1}/(p-1)$ up to relative
$O(1/n)$.  For (3.9) use the scaling law Proposition 1.1 with
$c=p^{m\alpha}$ and $\zeta_{\alpha,n}(0)=p^n-1$. $\square$

**Interpretation.**  The infinite-level zeta determinant is *not* the
limit of the ordinary finite-level products of eigenvalues: the ratio
grows super-exponentially, like
$p^{\alpha n p^{n+1}/(p-1)}$ (more precisely (3.7)).  This is a sharp
cutoff/gluing anomaly.
Any level-by-level definition of the p-adic KK determinant requires an
explicit subtraction of the counterterm (3.8).  It is not a
pseudodifferential multiplicative anomaly (the zeta determinant is defined
by analytic continuation and is finite), but it is an obstruction to
interpreting the determinant as a product over KK shells.

### 3.3 Shifted p-adic operators

Let $D_\alpha=D_{\alpha,\mathbb Z_p}$ and let $c\in\mathbb C$ with
$|c|<p^\alpha$.  On the mean-zero sector (i.e. excluding the constant mode
of $D_\alpha+c$, whose eigenvalue is $c$), define
$$ \zeta_{\alpha,c}(s):=\sum_{r\ge1}\varphi(p^r)(p^{\alpha r}+c)^{-s}. \tag{3.10} $$

**Theorem 3.3 (shifted p-adic determinant).**  For $|c|<p^\alpha$,
$$ \zeta_{\alpha,c}(s)=\sum_{j\ge0}(-1)^j\binom{s+j-1}{j}c^j
   \zeta_\alpha(s+j), \tag{3.11} $$
the series converging locally uniformly in $s$ and absolutely in $c$ for
$|c|<p^\alpha$.  At $s=0$,
$$ \zeta_{\alpha,c}(0)=-1,\qquad
   \zeta'_{\alpha,c}(0)=\zeta'_\alpha(0)
      +\sum_{j\ge1}\frac{(-1)^j c^j}{j}\zeta_\alpha(j), \tag{3.12} $$
and
$$ \det{}_\zeta(D_\alpha+c)\big|_{\text{mean-zero}}
   =p^{\alpha/(p-1)}
    \exp\!\Big(\sum_{j\ge1}\frac{(-1)^{j+1}c^j}{j}
       \frac{p-1}{p^{\alpha j}-p}\Big). \tag{3.13} $$
Including the constant mode multiplies (3.13) by $c$ (Proposition 1.4).
For general $L=p^m$ and $c'=c\,p^{-m\alpha}$,
$$ \det{}_\zeta(D_{\alpha,L}+c)\big|_{\text{mean-zero}}
   =p^{\alpha(1/(p-1)-m)}
    \exp\!\Big(\sum_{j\ge1}\frac{(-1)^{j+1}c^j p^{-m\alpha j}}{j}
       \frac{p-1}{p^{\alpha j}-p}\Big). \tag{3.14} $$
In particular, for $c=-1$ (the ball operator
$B^\alpha=D^\alpha-(I-P_0)$ of [smxveokvc/m2, Theorem 4.4]),
$$ \det{}_\zeta B^\alpha
   =p^{\alpha/(p-1)}\exp\!\Big(-\sum_{j\ge1}\frac1j
      \frac{p-1}{p^{\alpha j}-p}\Big), $$
which agrees with [smxveokvc/m2, (4.14)].
**Proof.**  Expand $(p^{\alpha r}+c)^{-s}=p^{-\alpha rs}
(1+c\,p^{-\alpha r})^{-s}
=\sum_{j\ge0}(-1)^j\binom{s+j-1}{j}c^j p^{-\alpha r(s+j)}$ for
$|c|<p^\alpha$ and sum over $r$ using
$\sum_{r\ge1}\varphi(p^r)p^{-\alpha r u}=\zeta_\alpha(u)$.  Absolute
convergence follows from $|\zeta_\alpha(u)|\le C p^{-\alpha\operatorname{Re}u}$
and $|\binom{s+j-1}{j}|\le C_s j^{\operatorname{Re}s-1}$, so termwise
differentiation at $s=0$ is justified.  At $s=0$, only $j=0$ survives and
$\zeta_\alpha(0)=-1$; for $j\ge1$,
$\frac d{ds}\binom{s+j-1}{j}|_{0}=1/j$, giving (3.12).  Exponentiate.
The level formula follows from
$D_{\alpha,p^m\mathbb Z_p}+c=p^{m\alpha}
(D_{\alpha,\mathbb Z_p}+c\,p^{-m\alpha})$ and Proposition 1.1 (or directly
from $\zeta_{\alpha,L,c}(s)=p^{-m\alpha s}
\zeta_{\alpha,c p^{-m\alpha}}(s)$). $\square$

### 3.4 Composition anomaly vanishes on the p-adic circle

Let $\alpha,\beta>1$ and $|c|<p^\alpha$, $|d|<p^\beta$.  Denote by
$$ A=D_\alpha+c,\qquad B=D_\beta+d $$
the operators on the common mean-zero space (where the $p^n$-shell has
multiplicity $\varphi(p^n)$), and let $AB$ have eigenvalues
$(p^{\alpha n}+c)(p^{\beta n}+d)$ with multiplicity $\varphi(p^n)$.

**Theorem 3.4 (vanishing p-adic composition anomaly).**  For
$\alpha,\beta>1$, $|c|<p^\alpha$, $|d|<p^\beta$,
$$ \det{}_\zeta(AB)=\det{}_\zeta A\,\det{}_\zeta B, \tag{3.15} $$
i.e. $\mathfrak a(A,B)=1$.
**Proof.**  Set $\zeta_D(w):=\frac{p-1}{p^w-p}$ (so
$\zeta_\alpha(s)=\zeta_D(\alpha s)$).  Expanding both factors,
$$ \zeta_{AB}(s)=\sum_{j,k\ge0}(-1)^{j+k}
  \binom{s+j-1}{j}\binom{s+k-1}{k}c^j d^k
  \zeta_D\big((\alpha+\beta)s+\alpha j+\beta k\big). \tag{3.16} $$
For $\alpha,\beta>1$ all arguments at $s=0$ except $(j,k)=(0,0)$ are
$>1$; at $(0,0)$ the value is $\zeta_D(0)=-1$.  At $s=0$ all terms with
$j\ge1$ or $k\ge1$ vanish because the binomials vanish at $s=0$.  For the
derivative, terms with both $j,k\ge1$ vanish to second order
($\binom{s+j-1}{j}\binom{s+k-1}{k}=O(s^2)$), while terms with exactly one
of $j,k$ positive contribute
$\frac1j\zeta_D(\alpha j)$ and $\frac1k\zeta_D(\beta k)$ respectively.
Hence
$$ \zeta'_{AB}(0)=(\alpha+\beta)\zeta'_D(0)
   +\sum_{j\ge1}\frac{(-1)^j c^j}{j}\zeta_D(\alpha j)
   +\sum_{k\ge1}\frac{(-1)^k d^k}{k}\zeta_D(\beta k). $$
Since $\det{}_\zeta D_{\alpha+\beta}
=\exp(-(\alpha+\beta)\zeta'_D(0))$, exponentiating gives
$$ \det{}_\zeta(AB)=\det{}_\zeta D_{\alpha+\beta}
 \exp\!\Big(-\sum_{j\ge1}\frac{(-1)^j c^j}{j}\zeta_D(\alpha j)
             -\sum_{k\ge1}\frac{(-1)^k d^k}{k}\zeta_D(\beta k)\Big). $$
By (3.13), this equals
$\det{}_\zeta(D_\alpha+c)\det{}_\zeta(D_\beta+d)$. $\square$

**Remark 3.5 (contrast with the tensor product).**  Theorem 3.4 is the
p-adic analogue of Theorem 2.3: compositions on one local space have zero
anomaly.  In contrast, p-adic tensor products have non-zero anomalies:
for two p-adic circles at the same prime $p$ with parameters $\alpha,\beta$
(nonzero modes)
$$ \mathfrak a_\otimes(D_\alpha,D_\beta)
 =\frac{1}{\det(D_\alpha)^2\det(D_\beta)^2}
 =p^{-2(\alpha+\beta)/(p-1)}\ne1, \tag{3.17} $$
by Proposition 1.3 and (3.3).

### 3.5 Tensor products involving p-adic and archimedean circles

Using Proposition 1.3, (2.3) and (3.3) (all nonzero-mode operators):
$$ \mathfrak a_\otimes(\Delta'_{S^1(L)},D_{\alpha,\mathbb Z_p})
   =L^{-4}\,p^{-2\alpha/(p-1)}, \tag{3.18} $$
$$ \mathfrak a_\otimes(\Delta'_{S^1(L_1)},\Delta'_{S^1(L_2)})
   =L_1^{-4}L_2^{-4}. \tag{3.19} $$
These numbers are non-zero for every choice of radii and parameters.  We
record explicit numerical checks in §8 (e.g. for $L=2\pi,p=2,\alpha=2$
the anomaly is $0.00004010149318\ldots$).

---

## 4. The multiplicative adelic $C_{\mathbb Q}^1$ model

We use the accepted description of [m3].  On $C_{\mathbb Q}^1=
\ker(|\cdot|_{\mathbb A}:\mathbb A_{\mathbb Q}^\times/\mathbb Q^\times
\to\mathbb R_{>0})$, the dual group is the discrete group of primitive
Dirichlet characters $\chi$ of conductor $N_\chi$.  The conductor operator
has eigenvalues $N_\chi^2/R^2$ and multiplicities $P(f)=\#\{\chi\text{
primitive}:N_\chi=f\}$.  With the trivial character removed,
$$ Z_R(s)=\sum_{\chi\ne1}\Big(\frac{N_\chi^2}{R^2}\Big)^{-s}
   =R^{2s}\Big(\frac{\zeta(2s-1)}{\zeta(2s)^2}-1\Big),\qquad
   \operatorname{Re}s>1. \tag{4.1} $$
We also use the full conductor operator zeta
$Z_R^{\mathrm{full}}(s)=R^{2s}D(s)$ with
$D(s)=\zeta(2s-1)/\zeta(2s)^2$.

### 4.1 Exact determinant

The following is [m3, Theorem 3.2], rewritten in terms of the
Glaisher--Kinkelin constant $A=e^{1/12-\zeta'(-1)}$.

**Theorem 4.1 (adelic determinant; cf. [m3]).**  Let $A$ be the
Glaisher--Kinkelin constant.  Then
$$ Z_R(0)=-\frac43,\qquad
   Z'_R(0)=-\frac83\log R+8\zeta'(-1)-\frac83\zeta'(0), \tag{4.2} $$
and
$$ \det{}'_\zeta\Delta_{C_{\mathbb Q}^1,R}
   =R^{8/3}\exp\!\Big(-8\zeta'(-1)+\frac83\zeta'(0)\Big)
   =R^{8/3}A^8e^{-2/3}(2\pi)^{-4/3}. \tag{4.3} $$
For the full conductor operator (including the trivial character),
$$ Z_R^{\mathrm{full}}(0)=-\frac13,\qquad
   \det{}_\zeta\Delta_{C_{\mathbb Q}^1,R}^{\mathrm{full}}
   =R^{2/3}A^8e^{-2/3}(2\pi)^{-4/3}, \tag{4.4} $$
and $\det{}'_\zeta=R^2\det{}_\zeta^{\mathrm{full}}$, in accordance with
Proposition 1.4 (the trivial character has eigenvalue $1/R^2$).
At $R=1$,
$$ \det{}'_\zeta\Delta_{C_{\mathbb Q}^1,1}
   =0.323960525461114733369167176699799766829224764\ldots \tag{4.5} $$

### 4.2 The mass-shifted adelic determinant and the pole at $s=1$

Define, for $m>0$ and $|u|<1$ with $u=m^2R^2$,
$$ \mathcal Z_{R,m}(s):=R^{2s}\sum_{f\ge1}P(f)\big(f^{-2s}
  (1+u/f^2)^{-s}\big). \tag{4.6} $$
This is the zeta of the conductor operator with eigenvalues
$f^2/R^2+m^2$, including the trivial character $f=1$.  Put
$$ D(s)=\frac{\zeta(2s-1)}{\zeta(2s)^2},\qquad
   D(0)=-\frac13,\qquad D'(0)=8\zeta'(-1)-\frac83\zeta'(0). \tag{4.7} $$

**Theorem 4.2 (massive adelic determinant).**  For $u=m^2R^2$ with
$|u|<1$,
$$ \mathcal Z_{R,m}(s)=R^{2s}\sum_{j\ge0}(-1)^j
   \binom{s+j-1}{j}u^j D(s+j). \tag{4.8} $$
The $j=1$ term has a removable pole at $s=0$; writing
$$ D(1+s)=\frac{r}{s}+c_0+O(s),\qquad
   r=\frac{1}{2\zeta(2)^2}=\frac{18}{\pi^4},\qquad
   c_0=\frac{1}{\zeta(2)^2}\Big(\gamma-\frac{2\zeta'(2)}{\zeta(2)}\Big), \tag{4.9} $$
one has
$$ \mathcal Z_{R,m}(0)=-\frac13-r u \tag{4.10} $$
and
$$ \mathcal Z'_{R,m}(0)=-\frac23\log R+D'(0)
   -u\big(2r\log R+c_0\big)
   +\sum_{j\ge2}\frac{(-1)^j u^j}{j}D(j). \tag{4.11} $$
Consequently
$$ \det{}_\zeta^{\mathrm{full}}(\Delta_{C_{\mathbb Q}^1,R}+m^2)
   =R^{2/3}A^8e^{-2/3}(2\pi)^{-4/3}
    \exp\!\Big(u(2r\log R+c_0)
       -\sum_{j\ge2}\frac{(-u)^j}{j}\frac{\zeta(2j-1)}{\zeta(2j)^2}\Big). \tag{4.12} $$
For the nontrivial characters only (excluding the trivial character of
eigenvalue $1/R^2+m^2$),
$$ \det{}_\zeta^{\ne1}(\Delta_{C_{\mathbb Q}^1,R}+m^2)
   =\frac{R^{8/3}A^8e^{-2/3}(2\pi)^{-4/3}}{1+u}
    \exp\!\Big(u(2r\log R+c_0)
       -\sum_{j\ge2}\frac{(-u)^j}{j}\frac{\zeta(2j-1)}{\zeta(2j)^2}\Big). \tag{4.13} $$
For the operator $\Delta_R+m^2$ in the normalization of [m3] (trivial
character eigenvalue $0$ replaced by $m^2$), multiply (4.13) by $m^2$.
**Proof.**  For $\operatorname{Re}s>1$, expand
$(1+u/f^2)^{-s}=\sum_{j\ge0}(-1)^j\binom{s+j-1}{j}u^j f^{-2j}$ and use
$\sum_{f\ge1}P(f)f^{-2(s+j)}=D(s+j)$; absolute convergence for
$|u|<1$ justifies the interchange.  Only $j=1$ produces a pole at $s=0$
because $D$ has a simple pole at $1$ from $\zeta(2z-1)$ and
$\zeta(2)\ne0$; the residue and constant term are
$$ D(1+s)=\frac{\zeta(1+2s)}{\zeta(2+2s)^2}
   =\Big(\frac1{2s}+\gamma+O(s)\Big)
     \zeta(2)^{-2}\Big(1-4s\frac{\zeta'(2)}{\zeta(2)}+O(s^2)\Big)
   =\frac{1}{2\zeta(2)^2\,s}
     +\frac{\gamma-2\zeta'(2)/\zeta(2)}{\zeta(2)^2}+O(s), $$
giving (4.9).  Multiplying by $-su$ gives the value and derivative in
(4.10)--(4.11); the $j=0$ term gives
$R^{2s}D(s)|_{0}=D(0)$ and derivative $2\log R\,D(0)+D'(0)$; the $j\ge2$
terms give the stated sum.  Exponentiating $-\mathcal Z'_{R,m}(0)$ gives
(4.12).  Formula (4.13) follows by subtracting the trivial-character
eigenvalue: $\mathcal Z^{\ne1}_{R,m}(s)=\mathcal Z_{R,m}(s)
-(1/R^2+m^2)^{-s}$, so at $s=0$ its value is $\mathcal Z_{R,m}(0)-1$ and
its derivative is $\mathcal Z'_{R,m}(0)+\log(1/R^2+m^2)$; exponentiate and
use $R^{-2}(1+u)^{-1}$.  The last statement is Proposition 1.4. $\square$

**Remark 4.3 (pole-induced linear term).**  The linear term
$u(2r\log R+c_0)$ in (4.12) is the shadow of the pole of $Z_R$ at $s=1$
(or of $D$ at $1$).  A naive expansion in integer powers of $m^2$ with
only $\sum_{j\ge1}(-u)^jD(j)/j$ misses it (as an explicit numerical check
showed before the finite part $c_0$ was corrected: the error in
$\mathcal Z'_{R,m}(0)$ was precisely $u\,\zeta'(2)/\zeta(2)^3$).
The naive termwise expansion $\sum_{j\ge1}(-u)^jD(j)/j$ is not defined
because $D$ has a pole at $1$; the correct expansion is analytic in
$u$ for $|u|<1$ and carries the legitimate finite linear term
$u(2r\log R+c_0)$ produced by that pole.

### 4.3 Tensor anomalies involving the adelic model

By (1.2), (4.3) and Theorem 3.1:
$$ \mathfrak a_\otimes(\Delta_{C_{\mathbb Q}^1,R},
   \Delta'_{S^1(L)})
  =(\det{}'_\zeta\Delta_{C_{\mathbb Q}^1,R})^{-2}L^{-14/3}, \tag{4.14} $$
$$ \mathfrak a_\otimes(\Delta_{C_{\mathbb Q}^1,R},D_{\alpha,\mathbb Z_p})
  =(\det{}'_\zeta\Delta_{C_{\mathbb Q}^1,R})^{-2}
   p^{-7\alpha/(3(p-1))}. \tag{4.15} $$
For $R=1,L=2.3$ the first equals $0.1954126057\ldots$; for $R=1,p=2,
\alpha=2$ the second equals $0.3751536395\ldots$ (see §8).  Neither is
$1$; hence no product of local determinants can reproduce the global
adelic determinant even at the level of two factors.

---

## 5. Finite-level adelic quotients and gluing

We recall the finite-level collapse of [m5, Theorem 3.2]: for every compact
open $K\subset\mathbb A_{\mathbb Q,f}$ there is $N\in\mathbb Q_{>0}$ with
$K=N\widehat{\mathbb Z}=\prod_p p^{v_p(N)}\mathbb Z_p$, and
$$ \mathbb A_{\mathbb Q}/(\mathbb Q+K)\;\cong\;\mathbb R/N\mathbb Z. \tag{5.1} $$
The KK Laplacian therefore has modes $k/N$ ($k\in\mathbb Z$), spectral
zeta $2N^{2s}\zeta(2s)$, and (by (2.3) with $L=N$)
$$ \det{}'\Delta_{\mathbb A_{\mathbb Q}/(\mathbb Q+N\widehat{\mathbb Z})}
   =N^2. \tag{5.2} $$

**Theorem 5.1 (determinant gluing identity).**  Let
$N=\prod_{p}p^{k_p}\in\mathbb Q_{>0}$ (finitely many $k_p\in\mathbb Z$
nonzero).  Then
$$ N^2=\prod_{p^{k_p}\parallel N}
   \frac{\det_\zeta D_{2,\mathbb Z_p}}
        {\det_\zeta D_{2,p^{k_p}\mathbb Z_p}}, \qquad
   \det{}_\zeta D_{2,p^{k_p}\mathbb Z_p}
     =p^{2(1/(p-1)-k_p)}. \tag{5.3} $$
**Proof.**  By (3.3) with $\alpha=2$, the numerator is
$p^{2/(p-1)}$ and the denominator is $p^{2(1/(p-1)-k_p)}$, whose ratio
is $p^{2k_p}$.  Multiplying over $p$ gives $\prod p^{2k_p}=N^2$. $\square$

**Remark 5.2.**  Identity (5.3) is an exact *gluing* statement: the
archimedean circle determinant $N^2$ of the finite-level adelic quotient is
a product of ratios of p-adic determinants at the level primes.  It does
not contradict the tensor-product anomaly: it is a statement about
different operators (a circle quotient vs. ratios of p-adic circles), not
about a tensor product.  It also shows that the p-adic compact-circle
determinants carry exactly the arithmetic data $p^{2k_p}$ needed to
reconstruct the finite-level adelic circle determinant.  This is the
positive side of our determinant unification; the negative side is §6.

---

## 6. Global factorization obstructions

### 6.1 Product of local p-adic determinants

Let $D_{\alpha,p}=D_{\alpha,\mathbb Z_p}$.  By (3.3),
$\det{}_\zeta D_{\alpha,p}=p^{\alpha/(p-1)}$.

**Theorem 6.1 (prime-product asymptotic).**  Assume the prime number
theorem (equivalently Mertens' theorem).  For fixed $\alpha>0$,
$$ \prod_{p\le X}\det{}_\zeta D_{\alpha,p}
   =\exp\!\Big(\alpha\sum_{p\le X}\frac{\log p}{p-1}\Big)
   =X^\alpha e^{-\alpha\gamma}\big(1+o(1)\big)\qquad(X\to\infty). \tag{6.1} $$
More precisely,
$$ \sum_{p\le X}\frac{\log p}{p-1}=\log X-\gamma+o(1), \tag{6.2} $$
and with $C_p:=\sum_p\frac{\log p}{p(p-1)}
=\sum_{n\ge2}\mu(n)\frac{\zeta'(n)}{\zeta(n)}
=0.7553666109710937\ldots$,
$$ \sum_{p\le X}\frac{\log p}{p}
   =\log X-\gamma-C_p+o(1). \tag{6.3} $$
**Proof.**  Write
$\frac{\log p}{p-1}=\frac{\log p}{p}+\frac{\log p}{p(p-1)}$.
The second series converges absolutely to $C_p$, and the first satisfies
$\sum_{p\le X}\frac{\log p}{p}=\log X+E+o(1)$ by PNT and partial
summation.  From $-\zeta'/\zeta(s)=\sum_p\frac{\log p}{p^s-1}
=\frac1{s-1}-\gamma+O(s-1)$ as $s\to1^+$ and
$\sum_p\frac{\log p}{p^s(p^s-1)}\to\sum_p\frac{\log p}{p(p-1)}=C_p$,
one gets $E=-\gamma-C_p$; hence (6.3) and (6.2).  The identity
$C_p=\sum_{n\ge2}\mu(n)\zeta'(n)/\zeta(n)$ follows from
$P(s)=\sum_{k\ge1}\frac{\mu(k)}{k}\log\zeta(ks)$ (Möbius inversion of
$\log\zeta(s)=\sum_{k\ge1}P(ks)/k$): differentiating and summing
$P'(r)$ over $r\ge2$ gives the stated Dirichlet series, whose terms decay
exponentially ($|\zeta'(n)/\zeta(n)|\le C2^{-n}$), so it also gives a
rapidly convergent evaluation. $\square$

**Corollary 6.2 (non-factorization of the global adelic determinant).**
The finite part $e^{-\alpha\gamma}$ of the local p-adic determinant
product is a universal Mertens constant, whereas the global adelic
determinant at $R=1$ is
$\det{}'_\zeta\Delta_{C_{\mathbb Q}^1,1}
=0.3239605254611\ldots$.  For $\alpha=2$,
$\prod_{p\le X}\det D_{2,p}/X^2\to e^{-2\gamma}=0.3152367516871934\ldots$, which
differs from $0.3239605254611147\ldots$ by a factor
$1.027673720552\ldots\ne1$.  Thus the unrenormalized identity
$\det{}'_\zeta\Delta_{C_{\mathbb Q}^1,R}
=\prod_p\det D_{2,p}$ is meaningless (the product diverges); after
dividing by the natural growth $X^\alpha$, the finite part is the pure
Mertens constant $e^{-\alpha\gamma}$ and is not the global adelic
determinant.  Matching the two would require an additional non-canonical
constant counterterm $e^{2\gamma}\det{}'_\zeta\Delta_{C_{\mathbb Q}^1,1}$;
in particular the product of local p-adic determinants carries no
Glaisher--Kinkelin constant $A^8$ or $\pi$-factors.  Similarly,
including the archimedean circle factor multiplies by $L^2$ but cannot
produce the $A^8$ factor.

### 6.2 Tensor-product anomaly as a no-go theorem

Proposition 1.3 gives a purely algebraic obstruction to determinant
factorization over a product of local spaces:

**Theorem 6.3 (tensor no-go).**  Let $(A_v)$ be positive self-adjoint
local KK operators with spectral zetas analytic at $0$.  For any finite
nonempty set $S$ of places,
$$ \det{}_\zeta\Big(\bigotimes_{v\in S}A_v\Big)
   =\prod_{v\in S}(\det{}_\zeta A_v)^{\prod_{w\ne v}\zeta_{A_w}(0)}, \tag{6.4} $$
so
$$ \frac{\det_\zeta(\otimes_{v\in S}A_v)}{\prod_{v\in S}\det_\zeta A_v}
   =\prod_{v\in S}(\det{}_\zeta A_v)^{\prod_{w\ne v}\zeta_{A_w}(0)-1}
   \ne1 \tag{6.5} $$
unless the exponents or determinants conspire to cancel (e.g.
$\zeta_{A_w}(0)=1$ for all $w$, or a local determinant equals $1$).  In
our models $\zeta_v(0)\in\{-1,-4/3,p^n-1\}$; for the archimedean and
p-adic circles and the multiplicative adelic operator, $\zeta_v(0)\le-1$,
so the exponents in (6.5) are strictly negative and the anomaly is
non-zero whenever the local determinants are not $1$.  In particular all
explicit examples in (2.11), (3.17)--(3.19), (4.14)--(4.15) are
non-trivial (the finite-level p-adic factor with $p=2,n=1,\alpha=1$ is a
degenerate case where $\zeta(0)=1$ and $\det=2$; the formula (6.5) still
gives the exact value).  Formula (6.5) is the precise sense in which the
zeta-regularized determinant is *not* a multiplicative invariant of an
adelic product of local KK towers.

### 6.3 Cutoff and level anomalies

The finite-level p-adic formula (3.7) gives the exact level anomaly
$$ \log\frac{\det D_{\alpha,n}}{\det D_\alpha}
   =\frac{\alpha\log p}{p-1}\,p^n\big(n(p-1)-1\big)
   \sim\frac{\alpha\log p}{p-1}n p^{n+1}. $$
It is a sharp obstruction to taking the infinite-level zeta determinant as
a limit of ordinary finite spectral products.  Analogously, for the
archimedean circle truncating to $|k|\le K$ gives ordinary products
$\prod_{0<|k|\le K}(k/R)^2=(K!)^4/R^{4K}$, whose logarithm grows like
$4K\log K$; the zeta determinant $L^2$ is a renormalized limit requiring
subtraction of the asymptotic terms.  In the p-adic case the divergence is even more violent
(linear in $n p^{n+1}$ in the logarithm).

### 6.4 Zero-mode and normalization anomalies

By Proposition 1.4:
- changing from $\Delta'_{S^1}$ to $\Delta_{S^1}+m^2$ introduces the
  zero-mode factor $m^2$ in (2.7);
- changing from mean-zero $D_\alpha+c$ to the full operator introduces the
  factor $c$ in (3.13);
- changing from the primed adelic zeta to the full conductor zeta
  introduces the factor $R^2$ in (4.4).
These are exact and are the only "anomalies" of purely zero-mode origin.
They are distinct from the tensor anomaly (6.5) and the cutoff anomaly
(3.7).

---

## 7. Models where no zeta determinant exists

### 7.1 The prime-restricted archimedean tower

**Theorem 7.1 (no zeta determinant for the prime-restricted tower).**
The prime-restricted circle zeta is (dossier Chapter 12,
`results/kk_findings/primetower_deep_dive/report.md`)
$$ Z_{P,R}(s)=2R^{2s}P(2s)=2\sum_p\Big(\frac{p^2}{R^2}\Big)^{-s}. \tag{7.1} $$
By Estermann's theorem, $P(s)=\sum_p p^{-s}$ has a natural boundary at
$\operatorname{Re}s=0$, and hence so does $Z_{P,R}(s)$.  In particular
$Z_{P,R}$ cannot be continued to $s=0$: formally
$Z_{P,R}(0)=2P(0)=2\sum_p1$ diverges (and even the abscissa of
convergence of the defining series is $\operatorname{Re}s=1/2$).  Thus
$\zeta_{P,R}(0)$ and $\zeta'_{P,R}(0)$ do not exist and the zeta
determinant of the prime-restricted KK operator is **undefined**.

For a finite prime truncation $X$,
$$ \zeta_{P,X}(s):=2\sum_{p\le X}\Big(\frac{p^2}{R^2}\Big)^{-s},
\qquad
\zeta_{P,X}(0)=2\pi(X),\qquad
\zeta'_{P,X}(0)=-4\theta(X)+4\pi(X)\log R,
$$
so the ordinary finite-level determinant is
$$ \det{}_\zeta D_{P,X}
   =\exp\!\big(4\theta(X)-4\pi(X)\log R\big). \tag{7.2} $$
Under PNT, $\theta(X)=X+o(X)$ and $\pi(X)=X/\log X+o(X/\log X)$, so
$$ \log\det{}_\zeta D_{P,X}
   =4X\Big(1-\frac{\log R}{\log X}+o(1)\Big)\longrightarrow+\infty \tag{7.3} $$
for every fixed $R>0$.  At $R=1$ the exact identity
$\log\det{}_\zeta D_{P,X}=4\theta(X)$ holds, but $4\theta(X)$ is a
non-canonical counterterm; the natural boundary in $s$ prevents any
analytic renormalization.  Thus the prime-restricted tower has no zeta
determinant and no multiplicative anomaly formula in the sense of this
report.

### 7.2 The additive renormalized adelic Laplacians $E_2$ and $E_{\log}$

**Theorem 7.2 (no zeta determinant for the additive adelic models).**
We cite the accepted results [m5, Theorem 5.1 and Corollary 5.2] and
[m8', Theorem 4.1].  On $X=\mathbb A_{\mathbb Q}/\mathbb Q$ with dual
$\mathbb Q$ and renormalized energy
$$ E_2(q)=\sum_v(|q|_v^2-1)\quad(q\in\mathbb Q^\times),\qquad E_2(0)=0, $$
the operator $\Delta_{E_2}$ has compact resolvent and discrete spectrum,
but its counting function satisfies
$N_{E_2}^+(T)\ge C\exp(cT^{1/3}(\log T)^{1/3})$ (and [m8'] gives the
stronger bound $\exp(c(\log T)^C)$ for every $C$ in the general admissible
weight case).  Consequently
$$ \zeta_{E_2}(s):=\sum_{q:E_2(q)>0}E_2(q)^{-s}=+\infty
   \qquad\text{for every }s\in\mathbb C, \tag{7.4} $$
and the same holds for $E_{\log}(q)=\sum_v(\log|q|_v)^2$
([m5, Proposition 6.1]).  Hence neither $\zeta_{E_2}(0)$,
$\zeta'_{E_2}(0)$ nor the zeta determinants of $\Delta_{E_2}$,
$\Delta_{E_{\log}}$ exist; in particular the anomalies (1.2), (3.7) have
no additive-adic analogue.

**Proposition 7.3 (Fredholm versus zeta determinants).**  For every
$t>0$, $e^{-t\Delta_{E_2}}$ is trace class and
$\Theta_{E_2}(t)=\operatorname{Tr}e^{-t\Delta_{E_2}}<\infty$
([m5, Theorem 4.3]).  The kernel of $E_2$ is three-dimensional
($q=0,\pm1$; [m5, Theorem 4.2]), so the Fredholm determinant is
$$ F_t(z):=\det\nolimits_F(I-z e^{-t\Delta_{E_2}})
   =(1-z)^3\prod_{E_2(q)>0}\big(1-z e^{-tE_2(q)}\big). $$
It is an entire function of $z$ (the product over $E_2(q)>0$ converges
uniformly on compact sets because $\sum_{E_2(q)>0}e^{-tE_2(q)}<\infty$),
with a zero of order $3$ at $z=1$; the reduced product
$$ F_t^*(z):=\prod_{E_2(q)>0}\big(1-z e^{-tE_2(q)}\big) $$
satisfies $F_t^*(1)\in(0,\infty)$.  However,
$$ \det\nolimits_F(e^{-t\Delta_{E_2}})
   =\prod_q e^{-tE_2(q)}
   =\exp\!\Big(-t\sum_{q\in\mathbb Q}E_2(q)\Big)=0, $$
since $\sum_{q\in\mathbb Q}E_2(q)=+\infty$ (for instance
$E_2(2^n)=(2^n-2^{-n})^2\ge1$ for every $n\ge1$; the heat trace is
finite but the operator $\Delta_{E_2}$ is not trace class).  Thus the
Fredholm determinant of $I-z e^{-t\Delta}$ exists as an entire function
of $z$ and the reduced determinant at $z=1$ is a positive finite number,
while the zeta determinant and the multiplicative anomaly of $\Delta$ do
not exist. $\square$

**Remark 7.4.**  The same argument applies to $E_{\log}$ and to every
positive additive weight covered by [m5, Theorem 5.5].  The additive
adelic circle therefore has a well-defined heat trace and Fredholm
determinant but no spectral-zeta determinant; this is a sharp structural
distinction from the multiplicative adelic model, where $Z_R$ is
meromorphic and analytic at $0$.

### 7.3 Synthesis: what a global determinant framework can and cannot be

Collecting the theorems above, the precise content of a single rigorous
global determinant framework for the KK models is:

* **Positive.**  Every compact local model has a finite, explicit
  zeta-regularized determinant (Proposition 1.1, (2.3), Theorem 3.1,
  Theorem 4.1, Theorem 5.1).  The p-adic determinants at the level primes
  reconstruct the finite-level adelic circle determinant exactly through
  the gluing identity (5.3), and the local determinants are continuous
  under scaling, level shifts and mass shifts (Theorems 2.1, 3.2, 3.3,
  4.2).
* **Negative (factorization).**  Determinants do **not** factor over a
  tensor product of local internal spaces: the exact anomaly
  $\mathfrak a_\otimes(A,B)=(\det A)^{\zeta_B(0)-1}
  (\det B)^{\zeta_A(0)-1}$ is non-trivial in every pair of KK models
  (Proposition 1.3, Theorem 6.3), and the product of local p-adic
  determinants has only the Mertens finite part $e^{-\alpha\gamma}$
  rather than the Glaisher--Kinkelin factor of the global adelic
  determinant (Theorem 6.1, Corollary 6.2).
* **Negative (existence).**  The prime-restricted archimedean tower and
  the additive renormalized adelic Laplacians have **no** zeta-regularized
  determinant: natural boundary (Theorem 7.1) or divergence of the
  spectral zeta for every $s$ (Theorem 7.2).  Finite truncations in those
  models either diverge or require a non-canonical counterterm; the only
  remaining Fredholm-type object in the additive model is the entire
  determinant of $I-z e^{-t\Delta}$ (Proposition 7.3), not a zeta
  determinant.

Thus a global adelic determinant framework exists, is explicit, and is
rigid: it is the multiplicative adele-class spectral triple together with
the local p-adic determinant data; it cannot be an unrenormalized product
of local determinants and cannot be extended to the additive adelic or
prime-restricted towers.

---

## 8. Certified computations

The script [`determinants_checks.py`](determinants_checks.py) uses
`mpmath` at 70 decimal digits.  Its saved output is
[`determinants_output.txt`](determinants_output.txt).  The checks are:

1. **Constants.**  $\zeta'(0)=-0.9189385332046727\ldots$,
   $\zeta'(-1)=-0.1654211437004509\ldots$,
   $A=1.2824271291006226\ldots$, $A^8=7.315795782136255\ldots$,
   $r=1/(2\zeta(2)^2)=0.1847876805843180\ldots$,
   $c_0=0.6346117675780713\ldots$.
2. **Circle determinants.**  For $L=1,2\pi,7.5$:
   $-\zeta'_{S^1(L)}(0)$ computed by `mp.diff` of
   $2R^{2s}\zeta(2s)$ agrees with $2\log L$ to $<10^{-69}$; hence
   $\det'=L^2$ to $<10^{-69}$.  Massive determinants
   $4\sinh^2(\pi mR)$ agree with the zeta derivative to $<10^{-67}$ for
   three $(L,m)$ pairs.
3. **Mixed-order circle anomaly.**  For $a=0.3,0.9,1.5,2.4,3.7$,
   $F'(0,a)$ computed by an independent cutoff expansion (with $K=80$,
   $J=80$) agrees with $\log\Gamma(a+1)-\frac32\log(2\pi)$ to better than
   $10^{-29}$ (the worst case $a=3.7$ is limited by the cutoff expansion's
   $a^j/K^j$ tail; the identity is exact by Lemma 2.2).  The ratio
   $\det(AB)/(\det A\det B)$ equals $1$ to printed precision for all
   tested $a$.
4. **p-adic determinants.**  For $(p,\alpha,m)=
   (2,2,0),(3,2,0),(2,1,0),(2,2,1),(2,2,-1),(5,3,2)$,
   `mp.diff` of $\zeta_{\alpha,L}(s)$ at $0$ agrees with
   $-\alpha\log p(m-\frac1{p-1})$ to $<10^{-69}$; determinants agree with
   (3.3) to $<10^{-69}$.  The ball operator $c=-1$ reproduces
   $2.325585649347622\ldots$, $2.120085585361556\ldots$,
   $1.824680939969154\ldots$ for $p=2,3,5$, matching
   [smxveokvc/m2, §4.4].
5. **Finite-level p-adic.**  For $n=1,2,5,10$ at $p=2,\alpha=2$, and
   other $(p,\alpha,n)$, the direct product formula
   $p^{\alpha\sum_{r=1}^n r\varphi(p^r)}$ agrees with the Eulerian
   formula (3.6) exactly (the latter has integer exponent).  The ratio
   (3.7) is verified to relative $10^{-69}$.
6. **Shifted p-adic.**  For $(p,\alpha,c)=(2,2,0.5),(2,2,1),(2,2,-1),
   (3,2,2),(3,3,3)$, the series (3.13) and an independent derivative of
   (3.10) agree to $<10^{-65}$.  The series tail is bounded by
   $C\theta^J$ with $\theta=|c|/p^\alpha<1$; $J=400$ gives $>65$ digits.
7. **p-adic composition anomaly.**  For four parameter sets, the log
   ratio $\zeta'_{AB}(0)-\zeta'_A(0)-\zeta'_B(0)$ is $<10^{-69}$; hence
   $\mathfrak a=1$ to $<10^{-69}$.
8. **Adelic determinant.**  For $R=1,2.5$, `mp.diff` of $Z_R(s)$ at $0$
   agrees with (4.2) to $<10^{-70}$; determinants agree with (4.3)-(4.4)
   to $<10^{-70}$, including the Glaisher form.  At $R=1$:
   $\det{}'\Delta_{C_{\mathbb Q}^1,1}=0.3239605254611147333691\ldots$.
9. **Adelic massive determinant.**  For $(R,u)=(1,0.04),(1.7,0.09),
   (0.6,0.25)$, the series (4.8) differentiated at $s=0$ with $J=120$
   agrees with the closed formula (4.11) to $<10^{-50}$ (for $u=0.25$ the
   truncation error is $\sim u^{120}/120<10^{-74}$; the observed
   $10^{-51}$ is due to the finite-difference step).  The determinant
   formulas (4.12)-(4.13) agree with direct evaluation.
10. **Tensor anomalies.**  For all pairs in (2.11), (3.17)--(3.19),
    (4.14)--(4.15), the anomaly formula (1.2) agrees with independent
    `mp.diff` of $\zeta_A(s)\zeta_B(s)$ at $0$ to $<10^{-70}$.
    Examples:
    - circle $L_1=2\pi$, circle $L_2=1$: anomaly
      $6.416238909177709\ldots\times10^{-4}=L_1^{-4}L_2^{-4}$;
    - circle $L=2\pi$, p-adic $p=2,\alpha=2$: anomaly
      $4.010149318236068\ldots\times10^{-5}$;
    - p-adic $(p=2,\alpha=2)\times(p=2,\beta=1)$: anomaly
      $0.015625=2^{-6}$;
    - adelic $R=1$ $\times$ circle $L=2.3$: anomaly
      $0.1954126057050167\ldots$;
    - adelic $R=1$ $\times$ p-adic $(2,2)$: anomaly
      $0.3751536395710294\ldots$.
11. **Prime-product asymptotics.**  Direct prime sums for
    $N=10^2,10^3,10^4,10^5,10^6$ give
    $2\sum_{p\le N}\log p/(p-1)- (2\log N-2\gamma)$ equal to
    $0.1739,0.0667,0.0260,0.00788,0.00131$, tending to $0$; this
    illustrates (6.1) (the limit is not claimed as a certified tail, only
    as a consistency check; the theorem itself is proved from PNT in
    Theorem 6.1).
12. **Prime-restricted truncations.**  Direct evaluation of (7.2) for
    $N=10^2,\dots,10^5$ and $R=1,2$ confirms the exact formula and the
    linear growth $\log\det=4\theta(X)-4\pi(X)\log R$.
13. **Gluing identity (5.3).**  Exact rational/integer checks for
    $N=2,3,4,6,12,60$ give the same value $N^2$ from the local p-adic
    determinant ratios.

**On certification.**  All identities used in the proofs (Eulerian sums,
determinant formulas, tensor anomaly formula) are exact algebraic or
analytic identities.  The mpmath evaluations are high-precision
consistency checks; for the series (3.13), (4.8) the geometric tail bounds
stated above provide explicit error control, so the displayed digits are
certified up to the mpmath rounding error ($\sim10^{-70}$).  The only
non-elementary inputs are standard complex analysis, the prime number
theorem/Mertens theorem in Theorem 6.1, and the cited accepted results of
the dossier (natural boundary of $P(s)$, p-adic spectral zeta and
finite-level formulas, adelic spectral zeta, additive divergence).

---

## 9. Proved / computed / open ledger

### Proved in this report

- Proposition 1.1 scaling law; Proposition 1.2 direct sums; Proposition
  1.3 tensor-product determinant formula and anomaly (1.2); Proposition
  1.4 zero-mode bookkeeping.
- Circle determinant (2.3); Theorem 2.1 massive circle determinant
  (2.6)-(2.8); Lemma 2.2 analytic continuation and derivatives of
  $F(s,a)$; Theorem 2.3 mixed-order circle product and vanishing anomaly;
  Remark 2.5 circle tensor anomaly.
- Theorem 3.1 general-level p-adic determinant; Theorem 3.2 finite-level
  determinant and cutoff anomaly; Theorem 3.3 shifted p-adic determinant
  (including general level and recovery of the ball operator); Theorem
  3.4 vanishing p-adic composition anomaly; tensor formulas (3.17)-(3.19).
- Theorem 4.1 adelic determinant in Glaisher form; Theorem 4.2 massive
  adelic determinant with pole-induced linear term; tensor anomalies
  (4.14)-(4.15).
- Theorem 5.1 determinant gluing identity for finite-level adelic
  quotients.
- Theorem 6.1 prime-product asymptotic and auxiliary constant $C_p$;
  Corollary 6.2 non-factorization; Theorem 6.3 tensor no-go.
- Theorem 7.1 prime-restricted tower non-existence and truncation growth
  (using Estermann natural boundary and PNT); Theorem 7.2 (no zeta
  determinant for the additive adelic models, citing [m5]); Proposition
  7.3 Fredholm vs zeta determinant for $E_2$; Remark 7.4 for $E_{\log}$
  and general positive weights.
- Sharp obstructions: (i) non-zero tensor anomaly (Proposition 1.3, Theorem 6.3);
  (ii) divergence of finite-level p-adic determinants (Theorem 3.2);
  (iii) prime-product Mertens finite part $\ne$ global determinant
  (Corollary 6.2); (iv) no zeta determinant for prime-restricted tower
  (Theorem 7.1); (v) no zeta determinant for additive adelic models
  (Theorem 7.2, Proposition 7.3 and cited [m5]).

### Computed / certified

- All numerical values in §8 (constants, determinant formulas, anomalies,
  massive adelic formula, prime sums, gluing checks) at 30--70 significant
  digits in `determinants_output.txt`.
- Recovery of the [smxveokvc/m2] ball-operator determinants at $p=2,3,5$.

### Open / not established

- A closed-form expression for the massive adelic determinant beyond the
  convergent power series (4.12) (e.g. in terms of zeros or a functional
  equation) is not obtained.
- The tensor-product anomaly for an infinite restricted tensor product
  over all places is not assigned a canonical renormalized value; we prove
  only that finite products are anomalous and that the prime product of
  local determinants has the Mertens finite part (6.1).
- No claim is made about determinants of non-commuting pseudodifferential
  operators on p-adic or adelic spaces; our vanishing results concern
  operators diagonal in a common character basis.
- The Riemann-hypothesis-equivalent zero structure of $Z_R$ is not used
  except that all poles of $Z_R$ away from $s=1$ lie in
  $\operatorname{Re}s<1$ by [m3]; the determinant formulas themselves are
  unconditional.
- The natural boundary of $P(s)$ is quoted from the dossier (Estermann);
  no new proof of it is given.

---

## 10. References to dossier/team files (read-only)

1. `.ultramath/smxvenfuf/m2/report.md` — p-adic compact circle,
   Vladimirov spectral zeta, finite-level zeta, scale law, p-adic
   interpolation obstruction.
2. `.ultramath/smxvenfuf/m3/report.md` — multiplicative adelic
   $C_{\mathbb Q}^1$, conductor multiplicities $P(f)$, spectral zeta
   $Z_R(s)=R^{2s}(\zeta(2s-1)/\zeta(2s)^2-1)$, poles, RH criterion,
   determinant (Theorem 3.2).
3. `.ultramath/smxvenfuf/m4/report.md` — polynomial dispersions and Igusa
   local zeta (not used for determinants).
4. `.ultramath/smxvenfuf/m5/report.md` — additive adelic quotient,
   product-formula obstruction, finite-level collapse
   $\mathbb A_{\mathbb Q}/(\mathbb Q+K)\cong\mathbb R/N\mathbb Z$,
   renormalized $E_2,E_{\log}$, spectral-zeta divergence.
5. `.ultramath/smxveokvc/m8/report.md` — exact spectrum, product-formula
   mass theorem, Poisson--Connes trace formula, spectral-zeta divergence
   for admissible weights.
6. `.ultramath/smxveokvc/m2/report.md` — p-adic Vladimirov spectral zeta
   $\zeta_D(s)=(p-1)/(p^{\alpha s}-p)$, determinant
   $\det_\zeta D^\alpha=p^{\alpha/(p-1)}$, ball operator $B^\alpha$ and
   its determinant (4.14), Casimir energy.
7. `results/kk_findings/primetower_deep_dive/report.md` and
   `results/prime_tower_deep_dive.md` — prime-restricted tower
   $2R^{2s}P(2s)$, singularities, natural boundary $\operatorname{Re}s=0$.
8. `results/padic_prime_zeta_note.md` — p-adic arithmetic of the prime
   zeta $P(s)$.
