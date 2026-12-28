# P-adic interpolation, exact denominators, and Frobenius congruences for fractional partition polynomials

**Summary.** Let $P_\alpha(q)=(q;q)_\infty^{-\alpha}=\sum_{n\ge0}p_\alpha(n)q^n$, so that $p_\alpha(n)$ is the fractional partition polynomial studied in the archived volumes. The archived results give polynomiality in $\alpha$, the set-partition formula for $n!p_\alpha(n)$, exact denominators at primes dividing the denominator of $\alpha$, and Frobenius congruences for integer $\alpha$. In this note we prove four new, narrow facts:

1. **Positive binomial (Mahler) expansion.** For every $n\ge1$ and every $\alpha\in\mathbb C$,
   $$p_\alpha(n)=\sum_{k=1}^n c(n,k)\binom{\alpha}{k},$$
   where $c(n,k)$ is a positive integer counting the $k$-coloured partitions of $n$ in which all $k$ colours occur; $c(n,1)=p(n)$ and $c(n,n)=1$.
2. **$p$-adic interpolation.** For every prime $p$ and every $\alpha\in\mathbb Z_p$, the polynomial $p_\alpha(n)$ takes values in $\mathbb Z_p$; the map $\alpha\mapsto p_\alpha(n)$ is continuous with explicit modulus, and $p_\alpha(n)\bmod p$ depends only on $\alpha$ modulo $p^{1+\lfloor\log_p n\rfloor}$ (a sharp Lucas-type modulus).
3. **Exact rational denominators.** If $\alpha=a/b$ in lowest terms and $b\ge1$, then no prime not dividing $b$ occurs in the denominator of $p_{a/b}(n)$; combined with the archived valuation at primes dividing $b$,
   $$\operatorname{den}\bigl(p_{a/b}(n)\bigr)
     = b^n\prod_{p\mid b}p^{v_p(n!)}.$$
4. **Frobenius congruences for $p$-adic parameters.** For every prime $p$ and every $\alpha\in\mathbb Z_p$,
   $$p_{p\alpha}(n)\equiv p_\alpha(n/p)\pmod p,$$
   and
   $$p_{\alpha+p}(n)\equiv\sum_{j=0}^{\lfloor n/p\rfloor}
       p_\alpha(n-pj)\,p(j)\pmod p,$$
   together with the corresponding base-$p$ version for arbitrary integer shifts. These extend the archived integer-$\alpha$ Frobenius congruence.

All proofs are self-contained given the archived inputs listed in §1 and checked by the exact-arithmetic script `verify.py`. No literature-priority claim is made.

---

## 1. Setting and archived inputs

Let $q$ be either a complex number with $|q|<1$ or a formal variable. For $\alpha\in\mathbb C$ define
$$B(q):=-\sum_{m=1}^\infty \operatorname{Log}(1-q^m)
       =\sum_{m=1}^\infty\frac{\sigma_1(m)}{m}q^m,
\qquad
P_\alpha(q):=(q;q)_\infty^{-\alpha}
       :=\exp\bigl(\alpha B(q)\bigr)
       =\sum_{n=0}^\infty p_\alpha(n)q^n ,
\tag{1.1}$$
with $\sigma_1(m)=\sum_{d\mid m}d$ and $p_\alpha(0)=1$.

We use the following archived facts.

- **(A1)** [Volume I, m5, Theorem 4.1 and formula (4.4).] For every $n\ge1$, $p_\alpha(n)\in\mathbb Q[\alpha]$ has degree $n$, zero constant term, and
  $$p_\alpha(n)=\sum_{r=1}^n a_{n,r}\alpha^r,
  \qquad a_{n,r}>0\quad(1\le r\le n),
  \qquad a_{n,n}=\frac1{n!},\qquad a_{n,1}=\frac{\sigma_1(n)}n .
  \tag{1.2}$$
  More generally, for integer $m\ge1$, $p_m(n)$ counts $m$-coloured partitions of $n$ (a multiset of pairs $(\text{part size},\text{colour})$, colours from an $m$-element set, total size $n$), and $p_0(n)=0$ for $n\ge1$.
- **(A2)** [Volume III, m5, Corollary 1.2, formula (1.5).] If $\alpha=a/b$ with $a\in\mathbb Z$, $b\ge1$, $\gcd(a,b)=1$, and $p$ is a prime with $p\mid b$, then
  $$v_p\bigl(p_{a/b}(n)\bigr)=-n\,v_p(b)-v_p(n!).
  \tag{1.3}$$
- **(A3)** [Volume III, m5, Corollary 1.3, formula (1.6).] For every prime $\ell$ and all integers $m,n\ge1$,
  $$p_{m+\ell}(n)\equiv
    \sum_{j=0}^{\lfloor n/\ell\rfloor}p_m(n-\ell j)\,p_1(j)
    \pmod\ell .
  \tag{1.4}$$
  We recover this as a special case of Theorem 5.2 below, but it is not used in the proofs.

We also use the standard polynomial identity
$$\binom{x}{k}=\frac{x(x-1)\cdots(x-k+1)}{k!},
\qquad
x^r=\sum_{k=0}^r S(r,k)\,k!\binom{x}{k},
\tag{1.5}$$
where $S(r,k)$ are the Stirling numbers of the second kind, and the finite-difference identity
$$\Delta^k f(0)=\sum_{j=0}^k(-1)^{k-j}\binom{k}{j}f(j),
\qquad (\Delta f)(x)=f(x+1)-f(x).
\tag{1.6}$$

---

## 2. The positive binomial expansion

A **$k$-coloured partition** of $n$ is a multiset of pairs $(s,c)$ with $s\ge1$, $c\in\{1,\dots,k\}$ and total size $\sum s=n$. We say that it **uses all $k$ colours** if every colour $c\in\{1,\dots,k\}$ occurs at least once.

### Theorem 2.1 (coloured-partition / binomial expansion)

For every $n\ge1$ let
$$c(n,k):=\#\{\text{$k$-coloured partitions of $n$ using all $k$ colours}\},
\qquad 1\le k\le n .
\tag{2.1}$$
Then:

1. $c(n,k)\in\mathbb Z_{>0}$ for $1\le k\le n$, and for all $\alpha\in\mathbb C$,
   $$p_\alpha(n)=\sum_{k=1}^n c(n,k)\binom{\alpha}{k}.
   \tag{2.2}$$
2. The coefficients are given by the finite differences
   $$c(n,k)=\Delta^k p_\bullet(n)\big|_{\alpha=0}
     =\sum_{j=0}^k(-1)^{k-j}\binom{k}{j}p_j(n),
   \tag{2.3}$$
   and, in terms of the ordinary coefficients (1.2),
   $$c(n,k)=k!\sum_{r=k}^n a_{n,r}S(r,k).
   \tag{2.4}$$
3. $c(n,1)=p(n)$ (the ordinary partition number) and $c(n,n)=1$. More generally, for every integer $m\ge0$,
   $$p_m(n)=\sum_{k=1}^{\min(m,n)}\binom{m}{k}c(n,k).
   \tag{2.5}$$

The first rows are
$$\begin{array}{c|rrrrrr}
 n\backslash k&1&2&3&4&5&6\\ \hline
 1&1\\
 2&2&1\\
 3&3&4&1\\
 4&5&10&6&1\\
 5&7&22&21&8&1\\
 6&11&43&59&36&10&1
\end{array}
\tag{2.6}$$

#### Proof

For an integer $m\ge1$, an $m$-coloured partition of $n$ uses exactly $k$ colours for a unique $k\in\{1,\dots,\min(m,n)\}$. Choosing those $k$ colours from the $m$ available colours in $\binom{m}{k}$ ways and relabelling them by $\{1,\dots,k\}$ gives a bijection with the objects counted by $c(n,k)$. Hence (2.5) holds for every integer $m\ge1$ (and trivially also for $m=0$ since both sides vanish for $n\ge1$). By (A1), $p_m(n)$ is a polynomial in $m$ of degree at most $n$. The right-hand side of (2.5) is also a polynomial in $m$ of degree at most $n$, because $\binom{m}{k}$ is a polynomial of degree $k\le n$. Two polynomials of degree at most $n$ agreeing at all non-negative integers $m$ are equal; this proves (2.2) for all $\alpha\in\mathbb C$, and also (2.5) for all integers $m\ge0$.

The positivity $c(n,k)>0$ for $1\le k\le n$ follows by taking the partition of $n$ into $n$ ones and colouring its parts so that all $k$ colours occur (possible since $n\ge k$). For $k=1$ one gets ordinary partitions, so $c(n,1)=p(n)$. For $k=n$, using all $n$ colours forces at least $n$ parts, hence the partition $1+\cdots+1$ with each colour used exactly once, so $c(n,n)=1$.

Equation (2.3) is obtained by applying $\Delta^k$ at $0$ to the polynomial identity (2.2) and using $\Delta\binom{\alpha}{r}=\binom{\alpha}{r-1}$. Alternatively, it is inclusion–exclusion for colourings using all colours. Equation (2.4) follows by substituting (1.2) into (2.2) and comparing coefficients in the binomial basis via (1.5). In particular (2.3) shows that the $c(n,k)$ are integers. ∎

**Corollary 2.2.** For every $n\ge1$, $p_\alpha(n)$ is an integer-valued polynomial on $\mathbb Z$: $p_m(n)\in\mathbb Z$ for every $m\in\mathbb Z$. (For $m\ge0$ this was already in (A1); for negative $m$ the binomial coefficients $\binom{m}{k}=(-1)^k\binom{k-m-1}{k}$ are integers.)

---

## 3. $p$-adic integrality, continuity, and a Lucas modulus

### Lemma 3.1 (binomial coefficients at $p$-adic arguments)

Let $p$ be a prime, $k\ge1$ and $\alpha,\beta\in\mathbb Z_p$. Then:
1. $\displaystyle\binom{\alpha}{k}\in\mathbb Z_p$.
2. $\displaystyle v_p\!\left(\binom{\alpha}{k}-\binom{\beta}{k}\right)
   \ge v_p(\alpha-\beta)-v_p(k!)$.

#### Proof

The polynomial identity
$$\prod_{i=0}^{k-1}(\alpha-i)-\prod_{i=0}^{k-1}(\beta-i)
   =(\alpha-\beta)Q_k(\alpha,\beta)$$
with $Q_k\in\mathbb Z[X,Y]$ (expand by telescoping) gives
$$\binom{\alpha}{k}-\binom{\beta}{k}
  =\frac{\alpha-\beta}{k!}\,Q_k(\alpha,\beta).$$
Since $\alpha,\beta\in\mathbb Z_p$ and $Q_k$ has integer coefficients, $Q_k(\alpha,\beta)\in\mathbb Z_p$, which proves (2). For (1), choose a non-negative integer $m\equiv\alpha\pmod{p^{v_p(k!)}}$ (if $v_p(k!)=0$ choose any integer $m$, e.g. $m=0$). Then $\binom{m}{k}\in\mathbb Z$ and (2) gives $v_p(\binom{\alpha}{k}-\binom{m}{k})\ge0$; hence $\binom{\alpha}{k}\in\mathbb Z_p$. ∎

### Theorem 3.2 ($p$-adic interpolation and integrality)

Let $p$ be a prime and fix $n\ge1$.

1. For every $\alpha\in\mathbb Z_p$,
   $$p_\alpha(n)\in\mathbb Z_p,$$
   and the formal power series $P_\alpha(q)=\sum_{n\ge0}p_\alpha(n)q^n$ lies in $\mathbb Z_p[[q]]$.
2. For all $\alpha,\beta\in\mathbb Z_p$,
   $$v_p\bigl(p_\alpha(n)-p_\beta(n)\bigr)
      \ge v_p(\alpha-\beta)-v_p(n!)
   \tag{3.1}$$
   (with the left side interpreted as $+\infty$ when $p_\alpha(n)=p_\beta(n)$). In particular, $\alpha\mapsto p_\alpha(n)$ is continuous (indeed a polynomial) from $\mathbb Z_p$ to $\mathbb Z_p$.

#### Proof

Both sides of (2.2) are polynomials in $\alpha$ with rational coefficients, so the identity may be evaluated at any $\alpha\in\mathbb Z_p\subset\mathbb Q_p$. By (2.2) and Lemma 3.1(1), each term $c(n,k)\binom{\alpha}{k}$ belongs to $\mathbb Z_p$, proving (1). For (2), by (2.2) and Lemma 3.1(2),
$$v_p\bigl(p_\alpha(n)-p_\beta(n)\bigr)
 \ge \min_{1\le k\le n}
    \left(v_p(\alpha-\beta)-v_p(k!)\right)
 \ge v_p(\alpha-\beta)-v_p(n!),$$
because $k!\mid n!$ for $k\le n$. ∎

### Theorem 3.3 (Lucas congruence modulo $p$)

Let $p$ be prime and write the base-$p$ expansions
$$\alpha=\sum_{i\ge0}\alpha_i p^i\quad(\alpha\in\mathbb Z_p,\ \alpha_i\in\{0,\dots,p-1\}),\qquad
 k=\sum_{i\ge0}k_i p^i\quad(k\ge0).$$
Then for every $k\ge0$,
$$\binom{\alpha}{k}\equiv\prod_{i\ge0}\binom{\alpha_i}{k_i}\pmod p .
\tag{3.2}$$
Consequently, for every $n\ge1$, if $L=L(n,p):=1+\lfloor\log_p n\rfloor$ (so that $p^{L-1}\le n<p^L$), then
$$p_\alpha(n)\equiv\sum_{k=1}^n c(n,k)\prod_{i=0}^{L-1}\binom{\alpha_i}{k_i}\pmod p,
\tag{3.3}$$
and if $\alpha\equiv\beta\pmod{p^L}$ then
$$p_\alpha(n)\equiv p_\beta(n)\pmod p.
\tag{3.4}$$

#### Proof

For $N\ge1$ put $A_N=\sum_{i=0}^{N-1}\alpha_i p^i\in\mathbb Z_{\ge0}$. Then $\alpha-A_N\in p^N\mathbb Z_p$, and Lemma 3.1(2) gives
$v_p(\binom{\alpha}{k}-\binom{A_N}{k})\ge N-v_p(k!)$, which tends to $+\infty$; hence $\binom{\alpha}{k}\equiv\binom{A_N}{k}\pmod p$ for $N$ sufficiently large. For the non-negative integer $A_N$, reducing the polynomial identity
$(1+x)^{A_N}=\prod_{i=0}^{N-1}((1+x)^{p^i})^{\alpha_i}$ modulo $p$ and using $(1+x)^{p^i}\equiv1+x^{p^i}\pmod p$ in $\mathbb F_p[x]$ yields the classical Lucas formula
$\binom{A_N}{k}\equiv\prod_{i\ge0}\binom{\alpha_i}{k_i}\pmod p$ (only $i<N$ and $k_i\le\alpha_i$ contribute). This proves (3.2). Formula (3.3) follows by multiplying by $c(n,k)$ and summing (2.2); if $k\le n<p^L$, then $k_i=0$ for $i\ge L$, so the product has $L$ factors and depends only on $\alpha_0,\dots,\alpha_{L-1}$, i.e. on $\alpha\bmod p^L$. This gives (3.4). ∎

**Remark 3.4 (sharpness of the exponent).** For $n=p^{L-1}$ the exponent $L$ cannot be lowered. Indeed $\alpha=0$ and $\beta=n$ satisfy $\alpha\equiv\beta\pmod{p^{L-1}}$, while $p_0(n)=0$ and, by (3.3), $p_n(n)\equiv c(n,n)=1\pmod p$ (for $k<n$ the Lucas product contains a zero digit; for $k=n$ it is $1$).

---

## 4. Exact rational denominators

### Theorem 4.1 (denominators of $p_{a/b}(n)$)

Let $n\ge1$ and let $\alpha=a/b$ with $a\in\mathbb Z$, $b\ge1$, $\gcd(a,b)=1$. Then:

1. For every prime $p\nmid b$, $p_{a/b}(n)\in\mathbb Z_p$; equivalently $v_p(p_{a/b}(n))\ge0$.
2. The reduced denominator of $p_{a/b}(n)$ is
   $$\operatorname{den}\bigl(p_{a/b}(n)\bigr)
     = b^n\prod_{p\mid b}p^{v_p(n!)}.
   \tag{4.1}$$
3. In particular $p_{a/b}(n)\in\mathbb Z[1/b]$, and $n!\,p_{a/b}(n)$ has denominator dividing $b^n$.

#### Proof

If $p\nmid b$, then $a/b\in\mathbb Z_p$, so Theorem 3.2(1) gives $p_{a/b}(n)\in\mathbb Z_p$, proving (1). If $p\mid b$, the archived valuation formula (1.3) gives
$v_p(p_{a/b}(n))=-n\,v_p(b)-v_p(n!)$. Thus the denominator has exactly the prime factors $p\mid b$, with exponents $n\,v_p(b)+v_p(n!)$, which is (4.1). Since $b^n=\prod_{p\mid b}p^{n v_p(b)}$, the last assertion follows from $n!\,p_{a/b}(n)$ and $n!$ having denominator only at primes dividing $b$. ∎

Theorem 4.1 settles the open point in Volume III m5 §6 about primes $\ell\le n$ not dividing $b$: such primes never divide the denominator.

---

## 5. Frobenius congruences on $\mathbb Z_p$

We first record the elementary Frobenius congruence for $p$-adic power series.

### Lemma 5.1

If $F(q)=\sum_{n\ge0}a_nq^n\in\mathbb Z_p[[q]]$, then
$$F(q)^p\equiv F(q^p)\pmod p \qquad\text{in }\mathbb Z_p[[q]].$$

#### Proof

Reducing modulo $p$ in $\mathbb F_p[[q]]$, all mixed multinomial coefficients in $(\sum a_nq^n)^p$ are divisible by $p$, so $F(q)^p\equiv\sum a_n^pq^{pn}$. In $\mathbb F_p$ one has $a_n^p=a_n$, hence the result. ∎

For $\alpha\in\mathbb Z_p$ and an integer $r\ge0$, the identities
$$P_{\alpha+r}(q)=P_\alpha(q)P_r(q),\qquad P_r(q)=P_1(q)^r,\qquad P_{p\alpha}(q)=P_\alpha(q)^p
\tag{5.1}$$
hold in $\mathbb Q_p[[q]]$. Indeed, for complex parameters they follow from $P_\alpha=\exp(\alpha B)$; coefficientwise they are polynomial identities in the parameters with rational coefficients, and for $\alpha\in\mathbb Z_p$ all coefficients on both sides lie in $\mathbb Z_p$ by Theorem 3.2(1).

### Theorem 5.2 (Frobenius congruences for $p$-adic $\alpha$)

Let $p$ be prime and $\alpha\in\mathbb Z_p$. In $\mathbb Z_p[[q]]$:

1. **Scaling congruence.**
   $$P_{p\alpha}(q)\equiv P_\alpha(q^p)\pmod p,
   \tag{5.2}$$
   equivalently
   $$p_{p\alpha}(n)\equiv
     \begin{cases}
       p_\alpha(n/p),&p\mid n,\\
       0,&p\nmid n,
     \end{cases}
     \pmod p .
   \tag{5.3}$$
2. **Shift congruence.**
   $$P_{\alpha+p}(q)\equiv P_\alpha(q)P_1(q^p)\pmod p,
   \tag{5.4}$$
   equivalently
   $$p_{\alpha+p}(n)\equiv\sum_{j=0}^{\lfloor n/p\rfloor}
       p_\alpha(n-pj)\,p(j)\pmod p,
   \tag{5.5}$$
   where $p(j)=p_1(j)$ is the ordinary partition number.
3. **General integer shift.** Let $r\ge0$ have base-$p$ expansion $r=\sum_{i=0}^L r_i p^i$, $r_i\in\{0,\dots,p-1\}$. Then
   $$P_{\alpha+r}(q)\equiv P_\alpha(q)\prod_{i=0}^L P_{r_i}\bigl(q^{p^i}\bigr)\pmod p,
   \tag{5.6}$$
   equivalently
   $$p_{\alpha+r}(n)\equiv
     \sum_{\substack{k,j_0,\dots,j_L\ge0\\
        k+\sum_{i=0}^L p^i j_i=n}}
     p_\alpha(k)\prod_{i=0}^L p_{r_i}(j_i)
     \pmod p .
   \tag{5.7}$$
   (Here $p_{r_i}(j)$ are integers; for $r_i=0$, $P_0(q)=1$.)

#### Proof

By (5.1), $P_{p\alpha}=P_\alpha^p$; Lemma 5.1 gives $P_\alpha^p\equiv P_\alpha(q^p)\pmod p$, which is (5.2) and hence (5.3). Next,
$$P_{\alpha+p}=P_\alpha P_p=P_\alpha P_1^p
  \equiv P_\alpha(q)P_1(q^p)\pmod p,$$
using Lemma 5.1 for $P_1\in\mathbb Z[[q]]$, giving (5.4)–(5.5). For (5.6),
$$P_r=P_1^r=\prod_{i=0}^L(P_1^{p^i})^{r_i}
 \equiv\prod_{i=0}^L P_1(q^{p^i})^{r_i}
 =\prod_{i=0}^L P_{r_i}(q^{p^i})\pmod p,$$
because $P_1^{p^i}\equiv P_1(q^{p^i})\pmod p$ by iterating Lemma 5.1. Multiplying by $P_\alpha$ gives (5.6). Finally, the coefficient of $q^{p^i j_i}$ in $P_1(q^{p^i})^{r_i}=P_{r_i}(q^{p^i})$ is the coefficient of $q^{j_i}$ in $P_{r_i}(q)=P_1(q)^{r_i}$, namely $p_{r_i}(j_i)$; taking the Cauchy product gives (5.7). ∎

**Corollary 5.3.** Let $\alpha=a/b$ be rational with $p\nmid b$. Then (5.3), (5.5), and (5.7) hold modulo $p$ in the usual sense for rational numbers with denominator prime to $p$. Taking $\alpha=m\in\mathbb Z$ and $r=p$ in (5.5) recovers the archived congruence (1.4).

---

## 6. Deterministic verification

The script `verify.py` uses only exact integer/rational arithmetic and SymPy rational algebra (no randomness, no floating point). It checks:

1. the archived recurrence and the shape of $p_\alpha(n)$ for $n\le14$;
2. the binomial expansion (2.2) symbolically for $n\le14$, the positive-integer property of $c(n,k)$, the table (2.6), and formulas (2.3)–(2.4) (including the Stirling expression);
3. the denominator formula (4.1) for 21 rational parameters and $n\le30$;
4. $p$-adic integrality for $p=2,3,5,7$ and the continuity modulus (3.1);
5. the Lucas modulus (3.4), the rational Lucas reduction (3.3), and sharpness at $n=p^{L-1}$;
6. the Frobenius scaling (5.3), shift (5.5), general base-$p$ congruence (5.7), and recovery of the archived integer congruence (1.4).

The saved output `verify_output.txt` contains 13 passing checks and ends with `ALL CHECKS PASSED`.

---

## 7. Scope, limitations, and relation to archived work

**New results proved here.** Theorem 2.1 (positive integral binomial/Mahler expansion and the combinatorial meaning of $c(n,k)$); Theorem 3.2 ($p$-adic integrality and continuity of $\alpha\mapsto p_\alpha(n)$ on $\mathbb Z_p$); Theorem 3.3 (Lucas modulus and its sharpness); Theorem 4.1 (absence of primes not dividing $b$ from denominators, hence the exact denominator formula); Theorem 5.2 (Frobenius scaling, shift and general base-$p$ congruences for all $\alpha\in\mathbb Z_p$).

**Archived inputs quoted.** The properties of $p_\alpha(n)$ as a polynomial and the coloured-partition interpretation (A1) are from Volume I m5; the valuation formula (1.3) at primes $p\mid b$ and the integer-$\alpha$ Frobenius congruence (1.4) are from Volume III m5. Theorem 4.1 uses (1.3) for primes dividing $b$ and adds the complementary primes; Theorem 5.2 recovers (1.4) as the case $\alpha=m\in\mathbb Z$, $r=p$, and extends it to all $p$-adic $\alpha$ and all integer shifts.

**Not addressed here.** No asymptotic, zero-distribution, varying-$\alpha$, or complex-$\alpha$ statement is proved; those remain as listed in the archived reports. Denominators at primes dividing $b$ are quoted from the archive rather than re-proved. Only congruences modulo $p$ are given; the continuity modulus (3.1) gives a quantitative version of $p$-adic interpolation, but no full Dwork-type mod-$p^k$ family is claimed. No literature-priority claim is made, and no file under `results/` was modified.
