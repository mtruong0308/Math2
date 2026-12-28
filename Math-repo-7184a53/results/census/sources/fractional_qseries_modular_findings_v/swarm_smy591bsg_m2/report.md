# Sharp $p$-adic Lipschitz continuity and optimal mod-$p^m$ dependence moduli for the fractional partition polynomials $p_\alpha(n)$

*Swarm `smy591bsg`, member `m2`, direction `d2`.*

## 0. Summary

Let $p$ be a prime and, for $\alpha\in\mathbb Z_p$ and $n\ge 1$,
$$
P_\alpha(q)=(q;q)_\infty^{-\alpha}=\sum_{n\ge0}p_\alpha(n)q^n ,
\qquad
p_\alpha(0)=1.
$$
The archived report `smy57ytle_m2` proved the positive integral binomial (Mahler) expansion
$$
p_\alpha(n)=\sum_{k=1}^{n}c(n,k)\binom{\alpha}{k}
\qquad(c(n,k)\in\mathbb Z_{>0},\ c(n,n)=1),
\tag{0.1}
$$
the $p$-adic integrality $p_\alpha(n)\in\mathbb Z_p$ for $\alpha\in\mathbb Z_p$, and the
continuity bound $v_p(p_\alpha(n)-p_\beta(n))\ge v_p(\alpha-\beta)-v_p(n!)$.
Its explicit Lucas modulus said that $p_\alpha(n)\bmod p$ depends only on
$\alpha\bmod p^{1+\lfloor\log_p n\rfloor}$; the archive explicitly did not claim a
quantitative mod-$p^m$ family for $m>1$.

In this note we replace $-v_p(n!)$ by the optimal bound $-\lfloor\log_p n\rfloor$
and obtain the full sharp hierarchy modulo every $p^m$.

> **Theorem 1 (sharp Lipschitz bound for the binomial polynomials).**
> For every prime $p$, all $\alpha,\beta\in\mathbb Z_p$ and every integer $k\ge1$,
> $$
> v_p\!\left(\binom{\alpha}{k}-\binom{\beta}{k}\right)
>   \ge v_p(\alpha-\beta)-\lfloor\log_p k\rfloor ,
> \tag{0.2}
> $$
> where $\lfloor\log_p k\rfloor$ is the largest integer $r\ge0$ with $p^r\le k$.
> The exponent is sharp: for $k=p^r$ and $\alpha=\beta+p^N$ with $N\ge r$,
> $$
> v_p\!\left(\binom{\beta+p^N}{p^r}-\binom{\beta}{p^r}\right)=N-r .
> \tag{0.3}
> $$

> **Theorem 2 (sharp $p$-adic Lipschitz continuity of $p_\alpha(n)$).**
> For every prime $p$, all $\alpha,\beta\in\mathbb Z_p$ and every $n\ge1$,
> $$
> v_p\bigl(p_\alpha(n)-p_\beta(n)\bigr)
>   \ge v_p(\alpha-\beta)-\lfloor\log_p n\rfloor .
> \tag{0.4}
> $$
> Equivalently, with $|x|_p=p^{-v_p(x)}$,
> $$
> \bigl|p_\alpha(n)-p_\beta(n)\bigr|_p
>   \le p^{\lfloor\log_p n\rfloor}\,|\alpha-\beta|_p .
> \tag{0.5}
> $$
> The Lipschitz constant $p^{\lfloor\log_p n\rfloor}$ is optimal for every
> $n$ of the form $n=p^r$ (Theorem 3 below).

> **Theorem 3 (all-$m$ dependence modulus and its sharpness).**
> Let $p$ be prime, $n\ge1$ and $m\ge1$.
> 1. If $\alpha,\beta\in\mathbb Z_p$ satisfy
>    $$
>    \alpha\equiv\beta\pmod{p^{\,m+\lfloor\log_p n\rfloor}},
>    \tag{0.6}
>    $$
>    then
>    $$
>    p_\alpha(n)\equiv p_\beta(n)\pmod{p^m}.
>    \tag{0.7}
>    $$
>    (In the archived notation $L=L(n,p)=1+\lfloor\log_p n\rfloor$, the modulus is
>    $p^{\,L+m-1}$.) In particular, $p_\alpha(n)\bmod p^m$ is a locally constant
>    function on $\mathbb Z_p$ depending only on $\alpha$ modulo
>    $p^{\,m+\lfloor\log_p n\rfloor}$; it may be computed by replacing $\alpha$
>    with any integer in its residue class.
> 2. The exponent $m+\lfloor\log_p n\rfloor$ cannot be lowered universally. More
>    precisely, let $n=p^r$ ($r\ge0$) and put $E=m+r$. Then $\alpha=0$ and
>    $\beta=p^{E-1}$ satisfy $\alpha\equiv\beta\pmod{p^{E-1}}$, while
>    $$
>    p_\beta(n)\equiv (-1)^{\,n-1}p^{m-1}\pmod{p^m},
>    \qquad
>    v_p\bigl(p_\beta(n)-p_0(n)\bigr)=m-1 .
>    \tag{0.8}
>    $$
>    Hence $p_\beta(n)\not\equiv p_\alpha(n)\pmod{p^m}$ although
>    $\alpha\equiv\beta\pmod{p^{\,m+\lfloor\log_p n\rfloor-1}}$.
> 3. For $m=1$, (0.6)--(0.7) is exactly the archived Lucas modulus
>    ($\alpha\equiv\beta\pmod{p^{1+\lfloor\log_p n\rfloor}}$ implies
>    $p_\alpha(n)\equiv p_\beta(n)\pmod p$); the case $m>1$ is new.

All proofs are elementary and self-contained given the archived expansion (0.1) and
integrality of the binomial polynomials. Deterministic exact-arithmetic checks are
in `verify.py`; the saved output `verify_output.txt` ends in `ALL CHECKS PASSED`.
No literature-priority claim is made.

---

## 1. Setting and archived inputs

For a prime $p$, let $v_p$ be the normalized $p$-adic valuation on $\mathbb Q_p$
($v_p(p)=1$, $v_p(0)=+\infty$), and let
$$
\mathbb Z_p=\{\alpha\in\mathbb Q_p:v_p(\alpha)\ge0\}.
$$
For $k\ge0$ and $\alpha\in\mathbb Q_p$ put
$$
\binom{\alpha}{k}:=\frac{\alpha(\alpha-1)\cdots(\alpha-k+1)}{k!},
\qquad
\binom{\alpha}{0}:=1.
\tag{1.1}
$$

We use the following archived facts, quoted as inputs and not reproved here.

- **(A1)** [`smy4v4gqj_m5`, Theorem 4.1; `smy57ytle_m2`, Theorem 2.1]
  For every $\alpha\in\mathbb C$ (and hence coefficientwise in $\mathbb Q_p$),
  $$
  p_\alpha(n)=\sum_{k=1}^{n}c(n,k)\binom{\alpha}{k}
  \qquad(n\ge1),
  \tag{1.2}
  $$
  where $c(n,k)\in\mathbb Z_{>0}$ for $1\le k\le n$, $c(n,1)=p(n)$ and
  $c(n,n)=1$. Also $p_0(n)=0$ for $n\ge1$, and for every integer $m\ge1$,
  $p_m(n)\in\mathbb Z_{\ge0}$ counts the $m$-coloured partitions of $n$.
- **(A2)** [`smy57ytle_m2`, Lemma 3.2 and Theorem 3.2]
  For every prime $p$, every $\alpha\in\mathbb Z_p$ and every $k\ge1$,
  $$
  \binom{\alpha}{k}\in\mathbb Z_p ,
  \qquad
  p_\alpha(n)\in\mathbb Z_p\quad(n\ge1).
  \tag{1.3}
  $$
  (The archived proof of (1.3) uses the bound
  $v_p(\binom{\alpha}{k}-\binom{\beta}{k})\ge v_p(\alpha-\beta)-v_p(k!)$,
  which is not sharp; Theorem 1 below improves it to the right-hand side of (0.2).)
- **(A3)** [`smy57ytle_m2`, Theorem 3.3]
  The Lucas modulus: for $L=1+\lfloor\log_p n\rfloor$,
  $\alpha\equiv\beta\pmod{p^L}$ implies $p_\alpha(n)\equiv p_\beta(n)\pmod p$.
  This is recovered as the case $m=1$ of Theorem 3 and is not used in the proof.

The only further ingredients are the polynomial identity
$$
(1+t)^\alpha:=\sum_{j\ge0}\binom{\alpha}{j}t^j ,
\qquad
(1+t)^\alpha=(1+t)^\beta(1+t)^{\alpha-\beta}
\quad\text{in }\mathbb Z_p[[t]]
\tag{1.4}
$$
for $\alpha,\beta\in\mathbb Z_p$, and the elementary identity
$\binom{x}{j}=\frac{x}{j}\binom{x-1}{j-1}$.
The identity (1.4) is Vandermonde's polynomial identity
$\sum_{i+j=k}\binom{\alpha}{i}\binom{\beta}{j}=\binom{\alpha+\beta}{k}$,
which holds over $\mathbb Q$ for all $\alpha,\beta$ (both sides are polynomials
of degree at most $k$ agreeing for all non-negative integers) and may therefore be
evaluated at $\alpha,\beta\in\mathbb Z_p$, where both sides lie in $\mathbb Z_p$
by (A2).

---

## 2. Proof of Theorem 1

Fix $\alpha,\beta\in\mathbb Z_p$ and $k\ge1$. Put $h=\alpha-\beta$ and
$N:=v_p(h)\in\mathbb Z_{\ge0}\cup\{+\infty\}$. If $N=+\infty$ there is nothing
to prove. If $N\le\lfloor\log_p k\rfloor$, the right-hand side of (0.2) is
non-positive and (0.2) follows from (A2), since both binomial coefficients lie in
$\mathbb Z_p$. Hence assume $N>\lfloor\log_p k\rfloor$.

For every $j\ge1$ we have $h\in\mathbb Z_p$ and $h-1\in\mathbb Z_p$, so
$\binom{h-1}{j-1}\in\mathbb Z_p$ by (A2). From
$$
\binom{h}{j}=\frac{h}{j}\binom{h-1}{j-1}
$$
we get
$$
v_p\!\left(\binom{h}{j}\right)
 \ge v_p(h)-v_p(j)
 \ge N-\lfloor\log_p j\rfloor
 \ge N-\lfloor\log_p k\rfloor
 \qquad(1\le j\le k),
\tag{2.1}
$$
because $v_p(j)\le\lfloor\log_p j\rfloor\le\lfloor\log_p k\rfloor$
for $1\le j\le k$.

Now apply (1.4) with $\alpha=\beta+h$ and extract the coefficient of $t^k$:
$$
\binom{\beta+h}{k}-\binom{\beta}{k}
 =\sum_{j=1}^{k}\binom{h}{j}\binom{\beta}{k-j}.
\tag{2.2}
$$
Every factor $\binom{\beta}{k-j}$ belongs to $\mathbb Z_p$ by (A2), and every
$\binom{h}{j}$ has valuation at least $N-\lfloor\log_p k\rfloor$ by (2.1).
Therefore the right-hand side of (2.2) has valuation at least
$N-\lfloor\log_p k\rfloor$, proving (0.2).

For the sharpness assertion (0.3), take $k=p^r$, $\beta=0$ and $h=p^N$ with
$N\ge r$. Then $\binom{p^N}{p^r}$ has valuation
$$
v_p\!\left(\binom{p^N}{p^r}\right)=N-r .
\tag{2.3}
$$
Indeed, for $1\le k\le p^N$ one has
$\binom{p^N}{k}=\frac{p^N}{k}\binom{p^N-1}{k-1}$; modulo $p$,
$(1+t)^{p^N-1}\equiv \frac{1+t^{p^N}}{1+t}
 \equiv \sum_{i=0}^{p^N-1}(-1)^it^i \pmod p$,
so $\binom{p^N-1}{k-1}\equiv(-1)^{k-1}\not\equiv0\pmod p$, and (2.3) follows.
Taking $k=p^r$ gives $v_p(\binom{p^N}{p^r})=N-r$, so (0.3) holds (and, in
particular, the bound (0.2) is attained). $\square$

---

## 3. Proof of Theorem 2

Fix $\alpha,\beta\in\mathbb Z_p$ and $n\ge1$. By the archived Mahler expansion
(1.2),
$$
p_\alpha(n)-p_\beta(n)
 =\sum_{k=1}^{n}c(n,k)
   \left(\binom{\alpha}{k}-\binom{\beta}{k}\right),
\qquad c(n,k)\in\mathbb Z .
\tag{3.1}
$$
By Theorem 1 each summand has valuation at least
$v_p(\alpha-\beta)-\lfloor\log_p k\rfloor
 \ge v_p(\alpha-\beta)-\lfloor\log_p n\rfloor$.
Hence the sum has valuation at least $v_p(\alpha-\beta)-\lfloor\log_p n\rfloor$,
which is (0.4). Translating $v_p$ into the absolute value gives (0.5). $\square$

---

## 4. Proof of Theorem 3

### 4.1 The dependence modulus

Let $m\ge1$ and suppose (0.6) holds, i.e.
$v_p(\alpha-\beta)\ge m+\lfloor\log_p n\rfloor$. Theorem 2 gives
$$
v_p\bigl(p_\alpha(n)-p_\beta(n)\bigr)
 \ge \bigl(m+\lfloor\log_p n\rfloor\bigr)-\lfloor\log_p n\rfloor
 =m,
$$
which is (0.7). For the final assertion of Theorem 3(1), given
$\alpha\in\mathbb Z_p$ choose an integer $a\ge0$ with
$a\equiv\alpha\pmod{p^{\,m+\lfloor\log_p n\rfloor}}$ (truncate the base-$p$
expansion). Then $p_a(n)\equiv p_\alpha(n)\pmod{p^m}$; for the non-negative
integer $a$, $p_a(n)$ is an ordinary integer by (A1).

### 4.2 Sharpness at prime powers

Let $n=p^r$ with $r\ge0$, $m\ge1$, and put $E=m+r$. Take $\alpha=0$ and
$\beta=p^{E-1}=p^{m+r-1}$. Then $v_p(\beta)=E-1=m+r-1$, so
$\alpha\equiv\beta\pmod{p^{E-1}}$:
the difference has valuation $E-1=m+\lfloor\log_p n\rfloor-1$, one less than the
exponent in (0.6).

We evaluate $p_\beta(n)$ modulo $p^m$ using (1.2):
$$
p_\beta(n)=\sum_{k=1}^{n}c(n,k)\binom{p^{E-1}}{k}.
\tag{4.1}
$$
For $1\le k<n=p^r$ we have $v_p(k)\le r-1$, so by (2.3),
$$
v_p\!\left(\binom{p^{E-1}}{k}\right)
 =E-1-v_p(k)
 \ge (m+r-1)-(r-1)=m .
\tag{4.2}
$$
For $k=n=p^r$, (2.3) gives
$$
v_p\!\left(\binom{p^{E-1}}{p^r}\right)
 =(m+r-1)-r=m-1,
\tag{4.3}
$$
and more precisely
$\binom{p^{E-1}}{p^r}\equiv(-1)^{n-1}p^{m-1}\pmod{p^m}$:
indeed, writing $n=p^r$,
$$
\binom{p^{E-1}}{n}
 =\frac{p^{E-1}}{n}\binom{p^{E-1}-1}{n-1}
 =p^{m-1}\binom{p^{E-1}-1}{n-1},
$$
and, as above, $\binom{p^{E-1}-1}{n-1}\equiv(-1)^{n-1}\pmod p$.
Since $c(n,n)=1$ by (A1), all terms with $k<n$ vanish modulo $p^m$ by (4.2),
while the term $k=n$ contributes
$(-1)^{n-1}p^{m-1}\pmod{p^m}$. Thus
$$
p_\beta(n)\equiv(-1)^{n-1}p^{m-1}\pmod{p^m}.
\tag{4.4}
$$
In particular $p_\beta(n)\not\equiv0\pmod{p^m}$, while $p_0(n)=0$ by (A1), and
$v_p(p_\beta(n)-p_0(n))=v_p(p_\beta(n))=m-1$. This proves (0.8) and the sharpness
statement. (The case $m=1$, $r=0$ gives $\beta=1$, $p_1(1)=1$, consistent with
$p^{E-1}=1$ and the congruence modulus $p^0=1$ being vacuous.)

Finally, the case $m=1$ of (0.6)--(0.7) is
$\alpha\equiv\beta\pmod{p^{1+\lfloor\log_p n\rfloor}}\Rightarrow
p_\alpha(n)\equiv p_\beta(n)\pmod p$, which is exactly the archived Lucas
modulus (A3). $\square$

---

## 5. Relation to archived work, scope and limitations

### 5.1 New results proved here

- **Theorem 1:** the optimal Lipschitz bound
  $v_p(\binom{\alpha}{k}-\binom{\beta}{k})\ge v_p(\alpha-\beta)-\lfloor\log_p k\rfloor$,
  together with its sharpness (0.3). The archived bound had $v_p(k!)$ in place of
  $\lfloor\log_p k\rfloor$.
- **Theorem 2:** the resulting sharp bound
  $v_p(p_\alpha(n)-p_\beta(n))\ge v_p(\alpha-\beta)-\lfloor\log_p n\rfloor$
  (equivalently the sharp Lipschitz constant $p^{\lfloor\log_p n\rfloor}$),
  improving the archived bound with $v_p(n!)$.
- **Theorem 3:** the all-$m$ dependence modulus
  $p_\alpha(n)\bmod p^m$ depends only on $\alpha\bmod p^{\,m+\lfloor\log_p n\rfloor}$,
  and its sharpness at $n=p^r$ with the explicit nonzero residue
  $(-1)^{n-1}p^{m-1}\pmod{p^m}$.

### 5.2 Archived inputs

The Mahler expansion (1.2), the integrality (1.3), the normalizations
$c(n,n)=1$, $p_0(n)=0$, and the $m=1$ Lucas modulus are quoted from
`smy57ytle_m2` (and ultimately `smy4v4gqj_m5` for the definition and
coloured-partition interpretation). We do not reprove them. The archived
Lipschitz bound with $v_p(n!)$ and the archived Lucas modulus are recovered as
weaker special cases. No file under `results/` was modified.

### 5.3 Not claimed

- No Dwork-type congruence family modulo $p^m$ expressing $p_{\alpha+p^N}(n)$
  in terms of Frobenius shifts is claimed; Theorem 3 is a sharp **continuity**
  (dependence) modulus, not a Frobenius formula mod $p^m$.
- No statement about zeros of $p_\alpha(n)$ in $\alpha$, about zero-free
  half-planes, or about the $n$-asymptotics of $p_\alpha(n)$ is proved here.
  Those remain the other items listed as open in the archived reports.
- No claim is made about composite moduli or about the exact optimal exponent
  for individual $n$ that are not prime powers; sharpness is proved at every
  prime power $n=p^r$, which suffices to show that the displayed uniform
  exponent cannot be lowered in general.
- No literature-priority claim is made.

---

## 6. Deterministic verification

`verify.py` uses exact Python integers and `fractions.Fraction` only; there is no
floating point, no randomness, and no external data. It performs the following
checks.

1. Reconstruction of $c(n,k)$ for $n\le16$ by finite differences of the
   integer values $p_j(n)$ ($0\le j\le n$), verification of $c(n,k)>0$,
   $c(n,1)=$ ordinary partition number, $c(n,n)=1$, and verification of the
   Mahler expansion (1.2) for integer and rational parameters.
2. Exact checks of Theorem 1 (inequality (0.2)) for
   $p\in\{2,3,5,7\}$, $1\le k\le24$, $N\le8$, several $p$-adic shifts and
   bases, including negative bases; and exact checks of the sharpness identity
   (0.3) at $k=p^r$.
3. Exact checks of Theorem 2 for $p\in\{2,3,5,7\}$, $1\le n\le16$, integer
   $\alpha,\beta$ with various valuations $v_p(\alpha-\beta)$, and rational
   parameters with denominator coprime to $p$ (evaluated in $\mathbb Z_p$ via
   modular inverses).
4. Exact checks of the modulus (0.7) for $p\in\{2,3,5\}$ and $1\le m\le5$,
   including non-integral rational $\alpha\in\mathbb Z_p$.
5. Exact checks of sharpness (0.8) at $n=p^r$ for $p\in\{2,3,5\}$ with small
   $r$, including the exact residue $(-1)^{n-1}p^{m-1}\pmod{p^m}$ and the
   verification that $\alpha=0$ and $\beta=p^{E-1}$ are congruent modulo
   $p^{E-1}$ but give values differing modulo $p^m$.
6. Verification that the case $m=1$ reduces to the archived Lucas modulus for
   all tested parameters.

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.
