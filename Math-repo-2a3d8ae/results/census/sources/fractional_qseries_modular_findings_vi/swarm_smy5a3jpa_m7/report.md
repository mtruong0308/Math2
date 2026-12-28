# Optimal $p$-adic Lipschitz exponent at every $n$ and the sharp dependence modulus modulo every composite modulus for the fractional partition polynomials $p_\alpha(n)$

*Swarm `smy5a3jpa`, member `m7`, direction `d3`.*

## 0. Summary

Let $p$ be a prime and let $v_p$ be the normalized $p$-adic valuation on $\mathbb Q_p$ ($v_p(p)=1$, $v_p(0)=+\infty$). For $\alpha\in\mathbb C$ and $n\ge 0$ define the fractional partition numbers
$$
P_\alpha(q)=(q;q)_\infty^{-\alpha}=\sum_{n\ge0}p_\alpha(n)q^n ,
\qquad p_\alpha(0)=1 .
$$
The archive proved the positive integral Mahler expansion
$$
p_\alpha(n)=\sum_{k=1}^n c(n,k)\binom{\alpha}{k}
\qquad(n\ge1),
\tag{0.1}
$$
with $c(n,k)\in\mathbb Z_{>0}$, $c(n,n)=1$ (archive `smy57ytle_m2`, Theorem 2.1), the $p$-adic integrality of the binomial polynomials and of $p_\alpha(n)$ (archive `smy57ytle_m2`, Lemma 3.1 and Theorem 3.2), and the sharp uniform bound
$$
v_p\bigl(p_\alpha(n)-p_\beta(n)\bigr)
 \ge v_p(\alpha-\beta)-\lfloor\log_p n\rfloor
\qquad(\alpha,\beta\in\mathbb Z_p)
\tag{0.2}
$$
(archive `smy591bsg_m2`, Theorem 2, equation (0.4)). In `smy591bsg_m2`, Theorem 3 and its sharpness example (0.8) were stated only for $n=p^r$, and §5.3 explicitly left open (i) the exact optimal exponent for individual $n$ that are not prime powers and (ii) composite moduli. This note settles both.

> **Theorem A (optimal $p$-adic Lipschitz exponent for every $n$).**
> Let $p$ be a prime and $n\ge1$, and put $r:=\lfloor\log_p n\rfloor$ (so $p^r\le n<p^{r+1}$).
> Then there exist integers $\beta\ge0$ and $\alpha=\beta+p^r$ such that
> $$
> v_p(\alpha-\beta)=r,
> \qquad
> p\nmid\bigl(p_\alpha(n)-p_\beta(n)\bigr),
> \qquad\text{i.e.}\qquad
> v_p\bigl(p_\alpha(n)-p_\beta(n)\bigr)=0.
> \tag{0.3}
> $$
> Consequently the optimal exponent in (0.2) is exactly $r$:
> $$
> \sup_{\substack{\alpha,\beta\in\mathbb Z_p\\ \alpha\ne\beta,\ p_\alpha(n)\ne p_\beta(n)}}
> \Bigl(v_p(\alpha-\beta)-v_p\bigl(p_\alpha(n)-p_\beta(n)\bigr)\Bigr)
> =\lfloor\log_p n\rfloor,
> \tag{0.4}
> $$
> and the Lipschitz constant $p^{\lfloor\log_p n\rfloor}$ in
> $$
> \bigl|p_\alpha(n)-p_\beta(n)\bigr|_p
> \le p^{\lfloor\log_p n\rfloor}\,|\alpha-\beta|_p
> \tag{0.5}
> $$
> is optimal for **every** $n\ge1$, not only for $n$ a prime power. The equality (0.3) is witnessed by non-negative ordinary integers.

> **Theorem B (sharp dependence modulus modulo every $M$).**
> Let $M\ge1$ be an integer and let $M=\prod_{p\mid M}p^{m_p}$ be its prime factorization ($m_p=v_p(M)\ge1$). For $n\ge1$ put
> $$
> \Lambda(M,n):=\prod_{p\mid M}p^{\,m_p+\lfloor\log_p n\rfloor}.
> \tag{0.6}
> $$
> Then, for all integers $A,B$,
> $$
> A\equiv B\pmod{\Lambda(M,n)}
> \quad\Longrightarrow\quad
> p_A(n)\equiv p_B(n)\pmod{M}.
> \tag{0.7}
> $$
> Moreover $\Lambda(M,n)$ is the smallest universal modulus: if an integer $d\ge1$ has the property
> $$
> A\equiv B\pmod d \ \Longrightarrow\ p_A(n)\equiv p_B(n)\pmod M
> \qquad\text{for all }A,B\in\mathbb Z,
> \tag{0.8}
> $$
> then $\Lambda(M,n)\mid d$. In particular, for every prime $p$, every $m\ge1$ and every $n\ge1$, the modulus
> $p^{\,m+\lfloor\log_p n\rfloor}$ for $p_\alpha(n)\bmod p^m$ cannot be lowered, and for composite $M$ the
> Chinese-remainder product (0.6) is sharp. For $n=p^r$ this recovers the sharp prime-power statement
> (0.6)--(0.8) of `smy591bsg_m2`, Theorem 3.

Both theorems are proved completely below using only the archived inputs quoted in §1. Deterministic
exact-arithmetic verification is in `verify.py`; its saved output `verify_output.txt` ends with
`ALL CHECKS PASSED`. No literature-priority claim is made.

---

## 1. Setting and archived inputs

For $k\ge0$ and $x\in\mathbb Q_p$ put
$$
\binom{x}{0}:=1,\qquad
\binom{x}{k}:=\frac{x(x-1)\cdots(x-k+1)}{k!}\quad(k\ge1).
\tag{1.1}
$$
We write $\mathbb Z_p=\{x\in\mathbb Q_p:v_p(x)\ge0\}$. We use the following archived statements;
none is reproved as new.

- **(A1)** [`results/fractional_qseries_modular_findings_iv/swarm_smy57ytle_m2/report.md`, Theorem 2.1, formulas (2.1)--(2.2)]
  For every $n\ge1$ there are integers $c(n,k)\in\mathbb Z_{>0}$ ($1\le k\le n$), with $c(n,1)=p(n)$ (the ordinary partition number) and $c(n,n)=1$, such that for all $\alpha\in\mathbb C$ (and hence coefficientwise as a polynomial identity in $\alpha$)
  $$
  p_\alpha(n)=\sum_{k=1}^n c(n,k)\binom{\alpha}{k}.
  \tag{1.2}
  $$
  Also $p_m(n)\in\mathbb Z$ for every integer $m$ (Corollary 2.2 of the same report).
- **(A2)** [`results/fractional_qseries_modular_findings_iv/swarm_smy57ytle_m2/report.md`, Lemma 3.1(1) and Theorem 3.2(1)]
  For every prime $p$, every $\alpha\in\mathbb Z_p$ and every $k\ge1$,
  $$
  \binom{\alpha}{k}\in\mathbb Z_p,
  \qquad\text{and hence}\qquad
  p_\alpha(n)\in\mathbb Z_p\quad(n\ge1).
  \tag{1.3}
  $$
- **(A3)** [`results/fractional_qseries_modular_findings_v/swarm_smy591bsg_m2/report.md`, Theorem 2, equations (0.4)--(0.5)]
  For every prime $p$, every $n\ge1$ and all $\alpha,\beta\in\mathbb Z_p$,
  $$
  v_p\bigl(p_\alpha(n)-p_\beta(n)\bigr)
   \ge v_p(\alpha-\beta)-\lfloor\log_p n\rfloor.
  \tag{1.4}
  $$
- **(A4)** [`results/fractional_qseries_modular_findings_iv/swarm_smy57ytle_m2/report.md`, Theorem 3.3, formula (3.2)]
  If $\alpha=\sum_{i\ge0}\alpha_i p^i\in\mathbb Z_p$ and $k=\sum_{i\ge0}k_i p^i$ ($\alpha_i,k_i\in\{0,\dots,p-1\}$), then
  $$
  \binom{\alpha}{k}\equiv \prod_{i\ge0}\binom{\alpha_i}{k_i}\pmod p .
  \tag{1.5}
  $$
  (Only the classical Lucas formula for $\mathbb Z_p$; it is used in Lemma 2.3 below.)
- **(A5)** In `smy591bsg_m2`, §5.3 (“Not claimed”), the report explicitly states that no claim is made about composite moduli or about the exact optimal exponent for individual $n$ that are not prime powers, sharpness having been proved there only at $n=p^r$. The present note fills exactly these two gaps.

We also use standard elementary facts: the Vandermonde polynomial identity
$\binom{x+y}{k}=\sum_{i=0}^k\binom{x}{k-i}\binom{y}{i}$ valid as a polynomial identity over $\mathbb Q$ (hence at every $x,y\in\mathbb Q_p$); the product formula $\binom{x}{i}=\frac{x}{i}\binom{x-1}{i-1}$; and the Chinese remainder theorem. No other external input is used.

---

## 2. Finite-difference and valuation lemmas

Fix a prime $p$ and $n\ge1$, and write $r:=\lfloor\log_p n\rfloor$, so
$$
p^r\le n<p^{r+1}=p\cdot p^r.
\tag{2.1}
$$
Let $f_n(\alpha):=p_\alpha(n)=\sum_{k=1}^n c(n,k)\binom{\alpha}{k}$ for $\alpha\in\mathbb Z_p$ (well-defined by (A1)--(A2)). For $i\ge1$ and $\beta\in\mathbb Z_p$ define
$$
D_i(\beta):=\sum_{k=i}^n c(n,k)\binom{\beta}{k-i}
\qquad(\text{the empty sum is }0\text{ if }i>n).
\tag{2.2}
$$
By (A2), $D_i(\beta)\in\mathbb Z_p$ for every $i$ and every $\beta\in\mathbb Z_p$. For integer $\beta\ge0$, $D_i(\beta)$ is also the $i$-th forward difference $\Delta^i f_n(\beta)$ with unit step, since $\Delta\binom{\beta}{k}=\binom{\beta}{k-1}$.

### Lemma 2.1 (Newton finite-difference expansion)

For all $\alpha,\beta\in\mathbb Z_p$, putting $h:=\alpha-\beta$,
$$
f_n(\beta+h)-f_n(\beta)
 =\sum_{i=1}^n \binom{h}{i}\,D_i(\beta).
\tag{2.3}
$$

#### Proof

By Vandermonde, for every $k\ge0$,
$$
\binom{\beta+h}{k}
 =\sum_{i=0}^k\binom{h}{i}\binom{\beta}{k-i}.
$$
Multiply by $c(n,k)$ and sum over $1\le k\le n$. The $i=0$ term is
$\sum_{k=1}^n c(n,k)\binom{\beta}{k}=f_n(\beta)$; this gives (2.3). Since all terms are in $\mathbb Z_p$ by (A2), the identity holds in $\mathbb Q_p$. ∎

### Lemma 2.2 (a nonzero binomial-basis polynomial is a nonzero function mod $p$)

Let $J\ge0$ and let $a_0,\dots,a_J\in\mathbb Z_p$ with $a_J\not\equiv0\pmod p$. Let
$$
G(\beta):=\sum_{j=0}^J a_j\binom{\beta}{j}\qquad(\beta\ge0\text{ an integer}).
$$
Then there exists $\beta_0\in\{0,1,\dots,J\}$ with $G(\beta_0)\not\equiv0\pmod p$.

#### Proof

If $G(\beta)\equiv0\pmod p$ for all integers $\beta\ge0$, evaluate successively at $\beta=0,1,\dots,J$. At $\beta=m$ one has $\binom{m}{j}=0$ for $j>m$ and $\binom{m}{m}=1$; induction on $m$ gives $a_0\equiv a_1\equiv\dots\equiv a_J\equiv0\pmod p$, contradicting $a_J\not\equiv0\pmod p$. ∎

In particular, if $1\le i\le n$, then in the expansion
$$
D_i(\beta)=\sum_{k=i}^n c(n,k)\binom{\beta}{k-i}
\tag{2.4}
$$
the coefficient of $\binom{\beta}{n-i}$ is $c(n,n)=1$, and $n-i\ge0$. Hence, by Lemma 2.2, for every $i\in\{1,\dots,n\}$ there exists an integer $\beta\in\{0,\dots,n-i\}$ with
$$
D_i(\beta)\not\equiv0\pmod p.
\tag{2.5}
$$

### Lemma 2.3 (valuations of $\binom{h}{i}$ for $h\in\mathbb Z_p$)

Let $h\in\mathbb Z_p$ and $i\ge1$.
1. If $h\ne0$, then
   $$
   v_p\binom{h}{i}\ge v_p(h)-v_p(i).
   \tag{2.6}
   $$
2. Let $N\ge r+1$, let $h\in\mathbb Z_p$ satisfy $v_p(h)=N$, and write $h=p^N u$ with $u\in\mathbb Z_p^\times$; let $u_0\in\{1,\dots,p-1\}$ be its residue mod $p$. Then for $1\le i\le n<p^{r+1}\le p^N$:
   - if $v_p(i)<r$, then $v_p\binom{h}{i}\ge N-r+1$;
   - if $v_p(i)=r$, write $i=m p^r$ with $1\le m\le q:=\lfloor n/p^r\rfloor\le p-1$; then
     $$
     \binom{h}{i}\equiv
       (-1)^{i-1}\,u_0\,m^{-1}\,p^{N-r}
       \pmod{p^{N-r+1}}.
     \tag{2.7}
     $$
3. If $N=r$, $h\in\mathbb Z_p$ satisfies $v_p(h)=r$ and $h/p^r\equiv1\pmod p$, and $1\le i\le n<p^{r+1}$, then
   $$
   \binom{h}{i}\equiv
   \begin{cases}
     1 \pmod p,& i=p^r,\\
     0 \pmod p,& 1\le i\le n,\ i\ne p^r.
   \end{cases}
   \tag{2.8}
   $$

#### Proof

(1) From $\binom{h}{i}=\frac{h}{i}\binom{h-1}{i-1}$ and $\binom{h-1}{i-1}\in\mathbb Z_p$ by (A2), since $h-1\in\mathbb Z_p$.

(2) The valuation bound follows from (1) because $v_p(i)\le r-1$ if $v_p(i)<r$. Now let $i=m p^r$, with $1\le m\le q$ (indeed $i\le n$ and $i<p^{r+1}$ force $p\nmid m$ and $m\le p-1$). Again
$$
\binom{h}{i}=\frac{h}{i}\binom{h-1}{i-1}
 =p^{N-r}\,\frac{u}{m}\,\binom{h-1}{i-1}.
\tag{2.9}
$$
Since $v_p(h)=N$, we have $h\equiv0\pmod{p^N}$, hence $h-1\equiv-1\equiv p^N-1\pmod{p^N}$; its base-$p$ digits in positions $0,\dots,N-1$ are all $p-1$. As $i-1<p^{r+1}\le p^N$, all nonzero digits of $i-1$ occur among positions $0,\dots,N-1$. By the Lucas congruence (A4), writing $b_s=(i-1)_s$ for the base-$p$ digits of $i-1$,
$$
\binom{h-1}{i-1}
 \equiv\prod_{s=0}^{N-1}\binom{p-1}{b_s}
 \equiv\prod_{s=0}^{N-1}(-1)^{b_s}
 =(-1)^{i-1}\pmod p.
\tag{2.10}
$$
Here we used $\binom{p-1}{b}\equiv(-1)^b\pmod p$ for $0\le b\le p-1$ (the case $b=p-1$ is clear, and for $0\le b<p-1$ the product $\prod_{a=1}^b(p-a)/a\equiv(-1)^b$ has invertible denominators mod $p$), and $\sum_s b_s\equiv i-1\pmod 2$ (for $p$ odd because $p^s\equiv1\pmod2$; for $p=2$ both sides have sign $1$ mod $2$). Substituting (2.10) into (2.9) gives (2.7), since $u\equiv u_0\pmod p$.

(3) Since $h=p^r u$ with $u\equiv1\pmod p$, the base-$p$ digits of $h$ satisfy $h_0=\dots=h_{r-1}=0$ and $h_r=1$. As $1\le i\le n<p^{r+1}$, the digits of $i$ in positions $\ge r+1$ vanish, and Lucas (A4) gives
$\binom{h}{i}\equiv\binom{1}{i_r}\prod_{s<r}\binom{0}{i_s}\pmod p$.
This is $1$ exactly when all $i_s=0$ for $s<r$ and $i_r\le1$; for $i\ge1$ this means $i=p^r$, and it is $0$ otherwise. ∎

---

## 3. Proof of Theorem A

Let $p$ be prime, $n\ge1$, $r=\lfloor\log_p n\rfloor$.

**Upper bound.** It is exactly (A3): for all $\alpha,\beta\in\mathbb Z_p$,
$v_p(f_n(\alpha)-f_n(\beta))\ge v_p(\alpha-\beta)-r$. Hence the supremum in (0.4) is at most $r$.

**Lower bound and sharpness.** Take $i=p^r$ in (2.4). By (2.5) (with $i=p^r\le n$) there exists an integer $\beta_0\in\{0,\dots,n-p^r\}$ such that
$$
D_{p^r}(\beta_0)\not\equiv0\pmod p.
\tag{3.1}
$$
Put $\alpha_0:=\beta_0+p^r$. Then $v_p(\alpha_0-\beta_0)=r$, and the Newton expansion (2.3) with $h=p^r$ reads
$$
f_n(\alpha_0)-f_n(\beta_0)
 =\sum_{i=1}^{n}\binom{p^r}{i}D_i(\beta_0).
\tag{3.2}
$$
For $1\le i<p^r$ we have $v_p\binom{p^r}{i}=r-v_p(i)\ge1$ (indeed $\binom{p^r}{i}=\frac{p^r}{i}\binom{p^r-1}{i-1}$); for $i>p^r$ we have $\binom{p^r}{i}=0$ as an integer; and for $i=p^r$, $\binom{p^r}{p^r}=1$. Reducing (3.2) modulo $p$ therefore gives
$$
f_n(\alpha_0)-f_n(\beta_0)\equiv D_{p^r}(\beta_0)\not\equiv0\pmod p.
\tag{3.3}
$$
Thus $v_p(f_n(\alpha_0)-f_n(\beta_0))=0$, while $v_p(\alpha_0-\beta_0)=r$. This proves (0.3), gives lower bound $r$ in (0.4), and shows that the constant in (0.5) cannot be smaller than $p^r$. Combined with the upper bound, Theorem A follows. ∎

---

## 4. Proof of Theorem B

Let $M\ge1$ with $M=\prod_{p\mid M}p^{m_p}$ and $n\ge1$; as before $r_p:=\lfloor\log_p n\rfloor$.

### 4.1 Validity of the modulus $\Lambda(M,n)$

Assume $A,B\in\mathbb Z$ satisfy $A\equiv B\pmod{\Lambda(M,n)}$. Fix $p\mid M$. Then
$v_p(A-B)\ge m_p+r_p$ because $p^{m_p+r_p}\mid\Lambda(M,n)$. Applying (A3) in $\mathbb Q_p$ to the integers $A,B\in\mathbb Z\subset\mathbb Z_p$ gives
$$
v_p\bigl(p_A(n)-p_B(n)\bigr)\ge (m_p+r_p)-r_p=m_p.
$$
Since this holds for every $p\mid M$, the integer $p_A(n)-p_B(n)$ (integral by (A1) for $A,B\ge0$; and for negative integers by (A1) too, as $p_m(n)\in\mathbb Z$ for all $m\in\mathbb Z$) is divisible by $\prod_{p\mid M}p^{m_p}=M$. This proves (0.7). ∎

### 4.2 A local sharpness lemma for $N\ge r+1$

We need a small refinement of Theorem A for higher powers.

### Lemma 4.1

Let $p$ be prime, $n\ge1$, $r=\lfloor\log_p n\rfloor$, and let $N\ge r+1$ be an integer. Put $q:=\lfloor n/p^r\rfloor$ and $L(\beta):=\sum_{m=1}^{q}A_mD_{mp^r}(\beta)\pmod p$ with $A_m$ as in (4.2). Then there exists an integer $\beta$ (indeed $0\le\beta\le n-p^r$) such that $L(\beta)\not\equiv0\pmod p$ and, with $h:=p^N$,
$$
v_p\bigl(f_n(\beta+h)-f_n(\beta)\bigr)=N-r.
\tag{4.1}
$$
In particular, $v_p(h)=N=m+r-1$ and $p^{m-1}\parallel f_n(\beta+h)-f_n(\beta)$ when $m:=N-r+1\ge2$.

#### Proof

Put $q:=\lfloor n/p^r\rfloor$; from (2.1), $1\le q\le p-1$. For $1\le m\le q$ define
$$
A_m:=(-1)^{m p^r-1}\,m^{-1}\in\mathbb F_p^\times
\tag{4.2}
$$
(well-defined since $1\le m\le p-1$). Consider the function on integers
$$
L(\beta):=\sum_{m=1}^{q} A_m D_{m p^r}(\beta)\pmod p.
\tag{4.3}
$$
Expanding $D_{mp^r}$ by (2.4), the largest binomial index occurring in $L(\beta)$ is $n-p^r$, and its coefficient is $A_1 c(n,n)=A_1$: indeed the term $(m,k)=(1,n)$ gives $\binom{\beta}{n-p^r}$, while for $m\ge2$ and $k\le n$ one has $k-mp^r\le n-2p^r<n-p^r$, and for $m=1,k<n$ one has $k-p^r<n-p^r$. Since $A_1\ne0$ in $\mathbb F_p$, Lemma 2.2 gives an integer $\beta\in\{0,\dots,n-p^r\}$ with
$L(\beta)\not\equiv0\pmod p$.

Now take $h=p^N$ with $N\ge r+1$. In (2.3), for each $1\le i\le n$:
- if $v_p(i)<r$, then by Lemma 2.3(2), $v_p\binom{p^N}{i}\ge N-r+1$, so the $i$-th term in (2.3) has valuation at least $N-r+1$ (because $D_i(\beta)\in\mathbb Z_p$);
- if $v_p(i)>r$, then $p^{r+1}\mid i\le n$, contradicting $n<p^{r+1}$;
- if $v_p(i)=r$, write $i=mp^r$ with $1\le m\le q$; Lemma 2.3(2) with $u=1$ gives
  $\binom{p^N}{mp^r}\equiv A_m p^{N-r}\pmod{p^{N-r+1}}$, so the $i$-th term equals
  $A_m D_{mp^r}(\beta)\,p^{N-r}$ modulo $p^{N-r+1}$.

Therefore
$$
f_n(\beta+h)-f_n(\beta)
 \equiv p^{N-r}\sum_{m=1}^{q}A_m D_{mp^r}(\beta)
 =p^{N-r}L(\beta)
 \not\equiv0\pmod{p^{N-r+1}},
\tag{4.4}
$$
which gives (4.1). ∎

### 4.3 Optimality of $\Lambda(M,n)$

Suppose $d\ge1$ has property (0.8). We show $\Lambda(M,n)\mid d$. Assume for contradiction that some prime $p\mid M$ has
$$
s:=v_p(d)\le m_p+r_p-1.
\tag{4.5}
$$
Put $N:=m_p+r_p-1\ge s$. There are two cases.

- If $m_p=1$, then $N=r_p$. By Theorem A (or its proof, (3.1)--(3.3)) choose an integer $\beta$ with
  $$
  D_{p^{r_p}}(\beta)\not\equiv0\pmod p.
  \tag{4.6}
  $$
- If $m_p\ge2$, then $N=m_p+r_p-1\ge r_p+1$. Choose the integer $\beta$ produced by the proof of Lemma 4.1 (for this $N$); it satisfies both $L(\beta)\not\equiv0\pmod p$ and
  $$
  v_p\bigl(f_n(\beta+p^N)-f_n(\beta)\bigr)=N-r_p=m_p-1.
  \tag{4.7}
  $$

In both cases fix this $\beta$. For every prime $\ell\ne p$ dividing $Md$ (or just all $\ell\ne p$ with $v_\ell(Md)>0$), put $s_\ell:=v_\ell(d)$, $m_\ell:=v_\ell(M)$ (with $m_\ell=0$ if $\ell\nmid M$ at primes not dividing $M$ but appearing in $d$) and $r_\ell:=\lfloor\log_\ell n\rfloor$ (and $r_\ell:=0$ if $\ell>n$). By the Chinese remainder theorem applied to the pairwise coprime prime powers
$$
p^{N+1},
\qquad
\ell^{\,s_\ell+m_\ell+r_\ell}\quad(\ell\ne p),
\tag{4.8}
$$
there exists a positive integer $h$ satisfying
$$
h\equiv p^N\pmod{p^{N+1}},
\qquad
h\equiv0\pmod{\ell^{\,s_\ell+m_\ell+r_\ell}}
\quad(\ell\ne p).
\tag{4.9}
$$
Set $A:=\beta+h$ and $B:=\beta$.

First, $d\mid h$: at $p$, $v_p(h)=N\ge s=v_p(d)$ since $h\equiv p^N\pmod{p^{N+1}}$; at each $\ell\ne p$, $h$ is divisible by $\ell^{s_\ell+m_\ell+r_\ell}$ and hence by $\ell^{s_\ell}$. Thus $A\equiv B\pmod d$.

Second, we compute the divisibility of $f_n(A)-f_n(B)$. At $p$:
- if $m_p=1$, then $N=r_p$ and $h/p^{r_p}\equiv1\pmod p$ by (4.9). By Lemma 2.3(3) and the Newton expansion (2.3), $f_n(\beta+h)-f_n(\beta)\equiv D_{p^{r_p}}(\beta)\not\equiv0\pmod p$ (the terms with $i\ne p^r$ vanish mod $p$ and the $i=p^r$ term has coefficient $1$). Hence $v_p(f_n(A)-f_n(B))=0=m_p-1$.
- if $m_p\ge2$, then $N\ge r_p+1$ and $h=p^N u$ with $u\equiv1\pmod p$. Lemma 2.3(2) applies to $h$ (with $u_0=1$). In the same way as in Lemma 4.1, the leading terms are exactly $i=mp^r$ and give
  $$
  f_n(\beta+h)-f_n(\beta)\equiv
  p^{N-r_p}\sum_{m=1}^{q}A_m D_{mp^r}(\beta)
  =p^{N-r_p}L(\beta)
  \not\equiv0\pmod{p^{N-r_p+1}}.
  \tag{4.10}
  $$
  Since $N-r_p=m_p-1$, we get $v_p(f_n(A)-f_n(B))=m_p-1$.

At every prime $\ell\ne p$ dividing $M$: by (4.9), $v_\ell(h)\ge s_\ell+m_\ell+r_\ell\ge m_\ell+r_\ell$. Applying the archived upper bound (A3) at the prime $\ell$ to the integers $A=\beta+h$ and $B=\beta$ gives
$$
v_\ell\bigl(f_n(A)-f_n(B)\bigr)
 \ge v_\ell(h)-r_\ell
 \ge m_\ell.
\tag{4.11}
$$
Thus $f_n(A)-f_n(B)$ is divisible by $\ell^{m_\ell}$ for every $\ell\ne p$ dividing $M$, but by the $p$-adic computation above it has $p$-adic valuation $m_p-1<m_p$. Hence
$$
p^{m_p}\nmid f_n(A)-f_n(B),
\qquad\text{so in particular}\qquad
M\nmid f_n(A)-f_n(B).
\tag{4.12}
$$
This contradicts the assumed property (0.8) for $d$, since $A\equiv B\pmod d$. Therefore $v_p(d)\ge m_p+r_p$ for every $p\mid M$, so $\Lambda(M,n)\mid d$. This proves optimality.

---

## 5. Remarks, examples, and scope

### 5.1 Relation to the archived statements

- Theorem A settles the exact optimal $p$-adic Lipschitz exponent for every $n$ and prime $p$; it extends the sharpness of `smy591bsg_m2`, Theorem 3(2) (which was proved only at $n=p^r$) to all $n$. The upper bound is the archived bound (A3); the new content is the lower-bound witness (3.1)--(3.3).
- Theorem B settles the composite-moduli item left open in `smy591bsg_m2`, §5.3. At $M=p^m$ it says that for every $n$ the modulus $p^{m+\lfloor\log_p n\rfloor}$ is optimal; at $n=p^r$ this recovers `smy591bsg_m2`, Theorem 3. At $M$ squarefree/composite the Chinese-remainder product (0.6) is the exact smallest universal modulus.
- The proof uses the archived expansion (1.2), integrality (1.3), upper bound (1.4) and Lucas formula (1.5); no other archive result is needed.

### 5.2 Small examples

- $n=5$, $p=2$: $r=2$, $p^r=4$, and $D_4(\beta)=c(5,4)+c(5,5)\binom{\beta}{1}=8+\beta$. Choosing $\beta=1$ gives $D_4(1)=9$ odd, so $v_2(p_5(5)-p_1(5))=0$ while $v_2(5-1)=2$. Thus the Lipschitz constant is exactly $4$.
- $n=6$, $p=3$: $r=1$, $p^r=3$, and $D_3(\beta)=59+36\binom{\beta}{1}+10\binom{\beta}{2}+\binom{\beta}{3}\equiv 2+\binom{\beta}{1}+\binom{\beta}{2}+\binom{\beta}{3}\pmod3$; at $\beta=0$ this is $2\not\equiv0$, so $p_3(6)-p_0(6)=p_3(6)$ is a $3$-adic unit while $3$ divides $3-0$.
- For $M=6=2\cdot3$ and $n=1$: $\lfloor\log_2 1\rfloor=\lfloor\log_3 1\rfloor=0$, so $\Lambda(6,1)=2^1 3^1=6$. Indeed $p_A(1)=A$, so $p_A(1)\pmod 6$ depends exactly on $A\bmod6$. These examples are included in the deterministic checks.

### 5.3 Scope, limitations, and what is not claimed

This note proves only Theorems A and B (with their lemmas). In particular:

- No Dwork-type congruence family modulo $p^m$ expressing $p_{\alpha+p^N}(n)$ in terms of Frobenius shifts is claimed; Theorem B is a sharp **dependence/continuity** modulus, not a Frobenius formula.
- No statement about zeros of $p_\alpha(n)$ in $\alpha$ (real, complex or $p$-adic), about asymptotics in $n$, about denominators for rational $\alpha$, or about complex $\alpha$ is proved here. Those are separate items in the archived reports and are not affected.
- We state Theorem B for integer $A,B$ (for which $p_A(n)\in\mathbb Z$); we do not assert a composite-modulus version for arbitrary rational parameters with denominators not coprime to $M$ (the prime-by-prime $p$-adic version (A3) remains available separately).
- The theorems identify the optimal uniform constants/moduli; they do not classify all pairs $(A,B)$ attaining equality in (0.4)/(0.3), nor the exact value of the pointwise Lipschitz exponent at a given base $\beta$.
- No literature-priority claim is made, and no file under `results/` was modified.

---

## 6. Deterministic verification

`verify.py` uses only Python exact integer and `fractions.Fraction` arithmetic; there is no randomness, no floating point, and no external data. It

1. reconstructs the archived integers $c(n,k)$ from the defining product recurrence for $n\le30$, checks positivity, $c(n,n)=1$, $c(n,1)=$ the partition number, and the displayed table of `smy57ytle_m2` for $n\le6$;
2. checks the Newton finite-difference identity (2.3) exactly for many integer parameters and checks the archived upper bound (1.4) on many pairs;
3. for every prime $p\in\{2,3,5,7,11\}$ and $1\le n\le25$ locates the witness $\beta$ of Theorem A in the finite range $0\le\beta\le n-p^r$, verifies $D_{p^r}(\beta)\not\equiv0\pmod p$, computes exact integers $p_{\beta+p^r}(n)-p_\beta(n)$ and verifies it is not divisible by $p$ while $v_p((\beta+p^r)-\beta)=r$;
4. checks Lemma 4.1 and the higher-power sharpness (4.7) for many $p,n,m\ge2$;
5. checks the congruence (0.7) for many composite moduli $M$ and $n$, and constructs CRT violation pairs proving that $\Lambda(M,n)/p$ (and several nonmultiples of $\Lambda(M,n)$) do not satisfy (0.8).

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.
