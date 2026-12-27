# Arithmetic, zeros, and varying-$\alpha$ asymptotics of the fractional partition polynomials $p_\alpha(n)$

**Summary.** Let $P_\alpha(q)=(q;q)_\infty^{-\alpha}=\sum_{n\ge0}p_\alpha(n)q^n$ be the generalized Euler product of the two previous volumes. We prove four groups of statements about the polynomials $p_\alpha(n)$ left open in the volume--II follow-up (open question 6 of the swarm brief):

1. **Arithmetic.** $n!p_\alpha(n)$ is a monic polynomial in $\mathbb Z_{>0}[\alpha]$, with an explicit positive set--partition expansion. For rational $\alpha=a/b$ in lowest terms this gives the exact denominator valuations at every prime dividing $b$, as well as congruences modulo $b$ and $b^2$. For integer $\alpha$ we prove a Frobenius congruence modulo every prime $\ell$.
2. **Zeros.** Every rational zero of $p_\alpha(n)$ is a non-positive integer. The integer $-1$ is a zero exactly when $n$ is not a generalized pentagonal number (Euler); $-3$ is a zero exactly when $n$ is not triangular (Jacobi). The polynomial $p_\alpha(10)$ is **not** real-rooted: its exact discriminant is negative (and a Sturm count shows it has exactly one non-real conjugate pair).
3. **Varying $\alpha=\alpha(n)>0$.** The complete asymptotic expansion of volume--II Theorem 1.1 extends uniformly to sequences $n^{-1+\delta}\le \alpha_n\le n^{1/3-\varepsilon}$ for any fixed $\delta,\varepsilon>0$. Conversely, if $\alpha_n n(\log n)^{4/3}\to0$, then $p_{\alpha_n}(n)/L_{\alpha_n}(n)\to0$, where $L_\alpha(n)=C_\alpha n^{-(\alpha+3)/4}e^{2X}$ is the leading term of (0.2); hence the asymptotic genuinely fails near $\alpha_n\sim 1/n$.
4. **Obstruction outside $\operatorname{Re}\alpha>0$.** The leading asymptotic cannot be extended to $\alpha=-1$ or $\alpha=-3$: along generalized pentagonal (respectively triangular) indices the ratio to $L_\alpha(n)$ diverges.

All numerical claims are reproduced deterministically in `verify.py`, whose output ends in `ALL CHECKS PASSED`. No archived theorem is presented as new; the fixed-$\alpha$ expansion and its coefficients $b_j(\alpha)$ are quoted from volume II `swarm_smy4wuytj_m5`.

---

## 0. Setting and imported facts

For $\alpha\in\mathbb C$ and $|q|<1$ put
\[
 B(q):=-\sum_{m\ge1}\operatorname{Log}(1-q^m)
      =\sum_{m\ge1}\frac{\sigma_1(m)}m q^m,\qquad
 \sigma_1(m)=\sum_{d\mid m}d,
\]
and $P_\alpha(q)=\exp(\alpha B(q))=(q;q)_\infty^{-\alpha}=\sum_{n\ge0}p_\alpha(n)q^n$. Then $p_\alpha(n)$ is a polynomial in $\alpha$, $p_\alpha(0)=1$, and (volume I, Theorem 4.1)
\[
 p_\alpha(n)=\frac{\alpha}{n}\sum_{k=1}^n\sigma_1(k)p_\alpha(n-k),\qquad
 [\alpha^n]p_\alpha(n)=\frac1{n!},\qquad
 [\alpha]p_\alpha(n)=\frac{\sigma_1(n)}n. \tag{0.1}
\]
We write $\Pi_n$ for the set of set partitions of $\{1,\dots,n\}$ and $|B|$ for block sizes.

**Imported classical facts.** We use only:
- (I1) Euler's pentagonal theorem $(q;q)_\infty=\sum_{k\in\mathbb Z}(-1)^k q^{k(3k-1)/2}$ (already used in volume I and standard; see Andrews [A]).
- (I2) Jacobi's identity $(q;q)_\infty^3=\sum_{m\ge0}(-1)^m(2m+1)q^{m(m+1)/2}$ (Jacobi triple product; [A], [J]).
- (I3) Sturm's theorem and the discriminant sign rule for real polynomials with positive leading coefficient: for a squarefree real polynomial, $\operatorname{disc}(P)$ has sign $(-1)^r$ where $r$ is the number of non-real conjugate pairs.
- (I4) The formal Frobenius congruence: if $f(q)\in\mathbb Z[[q]]$ then $f(q)^\ell\equiv f(q^\ell)\pmod\ell$ in $\mathbb F_\ell[[q]]$ for every prime $\ell$.
- (I5) The archived volume--II Theorem 1.1 and its definitions: for $\alpha>0$ fixed and $R\ge1$,
\[
 p_\alpha(n)=C_\alpha n^{-(\alpha+3)/4}e^{2X}
 \left(\sum_{j=0}^{R-1}b_j(\alpha)X^{-j}+O_{\alpha,R}(X^{-R})\right),
 \qquad X=\pi\sqrt{\frac{\alpha n}{6}},
 \tag{0.2}
\]
with $C_\alpha=\alpha^{(\alpha+1)/4}/(2^{\alpha/2+1}6^{(\alpha+1)/4})$ and $b_j$ defined by (1.4)--(1.6) of that report:
\[
 c=\frac{\alpha\pi^2}{6},\qquad
 q_m(y)=i^{m+2}y^{m+2}-\frac{\alpha i^m}{2m}y^m
        +\mathbf 1_{\{m=3\}}\frac{i\alpha c}{24}y\quad(m\ge1),
\tag{0.3}
\]
\[
 \exp\!\Big(\sum_{m\ge1}q_m(y)\varepsilon^m-\frac{\alpha c}{24}\varepsilon^2\Big)
   =\sum_{n\ge0}R_n(y)\varepsilon^n,\qquad
 b_j(\alpha)=\frac1{\sqrt\pi}\int_{-\infty}^{\infty}e^{-y^2}R_{2j}(y)\,dy.
\tag{0.4}
\]
In particular $b_0=1$ and
\[
 b_1(\alpha)=-\frac{(\alpha+1)(\alpha+3)}{16}-\frac{\alpha^2\pi^2}{144}.
\tag{0.5}
\]
- (I6) Elementary analysis: $\sigma_1(m)/m=\sum_{d\mid m}1/d\le 1+\log m$; $\sum_{j\ge0}z^j/(j!)^2\le e^{2\sqrt z}$ for $z\ge0$ (the diagonal terms of $e^{\sqrt z}e^{\sqrt z}$).

Customary convergence and product facts for $(q;q)_\infty$ are as in the previous volumes.

---

## 1. Arithmetic of $p_\alpha(n)$

### Theorem 1.1 (set--partition representation and integrality)

For every $n\ge1$,
\[
 n!\,p_\alpha(n)=F_n(\alpha):=\sum_{\pi\in\Pi_n}\alpha^{|\pi|}
       \prod_{B\in\pi} (|B|-1)!\,\sigma_1(|B|).
\tag{1.1}
\]
Consequently $F_n\in\mathbb Z_{>0}[\alpha]$ is monic of degree $n$, has zero constant term, and all its non-zero coefficients are positive integers. Moreover, for every integer $m\in\mathbb Z$, $n!\mid F_n(m)$ and $p_m(n)\in\mathbb Z$.

#### Proof

Write $b_m:=\sigma_1(m)/m$ so that $B(q)=\sum_{m\ge1}b_mq^m$. From $P_\alpha=\exp(\alpha B)$,
\[
 n!\,p_\alpha(n)
 =n!\sum_{k=1}^n\frac{\alpha^k}{k!}[q^n]B(q)^k
 =\sum_{k=1}^n \frac{\alpha^k n!}{k!}
   \sum_{\substack{m_1+\cdots+m_k=n\\m_i\ge1}}
      \prod_{i=1}^k b_{m_i}.
\tag{1.2}
\]
For fixed block sizes $m_1,\dots,m_k$ having multiplicities $r_s$ of size $s$, the number of ordered compositions is $k!/\prod_s r_s!$, while the number of set partitions with those block sizes is $n!/(\prod_i m_i!\prod_s r_s!)$. Since $m!\,b_m=(m-1)!\sigma_1(m)\in\mathbb Z_{>0}$, summing over set partitions gives
\[
 \sum_{\pi\in\Pi_n,\ |\pi|=k}\prod_{B\in\pi}m_B!\,b_{m_B}
   =\frac{n!}{k!}\sum_{m_1+\cdots+m_k=n}\prod_{i=1}^k b_{m_i}.
\]
Summing over $k$ yields (1.1). The unique partition into $n$ singletons contributes $\alpha^n$ with weight $\prod_{i=1}^n(0!\,\sigma_1(1))=1$, so $F_n$ is monic; every term has positive integer coefficient. The constant term is zero because $k\ge1$.

Finally, for integer $m$, $P_m(q)=\prod_{k\ge1}(1-q^k)^{-m}$ for $m>0$ has integer coefficients by the negative binomial series, and $P_{-m}(q)=\prod_{k\ge1}(1-q^k)^m$ for $m>0$ has integer coefficients because only finitely many factors contribute to $q^n$. Together with $P_0=1$ this gives $p_m(n)\in\mathbb Z$ for all $m\in\mathbb Z$; since $F_n(m)=n!p_m(n)$, the divisibility follows. ∎

### Corollary 1.2 (denominators and valuations for rational $\alpha$)

Let $\alpha=a/b$ with $a\in\mathbb Z$, $b\ge1$, $\gcd(a,b)=1$. For every $n\ge1$:
\[
 b^n n!\,p_{a/b}(n)=\sum_{\pi\in\Pi_n}a^{|\pi|}b^{n-|\pi|}
          \prod_{B\in\pi}(|B|-1)!\,\sigma_1(|B|)\in\mathbb Z,
\tag{1.3}
\]
and the right-hand side is positive when $a>0$ (it is zero when $a=0$, which forces $b=1$).
\[
 b^n n!\,p_{a/b}(n)\equiv a^n\pmod b,
\qquad
 b^n n!\,p_{a/b}(n)\equiv a^n+3\binom n2 a^{n-1}b\pmod{b^2}.
\tag{1.4}
\]
If a prime $\ell\mid b$, then
\[
 v_\ell\!\left(p_{a/b}(n)\right)
   =-n\,v_\ell(b)-v_\ell(n!).
\tag{1.5}
\]
If $\ell>n$ and $\ell\nmid b$, then $v_\ell(p_{a/b}(n))\ge0$.

#### Proof

Equation (1.3) is (1.1) evaluated at $\alpha=a/b$ and multiplied by $b^n$. Modulo $b$ only the term $|\pi|=n$ survives, which is the all-singleton partition and contributes $a^n$; this proves the first congruence. Modulo $b^2$, only $|\pi|=n$ and $|\pi|=n-1$ survive. A partition into $n-1$ blocks has one block of size $2$ and $n-2$ singletons; its weight is $\binom n2\cdot 1!\,\sigma_1(2)=3\binom n2$, giving the second congruence. Since $\gcd(a,b)=1$, the right side of the first congruence is not divisible by any prime $\ell\mid b$; hence the numerator in (1.3) has $\ell$-adic valuation $0$. Dividing by $b^n n!$ gives (1.5). The last assertion follows from (1.1): the denominator of $p_{a/b}(n)=F_n(a/b)/n!$ divides $b^n n!$, and $\ell\nmid b$, $\ell>n$ imply $\ell\nmid b^n n!$. ∎

### Corollary 1.3 (Frobenius congruences for integer $\alpha$)

Let $\ell$ be prime and $m\in\mathbb Z$. For every $n\ge1$,
\[
 p_{m+\ell}(n)\equiv
   \sum_{j=0}^{\lfloor n/\ell\rfloor}p_m(n-\ell j)\,p_1(j)
   \pmod\ell.
\tag{1.6}
\]
In particular, if $1\le n<\ell$,
\[
 p_{m+\ell}(n)\equiv p_m(n)\pmod\ell.
\tag{1.7}
\]
Here $p_1(j)=p(j)$ is the ordinary partition function.

#### Proof

Put $f(q)=(q;q)_\infty^{-1}=\sum_{j\ge0}p(j)q^j\in\mathbb Z[[q]]$. For every integer $m$, $P_m(q)=f(q)^m\in\mathbb Z[[q]]$ (for negative $m$, $f(q)^{-1}=(q;q)_\infty\in\mathbb Z[[q]]$). By (I4), $f(q)^\ell\equiv f(q^\ell)$, hence
\[
 P_{m+\ell}(q)=f(q)^m f(q)^\ell
 \equiv f(q)^m\sum_{j\ge0}p(j)q^{\ell j}\pmod\ell.
\]
Comparing coefficients of $q^n$ gives (1.6); for $n<\ell$ only $j=0$ occurs and gives (1.7). ∎

---

## 2. Zeros of $p_\alpha(n)$

### Theorem 2.1 (rational zeros)

For $n\ge1$:
1. $0$ is a simple zero of $p_\alpha(n)$.
2. $p_\alpha(n)$ has no positive real zero.
3. Every rational zero of $p_\alpha(n)$ is a non-positive integer. If $-m$ (with $m\in\mathbb Z_{>0}$) is a zero, then
\[
 m\mid (n-1)!\,\sigma_1(n).
\tag{2.1}
\]
4. $-1$ is a zero of $p_\alpha(n)$ if and only if $n$ is not a generalized pentagonal number, i.e. $n\notin\{j(3j\pm1)/2:j\ge1\}$.
5. $-3$ is a zero of $p_\alpha(n)$ if and only if $n$ is not a positive triangular number, i.e. $n\notin\{j(j+1)/2:j\ge1\}$.

#### Proof

(1) follows from $F_n(\alpha)=\alpha G_n(\alpha)$, $G_n(0)=(n-1)!\sigma_1(n)>0$. (2) follows from (1.1): for $\alpha>0$ every term is positive. (3) Since $F_n=n!p_\alpha(n)$ is monic with integer coefficients, every rational root is an integer (rational root theorem applied to the monic polynomial $F_n$). Since $F_n(0)=0$, write $F_n(\alpha)=\alpha G_n(\alpha)$; then $G_n$ is monic of degree $n-1$ with integer coefficients and constant term $(n-1)!\sigma_1(n)$, so an integer root $-m$ of $G_n$ divides that constant term, giving (2.1). For (4), (I1) gives $p_{-1}(n)=[q^n](q;q)_\infty=(-1)^j$ when $n=j(3j-1)/2$ ($j\in\mathbb Z\setminus\{0\}$) and $0$ otherwise; this is precisely the assertion. For (5), (I2) gives $p_{-3}(n)=[q^n](q;q)_\infty^3=(-1)^m(2m+1)$ when $n=m(m+1)/2$ ($m\ge0$) and $0$ otherwise. ∎

### Theorem 2.2 (non-real zeros)

The polynomial $p_\alpha(10)$ has at least one pair of non-real conjugate zeros. In fact it has exactly eight real zeros and one non-real pair, and its exact discriminant is
\[
 \operatorname{disc}\!\left(F_{10}\right)
 = -6583165038521807067735546045007746970764128855260097006317892874908938958536704000000000000<0.
\tag{2.2}
\]
The non-real zeros are approximately $-5.4620480347\pm0.7080884388\,i$.

#### Proof

$F_{10}(\alpha)=10!p_\alpha(10)$ equals
\[
 \alpha(\alpha+1)\bigl(\alpha^8+134\alpha^7+6496\alpha^6+147854\alpha^5
 +1709659\alpha^4+10035116\alpha^3+28014804\alpha^2+29758896\alpha+6531840\bigr).
\tag{2.3}
\]
The discriminant in (2.2) is a nonzero integer; its sign is negative. Since $F_{10}$ is squarefree (discriminant nonzero), (I3) implies that the number of non-real conjugate pairs is odd, hence at least one. A Sturm count (reproduced exactly in `verify.py`) gives eight real roots for the degree-ten polynomial, so there is exactly one pair. The approximate values follow by deterministic Newton iteration from fixed starting points and are checked in `verify.py`. ∎

For completeness, the exact integer zeros of $p_\alpha(n)$ for $1\le n\le12$ (obtained from the exact factorization of $F_n$) are:

\[
\begin{array}{c|l}
 n & \text{integer zeros }\alpha\le0\\ \hline
1&0\\
2&-3,\ 0\\
3&-8,\ -1,\ 0\\
4&-14,\ -3,\ -1,\ 0\\
5&-6,\ -3,\ 0\\
6&-10,\ -1,\ 0\\
7&-8,\ -3,\ -2,\ 0\\
8&-6,\ -3,\ -1,\ 0\\
9&-26,\ -14,\ -4,\ -3,\ -1,\ 0\\
10&-1,\ 0\\
11&-8,\ -3,\ -2,\ -1,\ 0\\
12&-3,\ -2,\ 0
\end{array}
\tag{2.4}
\]

The entries $-1$ and $-3$ follow the criteria of Theorem 2.1; the remaining rows are finite exact checks.

---

## 3. Varying $\alpha=\alpha(n)>0$

Throughout this section $\alpha=\alpha_n>0$ may depend on $n$. Put
\[
 X=\pi\sqrt{\frac{\alpha n}{6}},\qquad c=\frac{\alpha\pi^2}{6},\qquad
 t=\frac cX=\pi\sqrt{\frac{\alpha}{6n}},\qquad
 \varepsilon=X^{-1/2}.
\tag{3.1}
\]
The numbers $C_\alpha$ and $b_j(\alpha)$ are as in (0.2)--(0.4).

### Theorem 3.1 (uniform complete asymptotic expansion)

Fix $0<\delta<1$, $0<\varepsilon_0<1/3$ and $R\ge1$. There exist constants $K=K(R,\delta,\varepsilon_0)$ and $C=C(R,\delta,\varepsilon_0)$ such that, uniformly for all $n$ and all $\alpha=\alpha_n$ satisfying
\[
 n^{-1+\delta}\le \alpha_n\le n^{1/3-\varepsilon_0},
\tag{3.2}
\]
one has $X\to\infty$ and
\[
 p_{\alpha}(n)=C_\alpha n^{-(\alpha+3)/4}e^{2X}
 \left(\sum_{j=0}^{R-1}b_j(\alpha)X^{-j}
       +O_{R,\delta,\varepsilon_0}\!\big((1+\alpha)^{2R}X^{-R}\big)\right),
\tag{3.3}
\]
where the implied constant is $C$. Since $b_j(\alpha)$ has $\alpha$-degree at most $2j$, we have $b_j(\alpha)X^{-j}\to0$ uniformly in (3.2), and the remainder also tends to $0$ for every fixed $R$. Hence the leading asymptotic (0.2) holds uniformly in the range (3.2).

#### Proof

We follow the circle-method structure of volume II but keep every estimate uniform. Write $\alpha$ for $\alpha_n$ and set
\[
 K=K(R,\delta,\varepsilon_0)>
   \frac{6R}{\pi^2}+\frac{R+3}{c_*}+\frac{2(1-\delta)}{c_*\delta}
\tag{3.4}
\]
with $c_*>0$ the absolute constant of the archived minor-arc estimate below,
\[
 A:=\sqrt{\frac{K\log X}{\alpha}},\qquad \theta_0:=A t^{3/2}.
\tag{3.5}
\]
(Note that $A$ need not be $\ge1$; only $A\sqrt t\to0$ is required.) Then
\[
 cA^2=\frac{\pi^2K}{6}\log X,\qquad
 y_0:=A\sqrt c=\sqrt{\frac{\pi^2K}{6}\log X},\qquad
 A\sqrt t=\frac{y_0}{\sqrt X}=O\!\left(\frac{\sqrt{\log X}}{\sqrt X}\right)\to0.
\tag{3.6}
\]
Indeed $X=\pi\sqrt{\alpha n/6}\ge c_\delta n^{\delta/2}\to\infty$ by the lower bound in (3.2). Also
\[
 t\le C n^{-1/3-\varepsilon_0/2}\to0,\qquad
 \frac1\alpha\le n^{1-\delta}\le C' X^{2(1-\delta)/\delta}.
\tag{3.7}
\]
Choose $t=t_n$ in Cauchy's coefficient integral as in volume II:
\[
 p_\alpha(n)=\frac1{2\pi}\int_{-\pi}^{\pi}P_\alpha(e^{-z})e^{nz}\,d\theta,
 \qquad z=t-i\theta.
\tag{3.8}
\]
Split the integral at $|\theta|=\theta_0$ into $I_{\rm maj}+I_{\rm min}$.

**Minor arc.** We use the two elementary estimates of volume II, Lemmas 2.2--2.3: for $0<t\le1/8$, $N=\lfloor1/(2t)\rfloor$,
\[
 \log\frac{P_\alpha(e^{-t})}{|P_\alpha(e^{-t+i\theta})|}
 \ge \frac{\alpha}{4}\sum_{m=1}^{N}\sin^2\frac{m\theta}{2}
 \ge c_*\alpha A^2
 \quad\text{for }|\theta|\ge\theta_0,
\tag{3.9}
\]
uniformly in $\alpha>0$; the proof uses only
$|1-r^me^{im\theta}|^2\ge(1-r^m)^2$ and the lower bound for the cosine sum, both uniform. Since $|e^{nz}|=e^{nt}=e^{X}$ and, by the archived modular product formula (volume--II (2.5)) rewritten for varying $\alpha$,
\[
 P_\alpha(e^{-t})=\left(\frac{t}{2\pi}\right)^{\alpha/2}
   e^{c/t-\alpha t/24}\bigl(1+O(\alpha e^{-4\pi^2/t})\bigr),
\tag{3.10}
\]
we get (absorbing the harmless factors $e^{-\alpha t/24}\le1$ and $(2\pi)^{-\alpha/2}$ in the main prefactor comparison)
\[
 |I_{\rm min}|\le C t^{\alpha/2}e^{2X}X^{-c_*K}.
\tag{3.11}
\]
Here we used $e^{-c_*\alpha A^2}=e^{-c_*K\log X}=X^{-c_*K}$. Comparing with the main size from (3.14) below, namely
$t^{\alpha/2+1}e^{2X}X^{-1/2}$ (up to a constant depending only on $\alpha$ through $(2\pi)^{-\alpha/2}$ which cancels exactly), gives
\[
 \frac{|I_{\rm min}|}{\text{main size}}
   \ll t^{-1}X^{1/2}X^{-c_*K}
   \ll X^{3/2-c_*K}\alpha^{-1}
   \ll X^{3/2+2(1-\delta)/\delta-c_*K}
   =o(X^{-R-1})
\tag{3.12}
\]
by the choice (3.4) of $K$ and (3.7). Constants are uniform in $\alpha$ in (3.2).

**Major arc: product replacement.** For $|\theta|\le\theta_0$ we have $|\theta|/t\le A\sqrt t\to0$, so $z=t(1-is)$ with $s=\theta/t$ and $\operatorname{Re}(1/z)\ge (1-\eta)/t$ for a fixed small $\eta>0$. Hence
\[
 F_\alpha(z):=\prod_{m\ge1}\left(1-e^{-4\pi^2m/z}\right)^{-\alpha}
 =1+O\!\left(\alpha e^{-c_1/t}\right)
\tag{3.13}
\]
uniformly: for $0<\alpha\le1$, use $|F_\alpha-1|\le 2\alpha\sum_m e^{-4\pi^2m\operatorname{Re}(1/z)}$; for $\alpha>1$, write $\alpha\le n^{1/3-\varepsilon_0}$ and note
$e^{-c_1/t}=e^{-c_1'\sqrt{n/\alpha}}$ beats powers of $\alpha$ and $n$ because $1/t\ge c n^{1/3+\varepsilon_0/2}\gg\log n$ on (3.2). (Alternatively, use $|(1-w)^{-\alpha}|\le (1-|w|)^{-\alpha}$ and $\log(1+u)\le u$ for small $u$.) Therefore, with the archived modular formula
$P_\alpha(e^{-z})=(z/2\pi)^{\alpha/2}e^{c/z-\alpha z/24}F_\alpha(z)$,
\[
 I_{\rm maj}=J(t,\theta_0)+O\!\left(e^{-c_1'/t}\,t^{\alpha/2}e^{2X}\right),
\tag{3.13a}
\]
and the error is $o(X^{-R})$ times the main size (again by $1/t\gg\log n$).

**Major arc: uniform Laplace expansion.** Put $s=\varepsilon y$, $y_0=A\sqrt c$ as in (3.6). As in volume--II Lemma 2.6, the substitution $z=t(1-is)$, $d\theta=t\varepsilon\,dy$ gives exactly
\[
 J(t,\theta_0)=\left(\frac{t}{2\pi}\right)^{\alpha/2+1}
 e^{2X}\varepsilon\int_{-y_0}^{y_0}e^{-y^2}
 \exp\!\Big(\sum_{m\ge1}q_m(y)\varepsilon^m-\frac{\alpha c}{24}\varepsilon^2\Big)\,dy,
\tag{3.14}
\]
with $q_m$ from (0.3). We need a uniform bound for the exponent
\[
 Q_\alpha(\varepsilon y)
 :=\frac{\alpha}{2}\operatorname{Log}(1-is)
   +X\Big(\frac1{1-is}+1-is-2+s^2\Big)
   -\frac{\alpha c}{24}\varepsilon^2+\frac{i\alpha t}{24}s,
 \qquad s=\varepsilon y.
\tag{3.15}
\]
(Equation (3.15) is just the difference between the exponent in (3.14) after extracting $e^{2X}e^{-y^2}$ and the explicit linear terms; the identity is algebraic.) For $|y|\le y_0$ we have
\[
 |s|\le s_0:=\varepsilon y_0=\frac{y_0}{\sqrt X}
      =O\!\left(\frac{\sqrt{\log X}}{\sqrt X}\right)\to0.
\tag{3.16}
\]
Using the bounds (3.2), (3.6) and $X=\pi\sqrt{\alpha n/6}$:
\[
 \alpha s_0=O\!\left(\alpha^{3/4}n^{-1/4}\sqrt{\log X}\right)
        =O\!\left(n^{-3\varepsilon_0/4}\sqrt{\log X}\right)\to0,
\tag{3.17}
\]
\[
 \alpha t=O\!\left(\alpha^{3/2}n^{-1/2}\right)
        =O\!\left(n^{-3\varepsilon_0/2}\right)\to0,
\qquad
 X s_0^3=O\!\left(\frac{(\log X)^{3/2}}{\sqrt X}\right)\to0.
\tag{3.18}
\]
Also $\alpha s_0^m$ for all $m$ and $X s_0^m$ are summable geometrically; hence
\[
 \sup_{|y|\le y_0}|Q_\alpha(\varepsilon y)|=o(1)
\tag{3.19}
\]
uniformly in (3.2). Moreover, all terms of the formal expansion in powers of $\varepsilon$ have the form $q_m(y)\varepsilon^m$ with $\deg_y q_m\le m+2$ and $\alpha$-degree at most $2$. Truncating the two convergent series in (3.15) at order $L$ leaves a tail bounded uniformly by a constant times
\[
 X s_0^{L+1}+\alpha s_0^{L+1}+\alpha t(1+s_0),
\]
because $|s|\le s_0$; this tends to $0$ and is $O(X^{-R-1})$ for $L=L(R,\delta,\varepsilon_0)$ large (use $X s_0^{L+1}=X^{1-(L+1)/2}y_0^{L+1}$, $y_0^2=O(\log X)$, $\alpha\le n^{1/3-{\varepsilon_0}}$, $s_0\le y_0 n^{-\delta/4}$ (since $X\ge c_\delta n^{\delta/2}$), and $X^{-1/2}\log X\to0$). Since $|Q_\alpha|\le\rho<1$ uniformly, the difference between $\exp(Q_\alpha)$ and its exponential truncated at order $L$ is bounded by $C$ times the same tail. Therefore
\[
 \int_{-y_0}^{y_0}e^{-y^2}e^{Q_\alpha(\varepsilon y)}\,dy
 =\sqrt\pi\left(\sum_{j=0}^{R-1}b_j(\alpha)\varepsilon^{2j}
      +O\!\big((1+\alpha)^{2R}X^{-R}\big)\right)
\tag{3.20}
\]
uniformly: the odd $R_{2j+1}$ are odd and integrate to zero; the polynomial $R_n(y)$ has $y$-degree at most $3n$ and $\alpha$-degree at most $n$, so with $s_0=\varepsilon y_0$ the tail of the exponential series after order $2R$ (or after a larger even order $N=N(R)$ chosen to absorb constants) is bounded by a constant times $((1+\alpha)(\log X)^{3/2}/\sqrt X)^{N}$, which is $O((1+\alpha)^{2R}X^{-R})$; and the Gaussian tail beyond $y_0$ is at most $\int_{|y|>y_0}e^{-y^2}\,dy\le 2e^{-y_0^2}=2X^{-\pi^2K/6}=O(X^{-R-1})$ by (3.4). Substituting (3.20) into (3.14) and using
\[
 \left(\frac{t}{2\pi}\right)^{\alpha/2+1}\varepsilon\sqrt\pi
 =\frac{c^{\alpha/2+1}\sqrt\pi}{(2\pi)^{\alpha/2+1}}X^{-(\alpha+3)/2}
\tag{3.21}
\]
gives (3.3); the algebra converting $X^{-(\alpha+3)/2}$ to $n^{-(\alpha+3)/4}$ is identical to volume II and uses only $X^2=\alpha\pi^2n/6$. Finally, $b_j(\alpha)$ is a polynomial of $\alpha$-degree at most $2j$ (each factor $q_m$ contributes at most two powers of $\alpha$). For $\alpha\ge1$ this gives
\[
 b_j(\alpha)X^{-j}=O\!\left(\frac{\alpha^{2j}}{(\alpha n)^{j/2}}\right)
 =O\!\left(\left(\frac{\alpha^3}{n}\right)^{j/2}\right)
 \le O(n^{-3\varepsilon_0 j/2}),
\tag{3.22}
\]
while for $0<\alpha\le1$ it gives $O(X^{-j})=o(1)$; similarly the remainder in (3.3) tends to $0$ uniformly.
The proof is complete. ∎

### Theorem 3.2 (sharp failure for small varying $\alpha$)

Let $\alpha=\alpha_n>0$ satisfy
\[
 \alpha_n n(\log n)^{4/3}\to0\qquad(n\to\infty).
\tag{3.23}
\]
Then, with $L_\alpha(n):=C_\alpha n^{-(\alpha+3)/4}e^{\pi\sqrt{2\alpha n/3}}$,
\[
 \frac{p_{\alpha_n}(n)}{L_{\alpha_n}(n)}\longrightarrow0.
\tag{3.24}
\]
In particular (3.24) holds for $\alpha_n=n^{-2}$, and the leading asymptotic (0.2) cannot hold for all positive sequences $\alpha_n\to0$.

#### Proof

Let $L:=1+\log n$ and $z:=\alpha_n nL$. For $1\le m\le n$,
\[
 \sigma_1(m)/m=\sum_{d\mid m}\frac1d\le\sum_{d=1}^{m}\frac1d\le L.
\tag{3.25}
\]
Hence for $k\ge1$,
\[
 [q^n]B(q)^k\le L^k\,\#\{(m_1,\dots,m_k)\in\mathbb Z_{\ge1}^k:m_1+\cdots+m_k=n\}
 \le L^k\binom{n-1}{k-1}\le\frac{L^k n^{k-1}}{(k-1)!}.
\tag{3.26}
\]
Because all coefficients of $B(q)^k$ are positive and $\alpha_n>0$,
\[
 p_{\alpha_n}(n)=\sum_{k=1}^n\frac{\alpha_n^k}{k!}[q^n]B^k
 \le\frac1n\sum_{k\ge1}\frac{z^k}{k!(k-1)!}
 \le \frac1n\sum_{k\ge1}\frac{z^{k-1}z}{(k-1)!^2}
 =\frac zn\sum_{j\ge0}\frac{z^j}{(j!)^2}
 \le \alpha_n L\,e^{2\sqrt z}.
\tag{3.27}
\]
(We used $k!\ge(k-1)!$ and (I6).) By (3.23), $z\to0$ and
\[
 (\alpha_n n)^{3/4}L=\bigl(\alpha_n nL^{4/3}\bigr)^{3/4}\to0.
\tag{3.28}
\]
As $\alpha_n\to0$, the elementary limits
\[
 C_{\alpha_n}\sim\frac{\alpha_n^{1/4}}{2\cdot6^{1/4}},\qquad
 n^{-\alpha_n/4}\to1,\qquad e^{\pi\sqrt{2\alpha_n n/3}}\to1
\tag{3.29}
\]
hold because $\alpha_n n\to0$ implies $\alpha_n\log n\to0$. Thus there are constants $c,C>0$ such that
$L_{\alpha_n}(n)\asymp \alpha_n^{1/4}n^{-3/4}$ for all large $n$. Combining this with (3.27),
\[
 \frac{p_{\alpha_n}(n)}{L_{\alpha_n}(n)}
 \le C'(\alpha_n n)^{3/4}L\,e^{2\sqrt z}
 =C'\bigl(\alpha_n n(\log n)^{4/3}\bigr)^{3/4}e^{2\sqrt z}\to0.
\tag{3.30}
\]
This proves (3.24). ∎

---

## 4. Failure of the asymptotic outside $\operatorname{Re}\alpha>0$

Write $L_\alpha(n)=C_\alpha n^{-(\alpha+3)/4}e^{\pi\sqrt{2\alpha n/3}}$ with the principal branches (for $\alpha=-1,-3$ the powers are unambiguous as specified below).

### Theorem 4.1

1. For $\alpha=-1$: along every generalized pentagonal number $n=j(3j\pm1)/2$ ($j\ge1$),
\[
 p_{-1}(n)=(-1)^j,\qquad |L_{-1}(n)|=\frac{1}{\sqrt2}\,n^{-1/2}.
\tag{4.1}
\]
Hence $|p_{-1}(n)/L_{-1}(n)|=\sqrt{2n}\to\infty$. Thus the leading asymptotic (0.2) does not extend to $\alpha=-1$.
2. For $\alpha=-3$: along every triangular number $n=m(m+1)/2$ ($m\ge1$),
\[
 p_{-3}(n)=(-1)^m(2m+1),\qquad |L_{-3}(n)|=2.
\tag{4.2}
\]
Hence $|p_{-3}(n)/L_{-3}(n)|=(2m+1)/2\to\infty$. Thus the leading asymptotic (0.2) does not extend to $\alpha=-3$.

#### Proof

The values of $p_{-1}(n)$ and $p_{-3}(n)$ are (I1) and (I2). For $\alpha=-1$,
$C_{-1}=1/\sqrt2$ because $(-1)^{(\alpha+1)/4}=(-1)^0=1$, $n^{-(\alpha+3)/4}=n^{-1/2}$ and $|e^{\pi\sqrt{2\alpha n/3}}|=1$. For $\alpha=-3$,
$|C_{-3}|=3^{-1/2}\cdot\sqrt2\cdot\sqrt6=2$, $n^{-(\alpha+3)/4}=n^0=1$, and again the exponential has modulus $1$. ∎

Together with Theorem 3.1 this shows that any extension of the leading asymptotic (0.2) beyond $\operatorname{Re}\alpha>0$ must fail at the negative integers $-1$ and $-3$; the obstruction is the sparse Euler/Jacobi support of $(q;q)_\infty$ and $(q;q)_\infty^3$, not a failure of a proof technique. For non-integer $\alpha$ in $\operatorname{Re}\alpha<0$ we do not claim a general no-go theorem here (see §6).

---

## 5. Numerical verification

`verify.py` is deterministic (fixed integer and rational arithmetic, SymPy exact algebra, mpmath at fixed 60-digit precision; no randomness). It checks:

1. Theorem 1.1: the positive integer coefficients and monicity of $F_n$, the set-partition formula (1.1) for $n\le7$, and the recurrence agreement.
2. Corollary 1.2 and Corollary 1.3: exact denominator identities (1.3)--(1.5) for several rational $\alpha$, and the Frobenius congruence (1.6) for primes $2,3,5,7$ and several integers $m$.
3. Theorem 2.1 and the table (2.4): rational/integer zeros for $n\le12$, Euler's pentagonal criterion for $-1$ and Jacobi's triangular criterion for $-3$ up to $n=200$.
4. Theorem 2.2: the exact discriminant (2.2) and its negative sign, the squarefree Sturm count, and Newton iterations confirming the non-real pair.
5. Theorem 3.1: leading ratios and first corrections for sequences $\alpha_n=n^{-1/2}$, $n^{1/4}$, $n^{1/3}/\log n$, $n^{-0.7}$ at fixed sample indices.
6. Theorem 3.2: the failure ratio for $\alpha_n=n^{-2}$ at $n=100,200$.
7. Theorem 4.1: the exact pentagonal/triangular values and the divergence of the ratios.

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.

---

## 6. Proof status and open items

**Proved unconditionally in this report.**
- Theorem 1.1 (set--partition representation, positive integral coefficients, $n!\mid F_n(m)$).
- Corollaries 1.2 and 1.3 (exact denominator valuations at primes dividing $b$, congruences mod $b$ and $b^2$; Frobenius congruence mod every prime $\ell$ for integer $\alpha$).
- Theorem 2.1 (rational zeros are non-positive integers, divisibility (2.1), exact criteria for $-1$ and $-3$).
- Theorem 2.2 (negative exact discriminant of $F_{10}$; existence of a non-real pair; Sturm count).
- Theorem 3.1 (uniform full asymptotic expansion in the varying range $n^{-1+\delta}\le\alpha_n\le n^{1/3-\varepsilon_0}$).
- Theorem 3.2 (sharp failure when $\alpha_n n(\log n)^{4/3}\to0$).
- Theorem 4.1 (failure at $\alpha=-1$ and $\alpha=-3$).

**Imported facts.** Only (I1)--(I6); the fixed-$\alpha$ expansion and the definitions of $C_\alpha$, $b_j$ are quoted from volume II `swarm_smy4wuytj_m5`, and Euler's pentagonal theorem is also classical/archived. No other external result is used.

**Not proved here / natural open questions.**
- The exact threshold for varying $\alpha_n\to0$: Theorem 3.1 succeeds down to $n^{-1+\delta}$ for every $\delta>0$, while Theorem 3.2 shows failure once $\alpha_n n(\log n)^{4/3}\to0$. The intermediate window $n^{-1}(\log n)^{4/3}\lesssim\alpha_n\lesssim n^{-1+\delta}$ is not settled here.
- For $\alpha$ in $\operatorname{Re}\alpha<0$ outside the explicit points $-1,-3$, no general no-go theorem or positive continuation is claimed; numerical experiments suggest that inside $\operatorname{Re}\alpha>0$ the leading term continues, but this is not proved here.
- The distribution of all zeros of $p_\alpha(n)$ for large $n$ is not determined; Theorem 2.2 only settles the real-rootedness question negatively at $n=10$, and the table (2.4) is finite.
- Integrality/congruences at primes $\ell\le n$ not dividing the denominator $b$ are not classified.

---

## References (imported facts)

[A] G. E. Andrews, *The Theory of Partitions*, Encyclopedia of Mathematics and its Applications 2, Addison--Wesley, 1976 (Euler pentagonal theorem; Jacobi triple product and the cube identity).

[J] C. G. J. Jacobi, *Fundamenta Nova Theoriae Functionum Ellipticarum*, 1829 (Jacobi triple product; cube identity).

[V2] Archive `results/fractional_qseries_modular_findings_ii/swarm_smy4wuytj_m5/report.md`, Theorems 1.1 and its (1.4)--(1.6), and archive `results/fractional_qseries_modular_findings/swarm_smy4v4gqj_m5/report.md`, Theorem 4.1 (definition and recurrence).
