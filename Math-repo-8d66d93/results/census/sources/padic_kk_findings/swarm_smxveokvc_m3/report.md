# The Newton polygon of the p-adic circle zeta $H_\ell$ and obstructions to a p-adic prime zeta

*Swarm `smxveokvc`, member `m3` (direction 3: p-adic theta/Gaussian integrals and averages).
All computations are reproducible from the scripts in this directory; the transcript is
`out_verify.txt`.*

---

## 0. Summary of results

Fix a prime $\ell$, let $v=v_\ell$ be the normalised valuation ($v(\ell)=1$), put
$$m_\ell=\begin{cases}\ell-1,&\ell\ \text{odd},\\ 2,&\ell=2,\end{cases}\qquad
d_\ell=\begin{cases}\ell,&\ell\ \text{odd},\\ 4,&\ell=2,\end{cases}$$
and let $B_n$ be the Bernoulli numbers with $B_1=-\tfrac12$. Let $s_\ell(n)$ denote the sum of the
base-$\ell$ digits of $n$, so that Legendre's formula reads
$v_\ell(n!)=\frac{n-s_\ell(n)}{\ell-1}$. Define
$$H_\ell(s)=1+\sum_{m\ge1}\binom{-s}{m}d_\ell^{\,m}B_m\qquad(s\in\mathbb Z_\ell),$$
the Haar/Mellin average of the working note `results/padic_prime_zeta_note.md`.

**Theorem 1 (Newton polygon of $H_\ell$; answers Question 2 of the note, all primes).**
Write $H_\ell(s)=\sum_{n\ge0}c_ns^n$ and $H_\ell(m_\ell t)=\sum_{n\ge0}a_nt^n$ (so $a_n=m_\ell^n c_n$). Put
$$\tau_\ell=\begin{cases}\dfrac{\ell-2}{\ell-1}=1-\dfrac1{\ell-1},&\ell\ \text{odd},\\[2mm] 1,&\ell=2,\end{cases}
\qquad
\sigma_\ell=\tau_\ell+v_\ell(m_\ell)=\begin{cases}1-\dfrac1{\ell-1},&\ell\ \text{odd},\\ 2,&\ell=2.\end{cases}$$
Then for every $n\ge1$
$$v_\ell(c_n)\ \ge\ n\,\tau_\ell,\qquad\text{equivalently}\qquad v_\ell(a_n)\ \ge\ n\,\sigma_\ell,$$
and equality holds **if and only if**
$$s_\ell(n)=\ell-1\quad(\ell\ \text{odd}),\qquad\qquad n=2^j\ \text{for some }j\ge0\quad(\ell=2).$$
In particular the first Newton slope of $H_\ell(m_\ell t)$ equals $\sigma_\ell$ and is attained for
infinitely many $n$; since every point $(n,v_\ell(a_n))$ lies on or above the line $y=\sigma_\ell x$ and
infinitely many lie on it, **the Newton polygon of $H_\ell(m_\ell t)$ is the single ray of slope
$\sigma_\ell$**. All "subsequent slopes" seen in the note for $\ell=5,7$ are truncation artefacts
(they disappear as soon as $n\ge12$ is included; see §3.3).

**Corollary 1.1 (values at non-positive integers).** For every $n\ge0$
$$H_\ell(-n)=\sum_{m=0}^{n}\binom{n}{m}d_\ell^{\,m}B_m=d_\ell^{\,n}B_n(1/d_\ell),$$
where $B_n(x)$ is the $n$-th Bernoulli polynomial. These are the p-adic analogues of the values of
the archimedean circle zeta at negative integers; they are not zeros in general (contrary to
$\zeta(-2n)=0$).

**Corollary 1.2 (analyticity and zero-freeness).** $H_\ell$ converges and is analytic on the open
disc $|s|_\ell<\ell^{\tau_\ell}$, is zero-free there, and satisfies $H_\ell(\mathbb Z_\ell)\subset
1+\ell\mathbb Z_\ell$. In particular $H_\ell$ has no zeros in $\mathbb Z_\ell$; its radius of
convergence is exactly $\ell^{\tau_\ell}$.

**Theorem 2 (obstruction; answers Question 3 of the note).** For every $\ell$ and every
$s\in\mathbb Z_\ell\setminus\{0\}$ the normalised prime sums
$$\frac{1}{\pi(X)}\sum_{p\le X,\ p\ne\ell}p^{-s}$$
do **not** converge in $\mathbb Q_\ell$ as $X\to\infty$ (through real $X$, through integers, or
through primes). For $s=0$ the quotient is $1-1/\pi(X)\to1$.
Consequently no "discrepancy measure" (candidate 2 of the note) exists: for every continuous
non-constant $f:\mathbb Z_\ell^\times\to\mathbb Q_\ell$ the sums $\frac1{\pi(X)}\sum_{p\le X}f(p)$
diverge $\ell$-adically.

**Proposition 3 (finite-sieve degeneration; candidate 3 of the note).** Let $Q$ run through
squarefree integers coprime to $\ell$ and let $\zeta_{Q,\ell}$ be the Kubota–Leopoldt interpolation
of $\zeta_Q(s)=\zeta(s)\prod_{q\mid Q}(1-q^{-s})$. Then
$$\zeta_{Q,\ell}(1-n)=-(1-\ell^{\,n-1})\frac{B_n}{n}\prod_{q\mid Q}(1-q^{\,n-1})\qquad(n\ge2).$$
If $Q_j$ is any sequence with $\#\{q\mid Q_j:q\equiv1\bmod\ell^k\}\to\infty$ for every $k$, then
$\zeta_{Q_j,\ell}(1-n)\to0$ for every $n\ge2$; if $\zeta_{Q_j,\ell}$ converges locally uniformly
on $\mathbb Z_\ell$, its limit is identically $0$. Thus the finite-sieve family does not produce a
non-trivial p-adic avatar of $P$.

**Proposition 4 (the naive multiplicative Euler product fails).** Unlike in the archimedean
theory, the Haar/Volkenborn functional is not invariant under nonlinear changes of variables, and
the expected Euler product over the multiplicative filtration $1+\ell^k\mathbb Z_\ell$ is false:
already for $\ell=3$, $s=1$,
$$H_3(1)\equiv357187\pmod{3^{12}},\qquad
\Big(\tfrac13\textstyle\sum_{j=0}^{2}(1+3j)^{-1}\Big)\int_{\mathbb Z_3}(1+9y)^{-1}d\mu(y)
\equiv204259\pmod{3^{12}},$$
the difference having valuation exactly $4$. (See §6.)

All four statements are proved in this report (Theorems 1–2, Propositions 3–4); Theorem 1 and
Corollary 1.1–1.2 are verified by certified exact computations for $\ell\in\{2,3,5,7,11,13,17,19,23,29,31\}$
and $n$ up to $120$ (§7).

---

## 1. The p-adic KK object: the principal-unit circle and its Mellin transform

### 1.1. The circle

In the archimedean KK picture on $\mathbb R^{1,D-2}\times S^1(L)$ the internal circle has characters
$e^{2\pi i kx/L}$, momenta $k/R$, heat trace $\sum_k e^{-tk^2/R^2}$ and spectral zeta
$2R^{2s}\zeta(2s)$ (a meromorphic function of $s$ with a pole at $s=1/2$ and trivial zeros at
negative integers). Its p-adic counterpart used in the working note is the **principal-unit
circle**
$$U_\ell:=1+d_\ell\mathbb Z_\ell\ \cong\ (\mathbb Z_\ell,+),\qquad
x=1+d_\ell y\ \longleftrightarrow\ y\in\mathbb Z_\ell .$$
The characters of $U_\ell$ are indexed by $s\in\mathbb Z_\ell$:
$$\chi_s(x)=x^{-s}=\exp(-s\log x),\qquad x\in U_\ell .$$
The **p-adic spectral zeta / partition function** of this circle is the Mellin transform of the
(Haar/Volkenborn) measure on $U_\ell$:
$$H_\ell(s):=\int_{U_\ell}x^{-s}\,d\mu_{\rm Haar}(x)
=\int_{\mathbb Z_\ell}(1+d_\ell y)^{-s}\,d\mu(y).$$
On the full unit group $\mathbb Z_\ell^\times\cong\mu_{m_\ell}\times U_\ell$ one has
$$\int_{\mathbb Z_\ell^\times}x^{-s}d\mu(x)=\mathbf 1_{m_\ell\mid s}\,H_\ell(s)$$
(only the trivial Teichmüller character survives, as in the note): the "p-adic circle zeta" is
supported on the residue class $s\equiv0\pmod{m_\ell}$ and equals $H_\ell$ there.

### 1.2. The Volkenborn functional

Let $\mathbb Q_\ell\langle y\rangle$ be the algebra of restricted power series
$f(y)=\sum_{m\ge0}f_my^m$ with $f_m\to0$ in $\mathbb Q_\ell$, equipped with the Gauss norm
$\|f\|_\ell=\sup_m|f_m|_\ell$. Define
$$\mathcal I(f):=\sum_{m\ge0}f_mB_m .$$
Since $v_\ell(B_m)\ge-1$ for all $m\ge0$ (von Staudt–Clausen; and $B_1=-\tfrac12$), the series
converges and
$$\big|\mathcal I(f)\big|_\ell\le\ell\,\|f\|_\ell,$$
so $\mathcal I$ is a continuous linear functional on $\mathbb Q_\ell\langle y\rangle$ — the
**Volkenborn functional**. For polynomials it is the limit of the finite averages
$$\mathcal I(f)=\lim_{k\to\infty}\frac{1}{\ell^k}\sum_{b=0}^{\ell^k-1}f(b)$$
(Faulhaber: $\frac1N\sum_{b<N}b^m=\frac1{m+1}\sum_{j=0}^m\binom{m+1}{j}B_jN^{m-j}\to B_m$ as
$N=\ell^k\to0$), and it agrees with the Haar integral on locally constant functions.

Two warnings are important and will be used below.

* $\mathcal I$ is **not** a bounded linear functional on $C(\mathbb Z_\ell)$ (the total variation of
  the "measure" $dy$ is not bounded); "integrals" of non-locally-analytic continuous functions are
  not defined.
* $\mathcal I$ satisfies the additive distribution relation
  $$\mathcal I(f)=\frac1\ell\sum_{a=0}^{\ell-1}\mathcal I\big(f(a+\ell\,\cdot)\big)\qquad(f\in\mathbb Q_\ell\langle y\rangle),$$
  but it is **not** dilation invariant: $\mathcal I(y\circ\ell)=\ell B_1=-\ell/2\ne B_1=\mathcal I(y)$,
  and consequently the change of variables $u=\log x$ in $\int_{U_\ell}x^{-s}d\mu(x)$ carries a
  non-trivial "Jacobian anomaly" (§6). This is the p-adic obstruction to the naive Euler products and
  to an Euler-product construction of a prime zeta.

### 1.3. The Bernoulli expansion

For $s\in\mathbb Z_\ell$ and $y\in\mathbb Z_\ell$, $|d_\ell y|_\ell\le\ell^{-v_\ell(d_\ell)}<1$, and
$\binom{-s}{m}\in\mathbb Z_\ell$; hence
$$(1+d_\ell y)^{-s}=\sum_{m\ge0}\binom{-s}{m}(d_\ell y)^m \quad\text{in }\mathbb Q_\ell\langle y\rangle,$$
and applying $\mathcal I$ gives the expansion of the note,
$$H_\ell(s)=1+\sum_{m\ge1}\binom{-s}{m}d_\ell^{\,m}B_m . \tag{1.1}$$
This is an analytic (Amice) function of $s\in\mathbb Z_\ell$.

---

## 2. Proof of Theorem 1

### 2.1. Taylor coefficients

For $s\in\mathbb Z_\ell$ put $L(y):=\log(1+d_\ell y)\in d_\ell\mathbb Z_\ell\langle y\rangle$. Since
$v_\ell(d_\ell)>\frac1{\ell-1}$ for all primes $\ell$ (for odd $\ell$: $1>\frac1{\ell-1}$ as
$\ell\ge3$; for $\ell=2$: $2>1$), the series
$$(1+d_\ell y)^{-s}=\sum_{n\ge0}\frac{(-s)^n}{n!}L(y)^n$$
converges in $\mathbb Q_\ell\langle y\rangle$. By continuity of $\mathcal I$,
$H_\ell(s)=\sum_n\frac{(-s)^n}{n!}\mathcal I(L^n)$, so
$$c_n=[s^n]H_\ell(s)=\frac{(-1)^n}{n!}\mathcal I(L^n). \tag{2.1}$$

Now write $L(y)=d_\ell y\,h(d_\ell y)$ with $h(t)=\log(1+t)/t$. The classical Stirling expansion
$(\log(1+t))^n=n!\sum_{m\ge n}s(m,n)\,t^m/m!$ (with signed Stirling numbers of the first kind
$s(m,n)\in\mathbb Z$) gives
$$h(t)^n=n!\sum_{j\ge0}s(n+j,n)\frac{t^j}{(n+j)!},$$
and hence
$$L(y)^n=\sum_{j\ge0} n!\,s(n+j,n)\frac{d_\ell^{\,n+j}}{(n+j)!}\,y^{n+j}.$$
This is a convergent expansion in $\mathbb Q_\ell\langle y\rangle$ (its $j$-th coefficient has
valuation $\ge v_\ell(n!)+(n+j)v_\ell(d_\ell)-v_\ell((n+j)!)\to\infty$). Applying $\mathcal I$ and
dividing by $n!$ yields the **exact formula**
$$c_n=(-1)^n\sum_{j\ge0}s(n+j,n)\,\frac{d_\ell^{\,n+j}B_{n+j}}{(n+j)!}. \tag{2.2}$$
(An independent check of (2.2) against the finite averages is in §7, script
`independent_check.py`.)

### 2.2. Valuations of the terms

Write $m:=n+j$ and
$$T_j:=s(n+j,n)\frac{d_\ell^{\,n+j}B_{n+j}}{(n+j)!},\qquad\text{so }c_n=(-1)^n\sum_{j\ge0}T_j .$$
We use two standard facts:

* **(von Staudt–Clausen)** $v_\ell(B_m)\ge-1$ for all $m\ge0$; moreover, for $m\ge2$ even,
  $v_\ell(B_m)=-1$ if and only if $(\ell-1)\mid m$, and $v_\ell(B_m)\ge0$ otherwise; $B_1=-\tfrac12$
  has $v_\ell(B_1)=0$ for odd $\ell$ and $v_2(B_1)=-1$; $B_m=0$ for odd $m>1$.
* **(Legendre)** $v_\ell(m!)=\dfrac{m-s_\ell(m)}{\ell-1}$.

Since $s(m,n)\in\mathbb Z$ and $v_\ell(B_m)\ge-1$,
$$v_\ell(T_j)\ge m\,v_\ell(d_\ell)-1-v_\ell(m!),\qquad m=n+j. \tag{2.3}$$

### 2.3. Odd primes

Let $\ell\ge3$. Then $v_\ell(d_\ell)=1$, $\tau_\ell=1-\frac1{\ell-1}=\frac{\ell-2}{\ell-1}$, and
(2.3) becomes
$$v_\ell(T_j)\ \ge\ m-1-\frac{m-s_\ell(m)}{\ell-1}
= m\,\tau_\ell-1+\frac{s_\ell(m)}{\ell-1}. \tag{2.4}$$

**The terms $j\ge1$.** Here $m=n+j\ge n+1$. Using $s_\ell(m)\ge1$,
$$v_\ell(T_j)\ \ge\ n\tau_\ell+j\tau_\ell-1+\frac1{\ell-1}
= n\tau_\ell+(j-1)\tau_\ell . \tag{2.5}$$
For $j\ge2$ this is $>n\tau_\ell$. For $j=1$ it gives $v_\ell(T_1)\ge n\tau_\ell$, and equality
$v_\ell(T_1)=n\tau_\ell$ would force simultaneously
$$s_\ell(n+1)=1,\quad v_\ell(B_{n+1})=-1,\quad v_\ell\big(s(n+1,n)\big)=0 . \tag{2.6}$$
But $s_\ell(n+1)=1$ means $n+1=\ell^{A}$ for some $A\ge1$. Since $\ell$ is odd, $\ell^{A}$ is odd
and $\ge3$, so $B_{n+1}=0$ (Bernoulli numbers of odd index $>1$ vanish), i.e. $T_1=0$. Hence
$$v_\ell(T_j)>n\tau_\ell\qquad\text{for all }j\ge1. \tag{2.7}$$

**The term $j=0$.** Here $T_0=\dfrac{d_\ell^{\,n}B_n}{n!}$, so
$v_\ell(T_0)=n+v_\ell(B_n)-v_\ell(n!)$.

* If $(\ell-1)\nmid n$ (this includes $n=1$, where $v_\ell(B_1)=0$), then $v_\ell(B_n)\ge0$ and
  $$v_\ell(T_0)\ge n-v_\ell(n!)=n\tau_\ell+\frac{s_\ell(n)}{\ell-1}>n\tau_\ell . \tag{2.8}$$
* If $(\ell-1)\mid n$ (so $n\ge\ell-1\ge2$), then $v_\ell(B_n)=-1$ and
  $$v_\ell(T_0)=n-1-v_\ell(n!)=n\tau_\ell-1+\frac{s_\ell(n)}{\ell-1}. \tag{2.9}$$
  Since $n\equiv s_\ell(n)\pmod{\ell-1}$, the condition $(\ell-1)\mid n$ forces
  $s_\ell(n)\ge\ell-1$. Hence $v_\ell(T_0)\ge n\tau_\ell$, with equality **iff**
  $s_\ell(n)=\ell-1$.

**Conclusion for odd $\ell$.** From $c_n=(-1)^n\sum_jT_j$ and the ultrametric inequality,
$v_\ell(c_n)\ge\inf_jv_\ell(T_j)\ge n\tau_\ell$. Moreover:
* if $s_\ell(n)=\ell-1$, then $(\ell-1)\mid n$ and $v_\ell(T_0)=n\tau_\ell$, while
  $v_\ell(T_j)>n\tau_\ell$ for $j\ge1$ by (2.7); the minimum is unique, so
  $v_\ell(c_n)=n\tau_\ell$;
* if $s_\ell(n)\ne\ell-1$, then $v_\ell(T_0)>n\tau_\ell$ by (2.8)–(2.9) and
  $v_\ell(T_j)>n\tau_\ell$ for $j\ge1$, so $v_\ell(c_n)>n\tau_\ell$.

This proves Theorem 1 for odd $\ell$. $\square$

### 2.4. The prime $\ell=2$

Here $v_2(d_2)=2$, $m_2=2$, $\tau_2=1$. From (2.3), with $m=n+j$,
$$v_2(T_j)\ \ge\ 2m-1-v_2(m!)=2m-1-(m-s_2(m))=m+s_2(m)-1. \tag{2.10}$$
For $j\ge1$ we have $m\ge n+1$ and $s_2(m)\ge1$, so $v_2(T_j)\ge n+1>n$.
For $j=0$: $T_0=4^nB_n/n!$. If $n$ is even or $n=1$, then $v_2(B_n)=-1$ and
$$v_2(T_0)=2n-1-(n-s_2(n))=n+s_2(n)-1\ \ge\ n,$$
with equality iff $s_2(n)=1$, i.e. $n=2^j$. If $n$ is odd and $n>1$, then $B_n=0$, so
$T_0=0$. Thus $v_2(c_n)\ge n$ with equality iff $n$ is a power of $2$. Since $a_n=2^nc_n$,
$v_2(a_n)=v_2(c_n)+n\ge2n$, with equality iff $n=2^j$. $\square$

**Remark 2.4 (general $d$).** The proof only uses $v_\ell(d)\ge v_\ell(d_\ell)$. For any
$d\in d_\ell\mathbb Z_\ell\setminus\{0\}$ the function
$H_{\ell,d}(s)=\int_{\mathbb Z_\ell}(1+dy)^{-s}d\mu$ satisfies
$$v_\ell\big([s^n]H_{\ell,d}\big)\ \ge\ n\Big(v_\ell(d)-\frac1{\ell-1}\Big)\quad(\ell\ \text{odd}),
\qquad v_2\big([s^n]H_{2,d}\big)\ \ge\ n\big(v_2(d)-1\big),$$
with equality precisely for $s_\ell(n)=\ell-1$ (odd $\ell$) respectively $n=2^j$ ($\ell=2$); the
first slope is $v_\ell(d)-\frac1{\ell-1}$ (odd $\ell$) and $v_2(d)-1$ ($\ell=2$). At
$d=d_\ell$ this is Theorem 1.

### 2.5. The Newton polygon

By Theorem 1, all points $(n,v_\ell(a_n))$ ($n\ge0$) lie on or above the line
$y=\sigma_\ell x$ (with $(0,0)$ on it and $a_0=1$), and the equality set
$\{n:s_\ell(n)=\ell-1\}$ (odd $\ell$), respectively $\{2^j\}$ ($\ell=2$), is infinite
(e.g. $n=(\ell-1)\ell^j$ for odd $\ell$). Hence the lower convex hull of
$\{(n,v_\ell(a_n))\}$ is the ray $\{(x,\sigma_\ell x):x\ge0\}$. In particular the "first slope"
is $\sigma_\ell$, every segment of the Newton polygon has slope $\sigma_\ell$, and the
truncated Newton polygons in the note (computed from $n\le 9$ or $n\le 10$) acquire spurious
steep segments: for $\ell=5$, $(12,9)$ lies on the line $y=\tfrac34x$ and the point $(10,9)$
seen in the note is above it; for $\ell=7$, $(12,10)$ lies on $y=\tfrac56x$ and the point
$(10,9)$ is above. See Figure `newton_polygons.png` and §7.

---

## 3. Corollaries and remarks

### 3.1. Values at non-positive integers

For $n\ge0$ we have $\binom{-s}{m}\big|_{s=-n}=\binom{n}{m}$, which vanishes for $m>n$; the series
(1.1) terminates and gives
$$H_\ell(-n)=\sum_{m=0}^{n}\binom{n}{m}d_\ell^{\,m}B_m=d_\ell^{\,n}B_n(1/d_\ell),$$
using the Bernoulli-polynomial identity $B_n(x)=\sum_{m=0}^n\binom{n}{m}B_mx^{n-m}$.
Examples: $H_\ell(0)=1$, $H_\ell(-1)=1-\tfrac{d_\ell}{2}$, $H_\ell(-2)=1-d_\ell+\tfrac{d_\ell^2}{6}$.
Numerically (mod $\ell^{12}$): for $\ell=3$:
$H_3(0),H_3(-1),\dots,H_3(-7)\equiv1,265720,265720,1,372010,531436,341632,49$.
Note that $H_\ell(-n)\not\equiv0$ in general; the archimedean trivial zeros of $\zeta(2s)$ at
negative integers have no analogue here.

### 3.2. Zero-freeness and the radius of convergence

If $v_\ell(s)>-\tau_\ell$, then for every $n\ge1$
$$v_\ell(c_ns^n)\ge n(\tau_\ell+v_\ell(s))>0,$$
so $v_\ell(H_\ell(s))=v_\ell(1+\sum_{n\ge1}c_ns^n)=0$ and $H_\ell(s)\ne0$. Thus $H_\ell$ is
zero-free on the open disc $|s|_\ell<\ell^{\tau_\ell}$. For $s\in\mathbb Z_\ell$ this gives
$H_\ell(s)\in1+\ell\mathbb Z_\ell$ (indeed $v_\ell(H_\ell(s)-1)\ge\tau_\ell$, and the valuation is
an integer: $\ge1$ for $\ell\ge3$ and $\ge1$ for $\ell=2$). Since the equality set of Theorem 1
is infinite, $\liminf_n v_\ell(c_n)/n=\tau_\ell$ and the radius of convergence of the Taylor
series is exactly $\ell^{\tau_\ell}$.

### 3.3. Finite-level circles: convergence of the averages

For $k\ge1$ (odd $\ell$) or $k\ge2$ ($\ell=2$) put $N=\ell^{k-1}$ (odd $\ell$) or $N=2^{k-2}$
($\ell=2$) and
$$A_k^{\rm pr}(s)=\frac1N\sum_{b=0}^{N-1}(1+d_\ell b)^{-s},$$
the partition function of the **finite-level circle** $U_\ell/(1+\ell^{k}\mathbb Z_\ell)\cong
\mathbb Z/N\mathbb Z$. Expanding $(1+d_\ell b)^{-s}$ and applying Faulhaber's formula,
$$\frac1N\sum_{b<N}b^m-B_m=\sum_{j=0}^{m-1}\binom{m+1}{j}\frac{B_j}{m+1}N^{m-j},$$
so the $m$-th term of $A_k^{\rm pr}(s)-H_\ell(s)$ has valuation at least
$m\,v_\ell(d_\ell)+v_\ell(N)-1-v_\ell(m+1)$; for $m=1$ the term equals $-s\,d_\ell N/2$
(so its valuation is $k$ for odd $\ell$ and $k-1$ for $\ell=2$). Using the elementary
inequality $v_\ell(m+1)\le m-1$ for $m\ge2$ (checked directly for $m=2,3$ and from
$\log_\ell(m+1)\le m-1$ otherwise), this gives for every prime $\ell$
$$v_\ell\big(A_k^{\rm pr}(s)-H_\ell(s)\big)\ \ge\ k-1\qquad(s\in\mathbb Z_\ell), \tag{3.1}$$
so $A_k^{\rm pr}\to H_\ell$ locally uniformly on $\mathbb Z_\ell$. In the computed range
$k\le9$ the error has valuation exactly $k$ for odd $\ell$ and exactly $k-1$ for $\ell=2$
(see §7, Table D); thus (3.1) is sharp for $\ell=2$ and not sharp for odd $\ell$. The note's
bound $k-1$ is therefore correct for all $\ell$.

### 3.4. What is genuinely p-adic here

* The "momentum" index $k\in\mathbb Z$ of the archimedean circle is replaced by the continuous
  parameter $s\in\mathbb Z_\ell$: the Mellin transform of the Haar measure is a function of $s$,
  not a discrete series.
* The archimedean spectral zeta has a pole at $s=1/2$ and trivial zeros; $H_\ell$ is analytic and
  zero-free on $\mathbb Z_\ell$, with values $d_\ell^nB_n(1/d_\ell)$ at negative integers.
* The Newton polygon of $H_\ell$ is the exact p-adic replacement for the pole/zero divisor: it is
  a single ray of slope $\sigma_\ell$ with infinitely many lattice points on it.
* The same number $\sigma_\ell$ appears as the "stable bulk slope" of the prime-truncated local
  interpolation in the note (Proposition 2.1 of the note): the first Newton slope of the global
  Haar average equals the minimal local Fermat-quotient slope. This coincidence is proved here
  for $H_\ell$ (and the local statement is elementary, see the note).

---

## 4. Theorem 2: non-convergence of normalised prime sums

**Proof of Theorem 2.** Let $s\in\mathbb Z_\ell\setminus\{0\}$ and suppose, for contradiction,
that
$$\frac{1}{\pi(X)}\sum_{p\le X,\ p\ne\ell}p^{-s}\ \longrightarrow\ L\in\mathbb Q_\ell
\qquad(X\to\infty).$$
Put $S(X):=\sum_{p\le X,\,p\ne\ell}p^{-s}$ and $F(X):=S(X)-L\,\pi(X)\to0$. For a prime
$p\ne\ell$ we have
$$F(p)-F(p^-)=p^{-s}-L,$$
where $p^-$ denotes any real number just below $p$; both $F(p)$ and $F(p^-)$ tend to $0$, hence
$$p^{-s}\longrightarrow L\qquad(p\to\infty\ \text{through primes}). \tag{4.1}$$
In particular, for every $k\ge1$, the residue class of $p^{-s}$ modulo $\ell^k$ is eventually
constant on primes.

Let $a=v_\ell(s)<\infty$. If $\ell$ is odd choose $k=a+2$; then $x=1+\ell$ and $y=1$ are units
modulo $\ell^k$ with
$$\log x=\log(1+\ell)\equiv\ell\pmod{\ell^2},\qquad v_\ell(s\log x)=a+1<k,$$
so $x^{-s}=\exp(-s\log x)\equiv1-s\log x\not\equiv1\pmod{\ell^k}$. If $\ell=2$ choose
$k=a+3$; then $x=5=1+4$ satisfies $\log5\equiv4\pmod8$, $v_2(s\log5)=a+2<k$, so
$5^{-s}\not\equiv1\pmod{2^k}$. By Dirichlet's theorem on primes in arithmetic progressions,
each of these two residue classes modulo $\ell^k$ contains infinitely many primes; along those
primes $p^{-s}\bmod\ell^k$ takes two different values infinitely often, contradicting (4.1).
For $s=0$ the sum is $\pi(X)-1$ and the quotient is $1-1/\pi(X)\to1$. $\square$

**Corollary 4.1 (no discrepancy measure).** Let $f:\mathbb Z_\ell^\times\to\mathbb Q_\ell$ be
continuous and not constant. Then $\frac1{\pi(X)}\sum_{p\le X}f(p)$ does not converge in
$\mathbb Q_\ell$. Indeed, convergence to $L$ would force $f(p)\to L$ along primes (as in (4.1)).
Non-constant $f$ is non-constant modulo $\ell^k$ for some $k$ (by continuity), so there are two
unit classes $a_1,a_2\bmod\ell^k$ with $f(a_1)\not\equiv f(a_2)\pmod{\ell^k}$; by Dirichlet both
contain infinitely many primes, contradiction.

**Remark 4.2.** For locally constant $f$, the *real* (archimedean) limit
$\frac1{\pi(X)}\sum_{p\le X}f(p)\to\int_{\mathbb Z_\ell^\times}f\,d\mu_{\rm Haar}$ does exist
by the prime number theorem in arithmetic progressions (Siegel–Walfisz). Theorem 2 says that this
real convergence is not accompanied by $\ell$-adic convergence. The two normalisations are
incompatible: a rational sequence can converge in both topologies to different limits, and here
it does not even converge $\ell$-adically.

---

## 5. Proposition 3: degeneration of the finite-sieve p-adic $L$-functions

For squarefree $Q$ coprime to $\ell$ let $\zeta_Q(s)=\zeta(s)\prod_{q\mid Q}(1-q^{-s})$ and let
$\zeta_{Q,\ell}$ be its Kubota–Leopoldt interpolation: it is obtained from the Kubota–Leopoldt
p-adic zeta function by multiplying by the locally analytic (on residue classes modulo $m_\ell$)
factors $1-q^{\,s-1}$; it is locally analytic on $\mathbb Z_\ell\setminus\{1\}$ with at most a
simple pole at $s=1$. The interpolation formula is, for $n\ge2$,
$$\zeta_{Q,\ell}(1-n)=\big(1-\ell^{\,n-1}\big)\zeta_Q(1-n)
=-(1-\ell^{\,n-1})\frac{B_n}{n}\prod_{q\mid Q}(1-q^{\,n-1}).$$
If $q\equiv1\pmod{\ell^k}$ then $q^{n-1}\equiv1\pmod{\ell^k}$, so $v_\ell(1-q^{n-1})\ge k$. If
$Q_j$ is a sequence such that $N_j(k):=\#\{q\mid Q_j:q\equiv1\bmod\ell^k\}\to\infty$ for every
$k$ (for instance $Q_j$ the product of the first $j$ primes different from $\ell$, using
Dirichlet), then
$$v_\ell\Big(\prod_{q\mid Q_j}(1-q^{n-1})\Big)\ \ge\ k\,N_j(k)\ \longrightarrow\ \infty .$$
Hence $\zeta_{Q_j,\ell}(1-n)\to0$ for every $n\ge2$. If $\zeta_{Q_j,\ell}$ converged locally
uniformly on $\mathbb Z_\ell$ to a locally analytic function $F$ (with at most a pole at $1$),
then, since $\{1-n:n\ge2\}$ is dense in $\mathbb Z_\ell$ and meets every residue class modulo
$m_\ell$ in a dense set, the identity theorem on each residue class would give $F\equiv0$. Thus the finite-sieve family degenerates to $0$ and cannot produce a non-trivial
p-adic prime zeta. $\square$

---

## 6. Proposition 4: failure of the naive multiplicative Euler product

For the archimedean Mellin transform of a multiplicative Haar measure, the filtration
$U_\ell\supset 1+\ell\mathbb Z_\ell\supset1+\ell^2\mathbb Z_\ell\supset\cdots$ suggests the Euler
product
$$H_\ell(s)\ \overset{?}{=}\ \prod_{k\ge1}\frac1\ell\sum_{j=0}^{\ell-1}(1+\ell^k j)^{-s}. \tag{6.1}$$
The right-hand side converges (its $k$-th factor is $1+O(\ell^k)$), but (6.1) is **false**.

Indeed, the first factor is $A_1(s)=\frac1\ell\sum_{j=0}^{\ell-1}(1+\ell j)^{-s}$ and the tail is
$\prod_{k\ge2}\frac1\ell\sum_j(1+\ell^kj)^{-s}=\int_{\mathbb Z_\ell}(1+\ell^2y)^{-s}d\mu(y)=:H^{(2)}_\ell(s)$,
so (6.1) would give $H_\ell(s)=A_1(s)H_\ell^{(2)}(s)$. For $\ell=3$, $s=1$ (all numbers modulo
$3^{12}$):
$$H_3(1)\equiv357187,\qquad
A_1(1)=\frac{13}{28}\equiv284701,\qquad
H_3^{(2)}(1)=\sum_{m\ge0}(-9)^mB_m\equiv194662,$$
so $A_1(1)H_3^{(2)}(1)\equiv204259$, and
$$H_3(1)-A_1(1)H_3^{(2)}(1)\equiv 3^4\cdot1888\pmod{3^{12}},\qquad v_3=4 .$$
The reason is the failure of the change of variables $x=(1+3j)z$: in the additive coordinate
$y=(x-1)/3$ this is $y=j+3(1+3j)w$, an affine map of slope $3(1+3j)$ of valuation $1$, and the
Volkenborn functional is not invariant under such rescalings ($\mathcal I(y\circ \ell)=\ell B_1\ne B_1$).
The additive distribution relation $\mathcal I(f)=\frac1\ell\sum_{a=0}^{\ell-1}\mathcal I(f(a+\ell\cdot))$
is valid, but the multiplicative one is not. Thus the "Euler product" intuition from the
archimedean circle fails p-adically; this is consistent with the absence of an Euler product for
$H_\ell$ and with the obstruction results of §4–§5.

---

## 7. Certified computations

### 7.1. Algorithms and error bounds

All claims above are checked by exact arithmetic (rationals or $\mathbb Z/\ell^M$) in

* `fast_coeffs.py` — computes $c_n\bmod\ell^M$ from formula (2.2) with Stirling numbers
  $s(k,n)$ reduced modulo a large power of $\ell$ and Bernoulli numbers exact (sympy). The tail
  $k>K$ of (2.2) has valuation at least $\min_{k>K}\big(k\,v_\ell(d_\ell)-1-v_\ell(k!)\big)$
  (using $v_\ell(s(k,n))\ge0$ and von Staudt–Clausen), which is $\ge K\tau_\ell-1$ for odd
  $\ell$ and $\ge K$ for $\ell=2$; $K$ is chosen so that this exceeds $M$ by a safety margin.
  Hence the output is a rigorous residue modulo $\ell^M$.
* `verify_all.py` — runs the checks A–H below and writes `out_verify.txt`.
* `independent_check.py` — recomputes the Taylor coefficients $c_n$ from the *finite averages*
  $A_k^{\rm pr}$ via $p$-adic logarithms only (no Bernoulli or Stirling numbers) and compares
  with (2.2) modulo $\ell^M$; agreement is found for $\ell=2,3,5,7$.
* `primes_nonconv.py` — illustrates Theorem 2 with primes up to $3\cdot10^6$.
* `make_figure.py` — Figure `newton_polygons.png`.

### 7.2. Verification of Theorem 1 (transcript `out_verify.txt`, §A–B)

For every $\ell\in\{2,3,5,7,11,13,17,19,23,29,31\}$ and $N$ as listed, we computed
$v_\ell(c_n)$ for $n\le N$ at precision $M>\tau_\ell N+10$ and checked:

* **no violation** of $v_\ell(c_n)\ge n\tau_\ell$;
* the set of $n\le N$ with equality is **exactly** $\{n:s_\ell(n)=\ell-1\}$ (odd $\ell$) or
  $\{2^j\}$ ($\ell=2$).

Sample values (extending the table in the note):

| $\ell$ | $v_\ell(c_n)$, $n=1,\dots,24$ | equality $n\le N$ |
|---|---|---|
| 2 | 1,2,5,4,7,7,10,8,11,11,14,13,16,16,19,16,... | 1,2,4,8,16,32 ($N=48$) |
| 3 | 2,1,3,2,4,3,5,5,7,5,7,6,8,8,10,9,11,9,11,11,13,12,14,13 | 2,4,6,10,12,18,28,30,36,54,82,84,90,108 ($N=120$) |
| 5 | 1,2,3,3,6,5,6,6,10,9,9,9,12,12,13,12,15,15,16,15,18,18,19,19 | 4,8,12,16,20,28,32,36,40,52,56,60,76,80 ($N=80$) |
| 7 | 1,2,4,4,5,5,8,7,9,9,10,10,14,13,14,14,15,15,18,18,20,19,20,20 | 6,12,18,24,30,36,42,54,60,66,72,78 ($N=84$) |

(For $\ell=2$ the table lists $v_2(c_n)$; the theorem concerns $v_2(a_n)=v_2(c_n)+n$.)

### 7.3. Values $H_\ell(-n)$ (table C)

Exact check of Corollary 1.1 for $n=0,\dots,7$, with e.g. (mod $\ell^{12}$):
$H_3$: $1,265720,265720,1,372010,531436,341632,49$;
$H_5$: $1,122070311,203450521,6,203450516,244140551,238327861,1946$;
$H_7$: $1,6920643598,11534406003,15,461376196,13841286866,11534407704,16955$;
$H_2$: $1,4095,1365,3,2185,4071,1949,427$.

### 7.4. Finite averages (table D)

For $\ell=3,5,7$ and $s=1,2$, the averages $A_k^{\rm pr}(s)$ converge to $H_\ell(s)$ with
$v_\ell(A_k^{\rm pr}(s)-H_\ell(s))=k$ in the computed range $k\le9$ (odd $\ell$); for $\ell=2$
the valuation is $k-1$. This confirms (3.1) and the note's numerical values
$H_3(2)\equiv481\pmod{3^6}$, $H_5(4)\equiv7136\pmod{5^6}$.

### 7.5. Zero-freeness (table F)

Direct computation shows $H_\ell(s)\not\equiv0\pmod{\ell^k}$ for all $s\bmod\ell^k$:
$(\ell,k)=(2,8),(3,6),(5,4),(7,3)$ (all $256,729,625,343$ values nonzero), in accordance
with Corollary 1.2.

### 7.6. Non-convergence of normalised prime sums (table G)

For $\ell=3,s=1$, modulo $81$ the normalised sum
$(\pi(X))^{-1}\sum_{p\le X}p^{-1}$ at $\pi(X)=11,31,101,1001,10001,100001,150001$ equals
$64,36,5,17,77,38,71$; it keeps fluctuating at all scales. Similar behaviour for
$(\ell,s)=(3,2),(5,1),(5,2),(7,1),(2,1)$.

### 7.7. Independent check

`independent_check.py` computes $[s^n]A_k^{\rm pr}(s)$ via $p$-adic logarithms of
$1+d_\ell b$ (no Bernoulli or Stirling numbers) at level $k=M+2$ and finds exact agreement with
(2.2) modulo $\ell^M$ for $n=0,\dots,6$ and $(\ell,M)=(3,6),(5,5),(7,4),(2,8)$.

### 7.8. Lean 4 formalisation (`lean_check.lean`)

The von Staudt–Clausen input used in §2.2–2.4 is formalised in Lean 4 + Mathlib (from
`Bernoulli.vonStaudt_clausen`):
`PadicKK.bernoulli_ge_neg_one : -1 ≤ padicValRat p (bernoulli n)` and
`PadicKK.bernoulli_eq_neg_one_iff : 1 ≤ k → (padicValRat p (bernoulli (2*k)) = -1 ↔ (p - 1) ∣ 2*k)`.
The file compiles with `lean lean_check.lean` (no errors, no `sorry`); `#print axioms` reports only
`propext`, `Classical.choice`, `Quot.sound`.

### 7.9. Figure

`newton_polygons.png` shows the points $(n,v_\ell(a_n))$ for $\ell=3,5,7$, $n\le40$, together
with the line $y=\sigma_\ell n$; the circled points are the equality cases
$s_\ell(n)=\ell-1$. All points lie on or above the line and infinitely many on it.

---

## 8. Ledger: proved / computed / open

**Proved.**
1. Theorem 1 (all primes): $v_\ell(c_n)\ge n\tau_\ell$ with equality iff $s_\ell(n)=\ell-1$
   (odd $\ell$) or $n=2^j$ ($\ell=2$); first slope $\sigma_\ell$; Newton polygon is the ray
   $y=\sigma_\ell x$; hence Question 2 of the note is settled and the note's "subsequent slopes"
   are truncation artefacts.
2. Corollary 1.1: $H_\ell(-n)=d_\ell^nB_n(1/d_\ell)$.
3. Corollary 1.2: analyticity and zero-freeness on $|s|_\ell<\ell^{\tau_\ell}$,
   $H_\ell(\mathbb Z_\ell)\subset1+\ell\mathbb Z_\ell$, radius of convergence $\ell^{\tau_\ell}$.
4. Formula (3.1): $p$-adic convergence of finite-level averages with error valuation $\ge k-1$
   for every prime $\ell$.
5. Theorem 2: non-convergence of normalised prime sums for every $s\ne0$, and non-existence of
   the discrepancy measure (non-constant continuous test functions).
6. Proposition 3: finite-sieve $p$-adic $L$-functions degenerate to $0$.
7. Proposition 4: failure of the naive multiplicative Euler product, with explicit counterexample
   $(\ell,s)=(3,1)$ modulo $3^{12}$.

**Computed.**
* Exact verification of Theorem 1 for $\ell\le31$ (see list), $N$ up to 120; tables of
  $v_\ell(c_n)$.
* Exact values $H_\ell(-n)\bmod\ell^{12}$ for $\ell=2,3,5,7$, $n\le7$.
* Convergence tables for $A_k^{\rm pr}$; zero-freeness checks; prime-sum fluctuation data.
* Independent finite-average computation of Taylor coefficients.

**Open.**
* Existence of any canonical renormalised p-adic prime zeta $P_\ell$ (candidate 1 of the note:
  a p-adic finite part at $s=1$): no construction is known; Theorems 2 and Proposition 3 rule out
  the two naive routes (normalised limits, finite-sieve interpolation). A construction would need
  a new idea or additional arithmetic input (e.g. $\ell$-adic equidistribution of primes in
  arithmetic progressions, which is far beyond current unconditional results).
* The exact zero distribution of the analytic continuation of $H_\ell$ outside its disc of
  convergence $|s|_\ell<\ell^{\tau_\ell}$: Theorem 1 shows $H_\ell$ is zero-free on the disc of
  convergence and that all Newton slopes equal $\tau_\ell$; the boundary circle
  $|s|_\ell=\ell^{\tau_\ell}$ is where zeros (if any) must accumulate.
* Relations between $H_\ell$ and the Kubota–Leopoldt p-adic zeta function: $H_\ell$ is the
  Mellin transform of the Haar measure on $1+d_\ell\mathbb Z_\ell$, whereas the Kubota–Leopoldt
  function is the Mellin transform of the Mazur measure; they are different objects (different
  moment sequences: $H_\ell(-n)=d_\ell^nB_n(1/d_\ell)$ versus $(1-\ell^{n-1})B_n$ up to
  conventions). A precise comparison of their Iwasawa power series is not established here.
* The p-adic primon gas (Question 4 of the note): for finite $S$ the product
  $\prod_{p\in S}(1-zp^{-s})^{-1}$ is rational in $z$; as $S\to$ all primes it diverges
  termwise (already at order $z$), and no canonical regularisation is known.

---

## 9. What is a p-adic analogue, what is new, what fails

**Analogue.** $H_\ell(s)=\int_{U_\ell}x^{-s}d\mu_{\rm Haar}(x)$ is the p-adic Mellin transform of
the p-adic circle $U_\ell=1+d_\ell\mathbb Z_\ell$; the characters $s\in\mathbb Z_\ell$ replace
the momentum index $k\in\mathbb Z$ of $S^1(L)$; the Newton polygon of $H_\ell$ replaces the
pole/zero structure of the archimedean spectral zeta $2R^{2s}\zeta(2s)$; $H_\ell(-n)$ replaces
$\zeta(-2n)$; the finite-level averages $A_k^{\rm pr}$ are the partition functions of the
finite circles $U_\ell/(1+\ell^k\mathbb Z_\ell)$.

**New.**
* The exact valuation theorem (Theorem 1), including the equality set
  $\{s_\ell(n)=\ell-1\}$ / $\{2^j\}$ and the conclusion that the Newton polygon is a single ray.
  This answers Question 2 of the note for all primes and corrects the "subsequent slopes" of the
  note (truncation artefacts).
* The zero-freeness on $|s|_\ell<\ell^{\tau_\ell}$ and the exact values
  $H_\ell(-n)=d_\ell^nB_n(1/d_\ell)$.
* The non-convergence theorem (Theorem 2) and the non-existence of the discrepancy measure.
* The degeneration of the finite-sieve $p$-adic $L$-functions (Proposition 3).
* The explicit failure of the naive multiplicative Euler product (Proposition 4) with its
  $p$-adic Jacobian explanation.

**Fails / has no p-adic counterpart.**
* No Euler product and no change-of-variables formula for $H_\ell$; the Volkenborn functional is
  not a bounded measure on $C(\mathbb Z_\ell)$ and is not dilation invariant.
* No canonical p-adic renormalisation of $P(s)=\sum_pp^{-s}$ is known; normalised limits and
  finite-sieve interpolations both fail.
* The archimedean trivial zeros and the pole at $s=1/2$ have no direct p-adic analogue: $H_\ell$
  is analytic and zero-free on $\mathbb Z_\ell$.

---

## References (local)

* `results/padic_prime_zeta_note.md` (working note; Question 2, 3, 4, 5).
* `results/padic_prime_checks.py`, `results/padic_prime_checks.txt`.
* `results/kk_findings/primetower_deep_dive/report.md` §4–§5.
* Standard background: von Staudt–Clausen (Mathlib `Bernoulli.vonStaudt_clausen`), Legendre's
  formula, Faulhaber's formula, Kubota–Leopoldt p-adic $L$-functions.

## Files

* `report.md` — this report.
* `verify_all.py`, `out_verify.txt` — certified computations and transcript.
* `fast_coeffs.py` — modular computation of $c_n$ via (2.2) with tail control.
* `independent_check.py` — independent finite-average check.
* `primes_nonconv.py` — prime-sum fluctuation data.
* `make_figure.py`, `newton_polygons.png` — Newton polygon figure.
* `lean_check.lean` — Lean 4 + Mathlib formalisation of the von Staudt–Clausen valuation lemmas.
