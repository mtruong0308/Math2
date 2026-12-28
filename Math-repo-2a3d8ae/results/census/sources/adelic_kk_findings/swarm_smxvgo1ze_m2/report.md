# $p$-adic interpolation of Kaluza--Klein spectra: local analytic heat traces and global obstructions

**Member m2, swarm `smxvgo1ze`, direction d2 (p-adic interpolation).**
Directory: `.ultramath/smxvgo1ze/m2/`.

**Files.** This report; exact/symbolic checks `checks_local_exact.py`, `checks_level.py`,
`checks_global.py`; PARI/GP checks `checks_padic.py`; saved outputs
`out_local_exact.txt`, `out_level.txt`, `out_global.txt`, `out_padic.txt`.

---

## 0. Executive summary and ledger

We study whether the local compact $p$-adic circle zetas, the multiplicative adelic
Kaluza--Klein (KK) zeta on $C_{\mathbb Q}^1$, and the corresponding heat traces can be
$p$-adically interpolated.  There are two sharply different answers.

* **Positive local theorem (Theorem 1).**  For $p$ prime and $\alpha\in\mathbb Z_{>0}$,
  the compact-circle heat trace
  $$\Theta_p(t)=1+\sum_{r\ge1}(p-1)p^{r-1}e^{-t p^{\alpha r}}$$
  has a canonical $p$-adic analytic meaning on the disk
  $D_p=\{t\in\mathbb C_p:\ v_p(t)>1/(p-1)-\alpha\}$ of radius
  $\varrho_p=p^{\alpha-1/(p-1)}$:
  $$\Theta_p(t)=\sum_{r\ge1}(p-1)p^{r-1}\bigl(e^{-t p^{\alpha r}}-1\bigr)
  =\sum_{n\ge1}(-1)^n\zeta_{\alpha,p}(-n)\frac{t^n}{n!}.$$
  The Taylor coefficients satisfy
  $$v_p\!\left(\frac{(-1)^n\zeta_{\alpha,p}(-n)}{n!}\right)
  =\alpha n-v_p(n!)=\left(\alpha-\frac1{p-1}\right)n+\frac{s_p(n)}{p-1},$$
  so the radius is exactly $\varrho_p$; the series diverges at every boundary point.
  At $t=0$ one has $\Theta_p(0)=0$ (the divergent multiplicity sum
  $1+\sum_r(p-1)p^{r-1}$ equals $0$ in $\mathbb Q_p$), and the zero is simple.
  If $\alpha>1/(p-1)$ (in particular for the quadratic case $\alpha=2$), then
  $p^{-\alpha}\Theta_p(t)/t$ is a unit on $|t|_p\le1$ (i.e.
  $v_p(\Theta_p(t)/t)=\alpha$); hence $\Theta_p$ has exactly one zero in
  $\mathbb Z_p$, at $t=0$.  Finite-level traces converge uniformly on compact subsets:
  $\Theta_{p,n}(t)\to\Theta_p(t)$ and $\Theta_{p,n}(0)=p^n\to0$.  There is an exact
  dilation identity
  $$\Theta_p(t)=p\,\Theta_p(p^\alpha t)+(p-1)\bigl(e^{-t p^\alpha}-1\bigr).$$

* **Sharp local level-variable theorem (Theorem 2).**  The finite-level spectral zeta
  $n\mapsto\zeta_{\alpha,n}(s)$ extends continuously to $n\in\mathbb Z_p$ if and only if
  $\alpha s=1$ (then $\zeta_{\alpha,n}(1/\alpha)=(p-1)n/p$, with Mahler expansion
  $\frac{p-1}{p}\binom n1$).  For every other $s$ (with $\alpha s\in\mathbb Z$) the
  increments along $n_j=n_0+p^j$ have finite nonzero or divergent $p$-adic valuation, and
  no nonzero continuous weight $w(n)$ makes $w(n)\zeta_{\alpha,n}(s)$ continuous.
  Likewise, for every fixed $t\in D_p$, the finite-level heat trace
  $n\mapsto\Theta_{p,n}(t)$ admits no continuous extension to $\mathbb Z_p$;
  again no nonzero continuous weight cures this.

* **Global pole wall (Theorem 3).**  Let $F(z)=\zeta(z-1)/\zeta(z)^2$ and
  $Z_R(s)=R^{2s}(F(2s)-1)$ be the multiplicative adelic $C_{\mathbb Q}^1$ zeta of
  `smxvenfuf/m3`.  Then
  $$F(0)=-\frac13,\qquad
  F(-m)=\begin{cases}
  0\ \text{(simple)},&m\ge1\text{ odd},\\
  \text{double pole},&m\ge2\text{ even}.
  \end{cases}$$
  Consequently $Z_R(s)$ has a double pole at every $s=-n$ ($n\ge1$).  Since the negative
  integers are dense in $\mathbb Z_p$ for every prime $p$, and since $-p^j\to0$ in
  $\mathbb Z_p$ are all poles while $Z_R(0)=-4/3$ is finite, there is **no** open subset
  of $\mathbb Z_p$ on which $Z_R$ extends p-adically meromorphically, and no continuous
  p-adic interpolation of its values at negative integers exists (for any prime $p$).
  This obstruction is independent of Kubota--Leopoldt and survives multiplication by any
  nonzero meromorphic weight.

* **Global heat-trace and moment divergence (Theorem 4).**  For the multiplicative adelic
  KK operator $\Delta_R$ on $C_{\mathbb Q}^1$ (eigenvalues $N_\chi^2/R^2$, primitive
  Dirichlet characters $\chi$), the p-adic heat trace
  $\Theta_{\mathrm{ad},R}(t)=1+\sum_{f\ge2}P(f)e^{-tf^2/R^2}$ and the moments
  $M_n=R^{-2n}\sum_{f\ge2}P(f)f^{2n}$ diverge in $\mathbb C_p$ for every $t$ in the
  nominal exponential domain and every $n\ge0$.  The reason is that for every prime $q$
  with $q\equiv1\pmod p$ (infinitely many by Dirichlet), $P(q)=q-2$ and $q$ are
  $p$-adic units, so the corresponding terms do not tend to $0$.  This is the exact
  contrast with the local decay $v_p((p-1)p^{r-1})=r-1$ in Theorem 1.

* **Kubota--Leopoldt and the universal Euler-factor discontinuity (Theorem 5).**  For
  odd $\ell$ and $k\in\mathbb Z_{\le0}$, putting $k_j=k-(\ell-1)\ell^j\to k$ in
  $\mathbb Z_\ell$, one has
  $$\zeta(k_j)\longrightarrow (1-\ell^{-k})\zeta(k)\qquad\text{in }\mathbb Q_\ell.$$
  For negative odd $k$, $\zeta(k)\ne0$ and $1-\ell^{-k}\ne1$, so $\zeta$ is
  discontinuous at every negative odd integer; at $k=0$ the limit is $0\ne\zeta(0)=-1/2$.
  Only the Euler-factor-corrected values $(1-\ell^{-k})\zeta(k)$ on a fixed progression
  $k\equiv r\pmod{\ell-1}$ interpolate, by the Kubota--Leopoldt function
  $L_\ell(s,\omega^{1-r})$.  The correction factor itself is discontinuous, which explains
  why no literal global Euler product can inherit Kubota--Leopoldt interpolation.

| Item | Status |
|---|---|
| Theorem 1: local p-adic analytic heat trace, exact radius/natural boundary, Taylor coefficients, functional equation, zero location | Proved; certified numerically (`checks_local_exact.py`, `checks_padic.py`) |
| Theorem 2: level interpolation criterion; weight obstruction; heat-trace level non-interpolation | Proved; certified (`checks_level.py`) |
| Theorem 3: trivial-zero parity wall for $F$ and dense pole wall for $Z_R$ | Proved; certified (`checks_global.py`) |
| Theorem 4: p-adic divergence of global adelic heat trace and moments | Proved using Dirichlet primes; certified units |
| Theorem 5: universal Euler-factor discontinuity of $\zeta$ at negative integers | Proved from Kubota--Leopoldt interpolation; certified Bernoulli calculations |
| Standard input: Kubota--Leopoldt interpolation formula | Cited standard theorem; normalization checked numerically |
| Prime-restricted tower $P(s)$ | Known from `smxvday9w/m2`; cited, not reproved |
| Additive adelic model | Known from `smxveokvc/m8`; cited, not reproved |
| Renormalised restricted products | Studied by direction d1 (`m8` of this swarm); not duplicated here |

---

## 1. Conventions and standard inputs

### 1.1 Local compact-circle KK data

For a prime $p$ and $\alpha>0$, let $D_{\alpha}$ be the compact-group Vladimirov
fractional Laplacian on $L^2(\mathbb Z_p)$ with Fourier multiplier
$|\xi|_p^\alpha$ on the dual $\widehat{\mathbb Z_p}=\mathbb Q_p/\mathbb Z_p$.
By `smxvenfuf/m2`, Theorem 1, its spectrum is
$$\sigma(D_\alpha)=\{0\}\cup\{p^{\alpha r}:r\ge1\},\qquad
\dim\ker(D_\alpha-p^{\alpha r}\mathbf 1)=(p-1)p^{r-1}.$$
For p-adic analytic statements we take $\alpha\in\mathbb Z_{>0}$ (as in the exact
arithmetic parts of `smxvenfuf/m2`), so that $p^{\alpha r}\in\mathbb Q$.  The reduced
spectral zeta is
$$\zeta_{\alpha,p}(s)=\sum_{r\ge1}(p-1)p^{r-1}p^{-\alpha r s}
=\frac{p-1}{p^{\alpha s}-p},$$
and at negative integers $s=-n$,
$$\zeta_{\alpha,p}(-n)=\sum_{r\ge1}(p-1)p^{r-1}p^{\alpha rn}
=\frac{(p-1)p^{\alpha n}}{1-p^{\alpha n+1}}
\in\mathbb Q.$$

### 1.2 The $p$-adic exponential

Let $v_p$ be the normalized valuation on $\mathbb C_p$.  Recall that
$$\exp(z)=\sum_{n\ge0}\frac{z^n}{n!}$$
converges absolutely for $v_p(z)>1/(p-1)$.  We use Legendre's formula
$$v_p(n!)=\frac{n-s_p(n)}{p-1},$$
where $s_p(n)$ is the sum of the base-$p$ digits of $n$.  For
$v_p(z)>1/(p-1)$ and $n\ge2$,
$$v_p\!\left(\frac{z^n}{n!}\right)
=n v_p(z)-\frac{n-s_p(n)}{p-1}
=v_p(z)+(n-1)\left(v_p(z)-\frac1{p-1}\right)+\frac{s_p(n)-1}{p-1}>v_p(z),$$
so
$$v_p(e^z-1)=v_p(z),\qquad v_p(e^z)=0. \tag{1.1}$$
The addition formula $e^{z+w}=e^ze^w$ holds whenever all three exponentials converge
(absolute convergence of the binomial series).

### 1.3 Multiplicative adelic KK zeta

Let $C_{\mathbb Q}^1\subset\mathbb A_{\mathbb Q}^\times/\mathbb Q^\times$ be the compact
norm-one idele class group.  By `smxvenfuf/m3`, Proposition 1.1,
$\widehat{C_{\mathbb Q}^1}$ is the discrete group of primitive Dirichlet characters
$\chi$, with conductor $N_\chi$.  The operator $\Delta_R$ on $L^2(C_{\mathbb Q}^1)$ has
$$\Delta_R\chi=\begin{cases}0,&\chi=1,\\ N_\chi^2/R^2\,\chi,&\chi\ne1,\end{cases}$$
and conductor multiplicities
$$P(f)=\#\{\chi\text{ primitive}:N_\chi=f\}=\sum_{d\mid f}\mu(f/d)\varphi(d),\qquad
P(p)=p-2,\quad P(p^k)=p^{k-2}(p-1)^2\ (k\ge2). \tag{1.2}$$
The spectral zeta is (`smxvenfuf/m3`, Theorem 3.1)
$$Z_R(s)=\sum_{\chi\ne1}\left(\frac{N_\chi^2}{R^2}\right)^{-s}
=R^{2s}\left(\frac{\zeta(2s-1)}{\zeta(2s)^2}-1\right). \tag{1.3}$$
We write
$$F(z):=\frac{\zeta(z-1)}{\zeta(z)^2}=\sum_{f\ge1}P(f)f^{-z},\qquad
Z_R(s)=R^{2s}\bigl(F(2s)-1\bigr). \tag{1.4}$$

### 1.4 Standard classical and p-adic inputs

We use the standard meromorphic continuation of $\zeta$, its simple pole at $s=1$,
the trivial zeros at $s=-2,-4,\dots$, the values $\zeta(0)=-1/2$, $\zeta(-1)=-1/12$
and
$$\zeta(-m)=\frac{(-1)^m B_{m+1}}{m+1}\quad(m\ge0),\qquad B_{2k}\ne0\quad(k\ge1), \tag{1.5}$$
with the Bernoulli convention $B_1=-1/2$.  In particular, $\zeta$ has simple zeros at
$-2,-4,\dots$ and is nonzero at negative odd integers.

For Theorem 5 we use the following standard form of the Kubota--Leopoldt theorem
(odd prime $\ell$): for every primitive even Dirichlet character $\chi$
($\chi(-1)=1$) there is a continuous function $L_\ell(\cdot,\chi)$ on
$\mathbb Z_\ell$, meromorphic on $\mathbb Z_\ell$ with at most a simple pole at $s=1$
(when $\chi=1$), such that for all integers $n\ge1$
$$L_\ell(1-n,\chi)=
\bigl(1-\chi\omega^{-n}(\ell)\ell^{n-1}\bigr)\,
L(1-n,\chi\omega^{-n}), \tag{1.6}$$
where $\omega$ is the Teichmüller character mod $\ell$.  (This is the standard
interpolation formula; see e.g. Washington, *Introduction to Cyclotomic Fields*,
Chapter 5.  We use only $\chi=\omega^{1-r}$ with $r$ odd, which is even, and values at
negative integers $1-n\le-1$ away from $s=1$.)

We use Dirichlet's theorem on primes in arithmetic progressions for Theorem 4.

---

## 2. The local compact-circle heat trace is p-adically analytic

### 2.1 Borel resummation of the spectral zeta values

The local spectral zeta cannot be interpolated in its spectral variable $s$
(`smxvenfuf/m2`, Theorem 9: along $m+p^j\to m$ in $\mathbb Q_p$,
$\zeta_{\alpha,p}(m+p^j)\to-(p-1)/p\ne\zeta_{\alpha,p}(m)$).  Nevertheless, its values at
the *negative* integers have exponential type divisible by $p^{\alpha n}$, and their
exponential generating function converges $p$-adically.

**Theorem 1 (local p-adic heat trace).**
Let $p$ be prime, $\alpha\in\mathbb Z_{>0}$, and let
$$D_p:=\left\{t\in\mathbb C_p:\ v_p(t)>\frac1{p-1}-\alpha\right\},\qquad
\varrho_p:=p^{\alpha-1/(p-1)}\quad
(\text{so }D_p=\{|t|_p<\varrho_p\}).$$
Define
$$\Theta_p(t):=1+\sum_{r\ge1}(p-1)p^{r-1}e^{-t p^{\alpha r}} \tag{2.1}$$
where $e^z=\exp(z)$ is the $p$-adic exponential.  Then:

1. **Convergence and analyticity.**  For every $t\in D_p$, all exponentials in (2.1)
   converge and the series converges absolutely, uniformly on compact subsets of $D_p$;
   in particular $\Theta_p$ is $p$-adic analytic on $D_p$.  Moreover
   $$\Theta_p(t)=\sum_{r\ge1}(p-1)p^{r-1}\bigl(e^{-t p^{\alpha r}}-1\bigr)
   \in\mathbb Q\langle t\rangle_{\text{loc}}, \tag{2.2}$$
   and
   $$\Theta_p(t)=\sum_{n\ge1}(-1)^n\,\frac{\zeta_{\alpha,p}(-n)}{n!}\,t^n,
   \qquad t\in D_p. \tag{2.3}$$
2. **Exact radius and boundary.**  With
   $$a_n:=(-1)^n\frac{\zeta_{\alpha,p}(-n)}{n!}, \tag{2.4}$$
   one has
   $$v_p(a_n)=\alpha n-v_p(n!)
   =\left(\alpha-\frac1{p-1}\right)n+\frac{s_p(n)}{p-1}. \tag{2.5}$$
   Hence the radius of convergence of (2.3) is exactly
   $$\varrho_p= p^{\alpha-1/(p-1)}.$$
   At every boundary point $|t|_p=\varrho_p$ the series (2.3) diverges: the term with
   $n=p^j$ has valuation $1/(p-1)$ and does not tend to $0$.
3. **Value and zero at the origin.**  The $p$-adic value at $t=0$ is
   $$\Theta_p(0)=0, \tag{2.6}$$
   and the zero is simple:
   $$a_1=- \zeta_{\alpha,p}(-1)=\frac{(p-1)p^\alpha}{p^{\alpha+1}-1}\ne0. \tag{2.7}$$
   If $\alpha>1/(p-1)$ (in particular for $\alpha=2$ and every $p$), then
   $$v_p\!\left(\frac{\Theta_p(t)}{t}\right)=\alpha
   \qquad\text{for all }|t|_p\le1, \tag{2.8}$$
   so $t=0$ is the unique zero of $\Theta_p$ in $\mathbb Z_p$ (indeed
   $|\Theta_p(t)|_p=p^{-\alpha}|t|_p$ on $\mathbb Z_p$).
4. **Dilation identity.**  For $t\in D_p$,
   $$\Theta_p(t)=p\,\Theta_p(p^\alpha t)+(p-1)\bigl(e^{-t p^\alpha}-1\bigr). \tag{2.9}$$
5. **Finite-level convergence.**  Put
   $$\Theta_{p,n}(t):=1+\sum_{r=1}^n(p-1)p^{r-1}e^{-t p^{\alpha r}}
   \qquad(n\ge1). \tag{2.10}$$
   Then $\Theta_{p,n}\to\Theta_p$ uniformly on compact subsets of $D_p$.  At $t=0$,
   $$\Theta_{p,n}(0)=1+\sum_{r=1}^n(p-1)p^{r-1}=p^n\longrightarrow0
   \qquad\text{in }\mathbb Q_p, \tag{2.11}$$
   while $\Theta_p(0)=0$.  For every fixed integer $k\ge0$,
   $$\zeta_{\alpha,n}(-k)\longrightarrow\zeta_{\alpha,p}(-k)\quad\text{in }\mathbb Q_p,
   \qquad
   v_p\!\bigl(\zeta_{\alpha,p}(-k)-\zeta_{\alpha,n}(-k)\bigr)
   =(1+\alpha k)(n+1)-1. \tag{2.12}$$

**Proof.**
*1.* For $r\ge1$ and $t\in D_p$,
$$v_p(-t p^{\alpha r})=v_p(t)+\alpha r> \frac1{p-1}-\alpha+\alpha r\ge\frac1{p-1},$$
so each exponential converges.  By (1.1),
$v_p(e^{-t p^{\alpha r}}-1)=v_p(t)+\alpha r$.  Therefore
$$v_p\!\bigl((p-1)p^{r-1}(e^{-t p^{\alpha r}}-1)\bigr)
=r-1+v_p(t)+\alpha r=(\alpha+1)r-1+v_p(t)\longrightarrow+\infty. \tag{2.13}$$
This proves absolute convergence of (2.2) and uniform convergence on compacta (the
bound is uniform when $v_p(t)$ is bounded below on a compactum).

The geometric series
$$1+\sum_{r\ge1}(p-1)p^{r-1}
=1+\frac{p-1}{1-p}=0 \quad\text{in }\mathbb Q_p \tag{2.14}$$
justifies replacing $1+\sum m_r e^{-t\lambda_r}$ by
$\sum m_r(e^{-t\lambda_r}-1)$; it is the $p$-adic regularization of the infinite
dimension.

To obtain (2.3), expand each exponential and sum over $r$.  Absolute convergence of the
double series follows from (2.13) and the exponential estimates; explicitly, for
$t\in D_p$ and $R\ge1$,
$$\sum_{r\ge1}\sum_{n\ge1}
\left|(p-1)p^{r-1}\frac{(-t p^{\alpha r})^n}{n!}\right|_p
=\sum_{r\ge1}\sum_{n\ge1}
p^{-[(\alpha n+1)r-1+n v_p(t)-v_p(n!)]}<\infty$$
because $(\alpha+v_p(t)-1/(p-1))n\to+\infty$ (the terms in $r$ form a geometric series
with ratio $p^{-(\alpha n+1)}$).  The inner sum is
$$\sum_{r\ge1}(p-1)p^{r-1+\alpha r n}
=(p-1)p^{-1}\frac{p^{1+\alpha n}}{1-p^{1+\alpha n}}
=\frac{(p-1)p^{\alpha n}}{1-p^{\alpha n+1}}
=\zeta_{\alpha,p}(-n). \tag{2.15}$$
This gives (2.3).

*2.* The first equality in (2.5) follows from (2.15) and
$v_p(n!)^{-1}=-v_p(n!)$; the second is Legendre's formula.  Hence
$$\lim_{n\to\infty}\frac{v_p(a_n)}n
=\alpha-\frac1{p-1},\qquad
\liminf_{n\to\infty}\frac{v_p(a_n)}n
=\alpha-\frac1{p-1},$$
because $0\le s_p(n)\le (p-1)(\lfloor\log_p n\rfloor+1)=o(n)$.  The $p$-adic
Cauchy--Hadamard formula gives radius $\varrho_p$.  On the boundary
$v_p(t)=1/(p-1)-\alpha$,
$$v_p(a_n t^n)
=\left(\alpha-\frac1{p-1}\right)n+\frac{s_p(n)}{p-1}
+n\left(\frac1{p-1}-\alpha\right)
=\frac{s_p(n)}{p-1}.$$
For $n=p^j$ this equals $1/(p-1)>0$ for every $j$, so the general term has absolute
value $p^{-1/(p-1)}\ne0$ along that subsequence and cannot tend to $0$.  Thus the series
diverges at every boundary point.

*3.* Formula (2.6) is (2.14).  From (2.3),
$a_1=-\zeta_{\alpha,p}(-1)=(p-1)p^\alpha/(p^{\alpha+1}-1)\ne0$, proving simplicity.
If $\alpha>1/(p-1)$, then for $n\ge2$,
$$v_p(a_n)-v_p(a_1)
=\left(\alpha-\frac1{p-1}\right)(n-1)+\frac{s_p(n)-1}{p-1}>0. \tag{2.16}$$
For $|t|_p\le1$,
$$\frac{\Theta_p(t)}{t}=a_1+\sum_{n\ge2}a_n t^{n-1},$$
and every summand in the tail has valuation
$v_p(a_n)+(n-1)v_p(t)\ge v_p(a_n)>v_p(a_1)$.  In a non-archimedean field the sum has
the valuation of the unique smallest term, so $v_p(\Theta_p(t)/t)=v_p(a_1)=\alpha$.
This proves (2.8) and the zero assertion.

*4.* Using (2.1),
$$\begin{aligned}
p\,\Theta_p(p^\alpha t)+(p-1)(e^{-t p^\alpha}-1)
&=p+\sum_{r\ge1}(p-1)p^{r}e^{-t p^{\alpha(r+1)}}+(p-1)e^{-tp^\alpha}-(p-1)\\
&=1+(p-1)e^{-tp^\alpha}
 +\sum_{s\ge2}(p-1)p^{s-1}e^{-t p^{\alpha s}}
=\Theta_p(t).
\end{aligned}$$
(The transformation $s=r+1$ is legitimate by absolute convergence.)

*5.* For $t\in D_p$ and $r>n$,
$v_p((p-1)p^{r-1}(e^{-tp^{\alpha r}}-1))=(\alpha+1)r-1+v_p(t)\to+\infty$
uniformly on compacta, so $\Theta_{p,n}\to\Theta_p$ uniformly.  Equation (2.11) is the
finite geometric sum.  For (2.12), write
$$\zeta_{\alpha,p}(-k)-\zeta_{\alpha,n}(-k)
=\sum_{r>n}(p-1)p^{r-1+\alpha rk};$$
the summands have strictly increasing valuations $(1+\alpha k)r-1$, so the sum has the
valuation of its first term, $(1+\alpha k)(n+1)-1$.  $\square$

**Remark 1.1 (Borel summation interpretation).**  Theorem 1 says that although
$n\mapsto\zeta_{\alpha,p}(-n)$ is not $p$-adically continuous (`smxvenfuf/m2`,
Theorem 9), its exponential generating function (Borel transform) is analytic on a
substantial disk.  The growth $v_p(\zeta_{\alpha,p}(-n))=\alpha n$ exactly compensates
the factorial denominators $v_p(n!)\sim n/(p-1)$, leaving the radius
$p^{\alpha-1/(p-1)}$.  For $\alpha=2$ the disk contains $\mathbb Z_p$ and
$|\Theta_p(t)|_p=p^{-2}|t|_p$ on $\mathbb Z_p$.

**Remark 1.2 (comparison with the real circle).**  On the real circle
$S^1(R)=\mathbb R/2\pi R\mathbb Z$, the heat trace
$\Theta_R(t)=\sum_{k\in\mathbb Z}e^{-t k^2/R^2}$ is a Jacobi theta function, analytic
for $\Re t>0$ and with a $t\leftrightarrow1/t$ modular transformation.  The $p$-adic
local trace (2.1) is instead analytic on the disk $|t|_p<\varrho_p$ and obeys the
dilation identity (2.9) in $t\mapsto p^\alpha t$, reflecting the geometric eigenvalue
tower $p^{\alpha r}$.  No canonical comparison of the real values $e^{-t}$ with
$p$-adic exponentials is asserted; Theorem 1 is a $p$-adic analytic continuation of the
*spectral data* (the moments $\zeta_{\alpha,p}(-n)$).

---

## 3. Interpolation in the level variable $n$

The finite-level zeta and heat trace are functions of the truncation level $n\ge1$.
We ask whether the sequence $n\mapsto\zeta_{\alpha,n}(s)$ or
$n\mapsto\Theta_{p,n}(t)$ can be extended to a continuous function on
$\mathbb Z_p$ (or after multiplication by a continuous weight).

**Theorem 2 (level-variable dichotomy).**
Let $p$ be prime and $\alpha\in\mathbb Z_{>0}$.

(a) Let $s$ satisfy $\alpha s\in\mathbb Z$.  Then the sequence
$$S_n(s):=\zeta_{\alpha,n}(s)=\sum_{r=1}^n(p-1)p^{r-1-\alpha r s}
\qquad(n\ge1),\qquad S_0(s):=0,$$
extends to a continuous function on $\mathbb Z_p$ if and only if $\alpha s=1$.  In that
case
$$S_n(1/\alpha)=\frac{p-1}{p}\,n, \tag{3.1}$$
and the unique continuous extension is
$$f(n)=\frac{p-1}{p}\,n,\qquad
f(n)=\frac{p-1}{p}\binom n1 \tag{3.2}$$
(Mahler expansion with $c_0=0$, $c_1=(p-1)/p$, $c_k=0$ for $k\ge2$).  For
$\alpha s\ne1$, at every $n_0\in\mathbb Z_{\ge0}$ the increments along
$n_j=n_0+p^j$ have the following valuations, writing $\beta:=1-\alpha s\in\mathbb Z$:
$$v_p\bigl(S_{n_0+p^j}(s)-S_{n_0}(s)\bigr)
=\begin{cases}
\beta(n_0+1)-1,&\beta>0,\\
\beta(n_0+p^j)-1\to-\infty,&\beta<0,\\
j-1\to+\infty,&\beta=0.
\end{cases} \tag{3.3}$$
Thus for $\beta\ne0$ the sequence is nowhere continuous on $\mathbb Z_{\ge0}$.

(b) For every fixed $t\in D_p$ (including $t=0$), the sequence
$n\mapsto\Theta_{p,n}(t)$ admits no continuous extension to $\mathbb Z_p$; indeed it is
discontinuous at every $n_0\in\mathbb Z_{\ge0}$.  For $t\ne0$ and $n_j=n_0+p^j$,
$$v_p\bigl(\Theta_{p,n_0+p^j}(t)-\Theta_{p,n_0}(t)\bigr)
=(\alpha+1)(n_0+1)-1+v_p(t), \tag{3.4}$$
independent of $j$; for $t=0$,
$$v_p\bigl(\Theta_{p,n_0+p^j}(0)-\Theta_{p,n_0}(0)\bigr)=n_0. \tag{3.5}$$

(c) **Weight obstruction.**  Let $U\subset\mathbb Z_p$ be a nonempty open set and
$w:U\to\mathbb Q_p$ continuous.
* If $s$ satisfies $\alpha s\in\mathbb Z$ and $\alpha s\ne1$, and if
  $n\mapsto w(n)S_n(s)$ ($n\in U\cap\mathbb Z_{\ge1}$) has a continuous extension to
  $U$, then $w\equiv0$ on $U$.
* For every fixed $t\in D_p$, if $n\mapsto w(n)\Theta_{p,n}(t)$ has a continuous
  extension to $U$, then $w\equiv0$ on $U$.

**Proof.**
(a) Write $c_r=(p-1)p^{r-1-\alpha r s}=(p-1)p^{\beta r-1}$, so
$v_p(c_r)=\beta r-1$.  For a block $r=n_0+1,\dots,n_0+p^j$:
* if $\beta>0$, the valuations $\beta r-1$ strictly increase, so the unique minimum is
  at $r=n_0+1$, giving $\beta(n_0+1)-1$;
* if $\beta<0$, they strictly decrease, so the unique minimum is at $r=n_0+p^j$, giving
  $\beta(n_0+p^j)-1\to-\infty$;
* if $\beta=0$, every term equals $(p-1)/p$ with valuation $-1$, and the sum of $p^j$
  such terms is $p^j(p-1)/p$, of valuation $j-1\to+\infty$.

When $\beta=0$ ($\alpha s=1$), $c_r=(p-1)/p$ for all $r$, so
$S_n=(p-1)n/p$, which extends continuously (indeed $\mathbb Q_p$-analytically) to
$n\in\mathbb Z_p$; its Mahler expansion is immediate since $\binom n1=n$.  When
$\beta\ne0$, the valuations (3.3) are finite (or tend to $-\infty$) as $j\to\infty$, so
the increments do not tend to $0$ and continuity fails at every $n_0$.

(b) For $t\in D_p$ and $r\ge1$, set
$a_r(t)=(p-1)p^{r-1}(e^{-tp^{\alpha r}}-1)$.  By (1.1) and (2.13),
$v_p(a_r(t))=(\alpha+1)r-1+v_p(t)$, which is strictly increasing in $r$.  Hence the
block sum $r=n_0+1,\dots,n_0+p^j$ has its unique minimum at $r=n_0+1$, proving (3.4).
For $t=0$, $\Theta_{p,n}(0)=p^n$, and
$p^{n_0+p^j}-p^{n_0}=p^{n_0}(p^{p^j}-1)$ has valuation $n_0$ because
$p^{p^j}-1\equiv-1\pmod p$ is a unit; this gives (3.5).  In both cases the increments do
not tend to $0$, so no continuity.

(c) Let $n_0\in U\cap\mathbb Z_{\ge0}$.  For large $j$, $n_j=n_0+p^j\in U$, so if
$wS$ extends continuously,
$$w(n_j)S_{n_j}\longrightarrow w(n_0)S_{n_0}
\quad\text{and}\quad w(n_j)\longrightarrow w(n_0). \tag{3.6}$$
For $\beta>0$, $S_n(s)$ converges $p$-adically as $n\to\infty$ (the terms
$c_r\to0$) to
$$S_\infty(s)=\sum_{r\ge1}(p-1)p^{\beta r-1}\ne S_{n_0}(s),$$
because $S_\infty-S_{n_0}$ is a convergent sum whose first term has valuation
$\beta(n_0+1)-1$ finite; hence (3.6) forces $w(n_0)=0$.  For $\beta<0$, the terms
$c_r$ grow in absolute value, so $S_{n_j}(s)$ is unbounded p-adically while
$w(n_j)\to w(n_0)$; if $w(n_0)\ne0$ then $w(n_j)S_{n_j}(s)$ cannot converge to the
finite value $w(n_0)S_{n_0}$; hence $w(n_0)=0$.  For $\Theta_{p,n}(t)$ with $t\ne0$,
the terms $a_r(t)\to0$ and $\Theta_p(t)-\Theta_{p,n_0}(t)$ has valuation
$(\alpha+1)(n_0+1)-1+v_p(t)$ finite, so the same argument gives $w(n_0)=0$.  For
$t=0$, $\Theta_{p,n}(0)=p^n\to0$ and $\Theta_{p,n_0}(0)=p^{n_0}\ne0$, so
$w(n_j)\Theta_{p,n_j}(0)\to0$ while continuity would require $w(n_0)p^{n_0}$, forcing
$w(n_0)=0$.  Since $U\cap\mathbb Z_{\ge0}$ is dense in $U$ and $w$ is continuous,
$w\equiv0$ on $U$.  $\square$

**Remark 2.1.**  Part (a) at $\alpha=1$, $s=1$ recovers Proposition 11 of
`smxvenfuf/m2`; Theorem 2 sharpens it to an iff statement and extends it to all
residue classes and to the heat trace.  Part (c) is the level-variable analogue of the
weight obstruction of `smxvenfuf/m2`, Theorem 9(c): a continuous weight cannot repair
the failure of level interpolation; it must vanish identically.

---

## 4. The global multiplicative adelic zeta: dense trivial-zero pole wall

We now pass to the multiplicative adelic KK zeta
$$Z_R(s)=R^{2s}\bigl(F(2s)-1\bigr),\qquad
F(z)=\frac{\zeta(z-1)}{\zeta(z)^2}. \tag{4.1}$$

**Theorem 3 (no p-adic interpolation of the multiplicative adelic zeta).**

1. At the negative integers,
   $$F(0)=-\frac13,\qquad
   F(-m)=\begin{cases}
   0\ \text{(simple zero)},&m\ge1\text{ odd},\\
   \text{double pole},&m\ge2\text{ even}.
   \end{cases} \tag{4.2}$$
   In particular, the negative even integers are double poles of $F$ and the negative
   odd integers are simple zeros of $F$.
2. The function $Z_R$ has a double pole at every $s=-n$ with $n\ge1$, and
   $$Z_R(0)=-\frac43. \tag{4.3}$$
3. Let $p$ be any prime.  No nonempty open subset of $\mathbb Z_p$ admits a meromorphic
   function agreeing with $Z_R(s)$ (or with $Z_R(s)/R^{2s}=F(2s)-1$) at all negative
   integers in that open set.  In particular, there is no $p$-adic meromorphic
   continuation of the multiplicative adelic KK zeta in the variable $s$.
4. The pedestal $F(z)$ itself has no meromorphic $p$-adic extension to any nonempty open
   subset of $\mathbb Z_p$ when $p$ is odd (negative even integers are dense in
   $\mathbb Z_p$).  For $p=2$, negative even integers are dense in $2\mathbb Z_2$, and
   the double poles accumulate at $0$ where $F(0)=-1/3$; on the odd component
   $1+2\mathbb Z_2$, $F$ vanishes at the dense set of negative odd integers, so the only
   continuous interpolant there is the zero function.
5. Multiplication by any nonzero $p$-adic meromorphic weight $w$ cannot remove the
   obstruction: on a connected domain $U\subset\mathbb Z_p$ where $w$ is meromorphic
   and not identically zero, its zeros are isolated, so there are negative integers
   $-n\in U$ with $w(-n)\ne0$ finite, and $wZ_R$ has a pole there.  A continuous
   weight $w$ not identically zero cannot vanish on the dense set of all negative
   integers either (otherwise $w\equiv0$), so again a pole remains; thus no nonzero
   weight (meromorphic or continuous) can turn $Z_R$ into a p-adically continuous
   interpolable function on $U$.

**Proof.**
For (1), use (1.5).  At $z=0$,
$$F(0)=\frac{\zeta(-1)}{\zeta(0)^2}=\frac{-1/12}{(-1/2)^2}=-\frac13.$$
For $m\ge1$:
* If $m$ is odd, then $z=-m$ is a negative odd integer, so $\zeta(-m)\ne0$, while
  $z-1=-m-1=-(m+1)$ is a negative even integer, so $\zeta(z-1)=0$ with a simple zero
  (trivial zeros of $\zeta$ are simple).  Since the denominator is nonzero at $z=-m$,
  $F$ has a simple zero.
* If $m\ge2$ is even, then $z=-m$ is a negative even integer, so $\zeta(-m)=0$ with a
  simple zero, hence $\zeta(z)^2$ has a double zero.  The numerator
  $\zeta(z-1)=\zeta(-m-1)$ is at a negative odd integer, hence nonzero.  Thus $F$ has a
  double pole.

For (2), put $z=2s$.  If $s=-n$ with $n\ge1$, then $z=-2n$ is a negative even integer,
so $F(2s)$ has a double pole by (4.2).  The factor $R^{2s}$ is finite and nonzero at
$s=-n$, so $Z_R(s)$ has a double pole; subtracting $1$ inside (4.1) is analytic and
cannot affect poles.  At $s=0$, $Z_R(0)=F(0)-1=-1/3-1=-4/3$.

For (3), the negative integers $s=-n$ are dense in $\mathbb Z_p$ for every prime $p$
(indeed the integers are dense in $\mathbb Z_p$, and for $p$ odd the negative even
integers are already dense because $2$ is a unit; for $p=2$ the sequence $s_j=-p^j\to0$
consists of negative integers).  Since every $s=-n$ ($n\ge1$) is a double pole, the
poles of $Z_R$ are dense in $\mathbb Z_p$.  A meromorphic function on a nonempty open
set has isolated poles (in a domain, poles form a discrete set), so no p-adic
meromorphic extension can agree with $Z_R$ at all negative integers in any open set.
Even more directly, $s_j=-p^j\to0$ in $\mathbb Z_p$ are double poles for every $j$,
whereas $Z_R(0)=-4/3$ is finite; thus $Z_R$ cannot even be continuous at $0$ after
assigning its finite value there.  The same argument applies to $F(2s)-1$ since the
factor $R^{2s}$ is a unit at $s=0$ (for $R\in\mathbb C_p^\times$).

For (4), for $p$ odd the set of negative even integers is dense in $\mathbb Z_p$ (step
$2$ is a unit), so every open subset contains double poles of $F$; no meromorphic
extension exists.  For $p=2$, negative even integers are dense in $2\mathbb Z_2$, and
$F(0)=-1/3$ is finite while $-2^{j+1}\to0$ are double poles; on $1+2\mathbb Z_2$,
negative odd integers are dense and $F=0$ on them, so a continuous extension must vanish
identically on that component.  This is the trivial zero interpolant and carries no
information about $F$.

For (5), if $w$ is meromorphic and nonzero on a connected domain, its zeros are
isolated; hence in every nonempty open set there are negative integers $s=-n$ with
$w(-n)\ne0$ and finite, and $wZ_R$ has a pole there because $Z_R$ has a double pole.
If $w$ is merely continuous and $w(s_0)\ne0$ at some point of $U$, choose a sequence of
negative integers $s_k\to s_0$ in $U$ (possible by density); $w(s_k)\to w(s_0)\ne0$,
so $w(s_k)Z_R(s_k)$ cannot tend to a finite limit while $w(s_0)Z_R(s_0)$ is finite if
$s_0=0$ or a regular point.  Thus no continuous weight nonzero anywhere can repair the
interpolation.  $\square$

**Remark 3.1 (why the local-circle base-$p$ obstruction is different).**  For the
local compact-circle zeta $\zeta_{\alpha,p}(s)=(p-1)/(p^{\alpha s}-p)$,
the interpolation obstruction in `smxvenfuf/m2` comes from the discontinuity of
$s\mapsto p^{\alpha s}$ at the same prime $p$ (the uniformizer appears as a base).
For $Z_R(s)$, the obstruction is arithmetic and independent of the local factor at the
interpolation prime: the archimedean trivial zeros of $\zeta(2s)$ and
$\zeta(2s-1)$ produce poles and zeros on two complementary parity classes of negative
integers, both dense in $\mathbb Z_p$.  This cannot be seen in any single local Euler
factor, and it is not removed by changing the scale $R$ or by multiplying by a
meromorphic weight.

---

## 5. Global adelic heat trace and moments diverge p-adically

The local heat trace of Theorem 1 converges because the multiplicities
$(p-1)p^{r-1}$ tend to $0$ $p$-adically.  The multiplicative adelic spectrum has the
opposite behavior.

**Theorem 4 (p-adic divergence of the global multiplicative heat trace and moments).**
Let $p$ be a prime and let $R\in\mathbb C_p^\times$.  Let
$$\Theta_{\mathrm{ad},R}(t):=1+\sum_{f\ge2}P(f)\,e^{-t f^2/R^2},
\qquad t\in\mathbb C_p, \tag{5.1}$$
whenever the exponentials are defined (a sufficient condition is
$v_p(t)>2v_p(R)+1/(p-1)$), and let
$$M_n:=\sum_{\chi\ne1}\left(\frac{N_\chi^2}{R^2}\right)^n
=R^{-2n}\sum_{f\ge2}P(f)f^{2n},\qquad n\ge0. \tag{5.2}$$
Then:

1. For every $t$ in the domain $v_p(t)>2v_p(R)+1/(p-1)$, the series (5.1) diverges in
   $\mathbb C_p$: its terms do not tend to $0$.
2. For every integer $n\ge0$, the moment series (5.2) diverges in $\mathbb C_p$: its
   terms do not tend to $0$.
3. Consequently there is no $p$-adic analytic (or even termwise convergent) adelic
   heat trace or moment generating function for the multiplicative $C_{\mathbb Q}^1$
   KK spectrum in the natural sense.

**Proof.**
By Dirichlet's theorem, for every prime $p$ there are infinitely many primes
$q\equiv1\pmod p$ (for $p=2$, all odd primes).  Fix such a prime $q\ne p$.  By (1.2),
$P(q)=q-2$.  Since $q\equiv1\pmod p$ and $q\ne p$, both $q$ and $q-2\equiv-1\pmod p$
are $p$-adic units.

For (1), let $v_p(t)>2v_p(R)+1/(p-1)$.  Then for every $f$ with $p\nmid f$
(and in particular for $f=q$),
$$v_p\!\left(-\frac{t q^2}{R^2}\right)=v_p(t)-2v_p(R)>\frac1{p-1},$$
so $e^{-tq^2/R^2}$ is defined and, by (1.1),
$$v_p\!\left(e^{-tq^2/R^2}-1\right)=v_p(t)-2v_p(R)>0.$$
Hence $e^{-tq^2/R^2}$ is a $p$-adic unit.  The corresponding term in (5.1) is
$$P(q)e^{-tq^2/R^2},\qquad
v_p\bigl(P(q)e^{-tq^2/R^2}\bigr)=v_p(P(q))+0=0.$$
Thus along the infinite sequence of primes $q\equiv1\pmod p$, the terms have absolute
value $1$ and do not tend to $0$.  Therefore the series diverges in $\mathbb C_p$.

For (2), for every such prime $q$,
$$v_p\!\left(\frac{P(q)q^{2n}}{R^{2n}}\right)
=v_p(P(q))+2n v_p(q)-2n v_p(R)=-2n v_p(R)<\infty, \tag{5.3}$$
so the terms have nonzero absolute value independent of $q$ and do not tend to $0$.
The series (5.2) diverges for every $n\ge0$.  (For $n=0$, this is
$\sum_{f\ge2}P(f)$, whose terms along the same primes are units.)  $\square$

**Remark 4.1 (character-by-character vs spectral sum).**  For each individual primitive
Dirichlet character $\chi$ (a point of the dual group $\widehat{C_{\mathbb Q}^1}$),
the Hecke $L$-values $L(1-n,\chi)$ admit Kubota--Leopoldt interpolation in the
character variable (Theorem 5 below).  Theorem 4 shows that summing these $p$-adic
$L$-functions over the spectrum with weights $N_\chi^{-2s}$ fails $p$-adically: the
conductor multiplicities $P(f)$ do not decay $p$-adically, in contrast to the local
multiplicities $(p-1)p^{r-1}$ of Theorem 1.  This is the precise sense in which the
global multiplicative adelic heat trace is not a $p$-adic object even though each local
factor and each individual $L$-function has $p$-adic meaning.

---

## 6. Kubota--Leopoldt and the universal Euler-factor discontinuity

A natural hope is to use the Kubota--Leopoldt interpolation of $\zeta$ at negative
integers to produce a positive global $p$-adic statement.  The next theorem shows
exactly what happens for the *literal* values $\zeta(k)$ (as opposed to the
Euler-factor-corrected values): the correction factor at the interpolation prime is
itself discontinuous, so literal $\zeta$ never interpolates continuously.

**Theorem 5 (universal Euler-factor discontinuity of $\zeta$).**
Let $\ell$ be an odd prime.  For $k\in\mathbb Z_{\le0}$ put
$$k_j:=k-(\ell-1)\ell^j\qquad(j\ge1),$$
so that $k_j\to k$ in $\mathbb Z_\ell$ and $k_j\to-\infty$ archimedeanly.  Then
$$\lim_{j\to\infty}\zeta(k_j)=(1-\ell^{-k})\,\zeta(k)
\qquad\text{in }\mathbb Q_\ell. \tag{6.1}$$
More precisely:

* If $k\le-1$ is odd, then $\zeta(k)\ne0$ and
  $$(1-\ell^{-k})\zeta(k)\ne\zeta(k), \tag{6.2}$$
  so the sequence $\zeta(k_j)$ converges to a value different from $\zeta(k)$:
  $\zeta$ is discontinuous at every negative odd integer.
* If $k\le-2$ is even, then $k_j$ is also negative even, and
  $\zeta(k_j)=\zeta(k)=0$ for all $j$.
* For $k=0$, $\zeta(k_j)=0$ for all $j\ge1$ (since $k_j=-(\ell-1)\ell^j$ is negative
  even), so the limit is $0\ne\zeta(0)=-1/2$.

Consequently:

1. There is no continuous function on any nonempty open subset $U\subset\mathbb Z_\ell$
   whose values at the negative odd integers in $U$ agree with $\zeta$; in particular
   no continuous or locally analytic (Amice/Mahler) interpolation of the literal
   values $\zeta(k)$ exists.
2. On a fixed progression $k\equiv r\pmod{\ell-1}$ with $r$ odd, the corrected values
   $(1-\ell^{-k})\zeta(k)$ do interpolate: with $\chi_r:=\omega^{1-r}$ (an even
   primitive Dirichlet character mod $\ell$, trivial when $r\equiv1$),
   $$L_\ell(s,\chi_r)\big|_{s=k}=(1-\ell^{-k})\zeta(k)
   \qquad(k\equiv r\pmod{\ell-1},\ k\le-1). \tag{6.3}$$
   The literal factor $1-\ell^{-k}$ cannot be divided out by a continuous function of
   $s$: along $k_j\to k$ in the same progression, $\ell^{-k_j}\to0$ so
   $1-\ell^{-k_j}\to1$, while at $s=k$ it equals $1-\ell^{-k}\ne1$.
3. The extension on the progression $k\equiv r\pmod{\ell-1}$ is the function
   $L_\ell(s,\chi_r)$; different progressions carry different characters $\chi_r$, and
   in any case they cannot be pasted into a single continuous function interpolating the
   literal values $\zeta(k)$ on all negative integers, because negative odd integers are
   dense in $\mathbb Z_\ell$ and literal $\zeta$ fails on every odd progression by
   (6.2).

**Proof.**
The elementary cases $k$ even and $k=0$ follow directly from the trivial zeros of
$\zeta$: if $k$ is even (including $k=0$), then $k_j=k-(\ell-1)\ell^j$ is even
because $\ell-1$ is even; for $k\le-2$, both $k$ and $k_j$ are negative even, so
$\zeta=0$; for $k=0$, $k_j=-(\ell-1)\ell^j$ is negative even for $j\ge1$, so
$\zeta(k_j)=0$ while $\zeta(0)=-1/2$.

Now let $k\le-1$ be odd.  Then $r:=k\bmod(\ell-1)$ is odd, so
$1-r$ is even.  Let $\chi_r=\omega^{1-r}$; this is an even character modulo $\ell$
(possibly trivial when $r\equiv1$).  Put $n_j:=1-k_j\ge1$ and $n:=1-k\ge2$.  Since
$k_j\equiv k\equiv r\pmod{\ell-1}$ and $\omega^{\ell-1}=1$,
$$\chi_r\,\omega^{-n_j}
=\omega^{1-r}\omega^{k_j-1}
=\omega^{k_j-r}=1. \tag{6.4}$$
Therefore the Kubota--Leopoldt interpolation formula (1.6) applied to
$n_j$ and to $n$ gives
$$L_\ell(k_j,\chi_r)
=\bigl(1-\chi_r\omega^{-n_j}(\ell)\ell^{n_j-1}\bigr)
L(k_j,\chi_r\omega^{-n_j})
=(1-\ell^{-k_j})\zeta(k_j), \tag{6.5}$$
and similarly
$$L_\ell(k,\chi_r)=(1-\ell^{-k})\zeta(k). \tag{6.6}$$
Here we used $\chi_r\omega^{-n_j}=1$ and $L(k_j,1)=\zeta(k_j)$; note
$n_j-1=-k_j>0$ for large $j$.

Since $k$ is a negative integer and $\chi_r$ is a fixed primitive even character
modulo $\ell$, the function $s\mapsto L_\ell(s,\chi_r)$ is continuous at $s=k$
(its only possible pole is at $s=1$ when $\chi_r=1$, and $k\le-1$).  As $k_j\to k$
in $\mathbb Z_\ell$,
$$L_\ell(k_j,\chi_r)\longrightarrow L_\ell(k,\chi_r). \tag{6.7}$$
On the other hand, $-k_j\to+\infty$ in the archimedean sense, so
$v_\ell(\ell^{-k_j})=-k_j\to+\infty$, i.e. $\ell^{-k_j}\to0$ in $\mathbb Q_\ell$.
Thus $1-\ell^{-k_j}\to1$, and from (6.5)--(6.7)
$$\zeta(k_j)=\frac{L_\ell(k_j,\chi_r)}{1-\ell^{-k_j}}
\longrightarrow L_\ell(k,\chi_r)=(1-\ell^{-k})\zeta(k). \tag{6.8}$$
This proves (6.1).

If $k\le-1$ is odd, then $\zeta(k)\ne0$ because $k$ is a negative odd integer (use
(1.5) and $B_{2m}\ne0$), and $\ell^{-k}=\ell^{|k|}\in\ell\mathbb Z_\ell$ is nonzero
with $1-\ell^{|k|}\ne1$.  Hence the limit (6.8) differs from $\zeta(k)$, proving (6.2).
The non-existence of continuous interpolation on an open set follows because negative
odd integers are dense in $\mathbb Z_\ell$: if a continuous $f$ agreed with $\zeta$
at all negative odd integers in $U$ and $k\in U$, then for a sequence $k_j\to k$ as
above (eventually in $U$), continuity would give $f(k)=\lim f(k_j)=\lim\zeta(k_j)
=(1-\ell^{-k})\zeta(k)\ne\zeta(k)=f(k)$, a contradiction.  Finally (6.3) is simply
(6.6) evaluated at $k$; the factor statement follows from
$1-\ell^{-k_j}\to1$ and $1-\ell^{-k}\ne1$.  Different progressions cannot be pasted
because they are both dense.  $\square$

**Remark 5.1 (relation to `smxvday9w/m2`, Theorem 5, and the pole-cleared zeta).**
Taking $r=1$ in (6.3) yields the Kubota--Leopoldt function $L_\ell(s,1)$
interpolating $(1-\ell^{-k})\zeta(k)$ for $k\equiv1\pmod{\ell-1}$, which is the
$\ell$-Euler-factor removed finite sieve stage of `smxvday9w/m2`, Theorem 5.  Theorem 5
here shows that the same phenomenon occurs on *every* progression: literal $\zeta$
always fails by the discontinuous factor $1-\ell^{-k}$, and only the corrected values
interpolate.

Moreover, clearing the double pole of $F$ does not produce a literal interpolable
global function.  Put $G(z):=\zeta(z-1)-\zeta(z)^2$, so that
$\zeta(z)^2F(z)=\zeta(z-1)=\zeta(z)^2+G(z)$.  For $k\le-2$ negative even,
$G(k)=\zeta(k-1)\ne0$ and, along $k_j=k-(\ell-1)\ell^j$,
$G(k_j)=\zeta(k_j-1)\to(1-\ell^{-(k-1)})G(k)\ne G(k)$ by (6.1); for $k\le-1$
negative odd, $G(k)=-\zeta(k)^2\ne0$ and
$G(k_j)=-\zeta(k_j)^2\to-(1-\ell^{-k})^2\zeta(k)^2\ne G(k)$.  Thus even the
pole-cleared function is discontinuous at every negative integer, and
multiplying $Z_R$ by a finite product of $\zeta(2s)$-powers cannot remove the
Euler-factor discontinuity of Theorem 5.  The only cure is to replace literal
$\zeta$-values by their Kubota--Leopoldt Euler-factor-removed interpolants
progression by progression.

---

## 7. What global adelic unification can and cannot mean

The results above, together with the cited known results, give a complete answer in the
$p$-adic interpolation direction.

### 7.1 Positive side

1. **Local compact-circle KK spectral data are $p$-adically unifiable.**  The local
   p-adic circle at prime $p$ has a p-adic analytic heat trace $\Theta_p(t)$ on an
   explicit disk (Theorem 1), determined by the spectral zeta values at negative
   integers, with exact radius, boundary divergence, dilation identity and a unique
   zero in $\mathbb Z_p$ for $\alpha>1/(p-1)$.  Finite-level truncations converge
   uniformly and their moments converge to the local zeta values (2.12).  This is a
   genuine positive $p$-adic interpolation statement, in contrast to the failure of
   $s$-interpolation of $\zeta_{\alpha,p}(s)$ in `smxvenfuf/m2`, Theorem 9.

2. **Character-by-character Hecke/Kubota--Leopoldt interpolation.**  For each
   primitive even Dirichlet character $\chi$ and each prime $\ell$, the $L$-values
   $L(1-n,\chi)$ are interpolated by $L_\ell(1-n,\chi)$ at negative integers
   (formula (1.6)).  On the dual $C_{\mathbb Q}^1$, this is the natural p-adic
   interpolation of individual Hecke modes.  The Euler factor at $\ell$ is removed
   automatically in the p-adic $L$-function; literal global values carry the
   discontinuous factor $(1-\ell^{-k})$, as Theorem 5 shows.

3. **Unique linear level observable.**  At the reflection center $s=1/\alpha$, the
   finite-level local zeta is exactly linear in the level:
   $\zeta_{\alpha,n}(1/\alpha)=(p-1)n/p$, and its Mahler expansion is
   $\frac{p-1}{p}\binom n1$ (Theorem 2).  This is the only level-interpolable local
   zeta observable at integer $\alpha s$.

### 7.2 Negative side (sharp obstructions)

1. **Multiplicative adelic zeta $Z_R(s)$ (Theorem 3).**  Dense trivial-zero poles at
   $s=-n$, accumulation of poles at $s=0$ where $Z_R(0)=-4/3$, and parity wall of
   $F(z)=\zeta(z-1)/\zeta(z)^2$ (zeros at negative odd, double poles at negative even)
   forbid any p-adic meromorphic or continuous interpolation in $s$ for every prime
   $p$.  This is independent of the local compact-circle base-$p$ obstruction.

2. **Global adelic heat trace and moments (Theorem 4).**  Infinite conductor
   multiplicities at primes $q\equiv1\pmod p$ are $p$-adic units, so the global
   multiplicative adelic heat trace and all moments diverge termwise in $\mathbb Q_p$.
   There is no termwise $p$-adic partition function for $C_{\mathbb Q}^1$ without a
   further renormalization (the renormalized products over places are the subject of
   direction d1, not of this report).

3. **Level variable (Theorem 2).**  Except at $\alpha s=1$, the finite-level local
   zeta and the finite-level heat trace are nowhere continuous in $n\in\mathbb Z_p$,
   and no nonzero continuous weight cures this.  Thus a "$p$-adic measure on the KK
   level variable" cannot be constructed for the spectral data.

4. **Literal global $\zeta$ values (Theorem 5).**  Literal $\zeta(k)$ at negative odd
   integers is universally discontinuous under Kubota--Leopoldt, with exact limit
   $(1-\ell^{-k})\zeta(k)$; only the Euler-factor-corrected values interpolate, and
   only progression by progression.

5. **Prime-restricted tower (known).**  `smxvday9w/m2` proves that individual
   $q^{-s}$ fail continuity unless $q\equiv1\pmod\ell$; self-prime terms are
   unbounded; partial sums over primes are not Cauchy; the Möbius--log representation
   diverges; only finite sieves with $\ell\mid P$ interpolate.  Our Theorem 5 is
   compatible with and complements those results: even the archimedean zeta itself
   does not interpolate at negative integers without removing its $\ell$-Euler factor.

6. **Additive adelic model (known).**  `smxveokvc/m8` proves a product-formula mass
   obstruction and that the additive adelic spectral zeta diverges for every
   $s>0$; there is no spectral zeta to interpolate.  This is a third, additive,
   obstruction distinct from our multiplicative trivial-zero wall.

### 7.3 Comparison table

| Object | $p$-adic interpolation in spectral exponent $s$ | $p$-adic heat trace in time $t$ | Level-variable interpolation |
|---|---|---|---|
| Archimedean circle $S^1(R)$ | real zeta $2R^{2s}\zeta(2s)$; complex analytic | real theta sum, $t>0$ | modes $|k|\le N$: trigonometric |
| Compact $p$-adic circle $D_\alpha$ | $\zeta_{\alpha,p}(s)$: no interpolation in $s$ (`smxvenfuf/m2` Thm 9) | **Yes**, Theorem 1: analytic on $D_p$, radius $p^{\alpha-1/(p-1)}$, Borel resummation of $\zeta_{\alpha,p}(-n)$ | **Only** at $s=1/\alpha$, linear $(p-1)n/p$; Theorem 2 |
| Multiplicative adelic $C_{\mathbb Q}^1$ | $Z_R(s)$: **no**, dense trivial-zero pole wall, Theorem 3; individual Hecke $L$-values yes class-wise | **No**, termwise divergence by conductor units, Theorem 4 | conductor truncation $f\le N$: terms with $\ell\mid f$ obstruct unless removed |
| Prime-restricted archimedean tower | $2R^{2s}P(2s)$: no (`smxvday9w/m2` Thms 1--3); finite sieve iff $\ell\mid P$ | finite prime heat traces: Newton polygon/radius $\ell^{-1/(\ell-1)}$ (`smxvday9w/m2` Thm 6); infinite diverges | not applicable |
| Additive adelic $\mathbb A_{\mathbb Q}/\mathbb Q$ | spectral zeta diverges for all $s>0$ (`smxveokvc/m8` Thm 4.1) | real heat trace exists; $p$-adic no | finite-level collapse $\mathbb A_{\mathbb Q}/(\mathbb Q+K)\simeq\mathbb R/N\mathbb Z$ |

### 7.4 Answer to the question

A single rigorous global adelic framework can mean the multiplicative adelic KK
operator on $C_{\mathbb Q}^1$ with primitive-character modes and spectral zeta
$Z_R(s)=R^{2s}(\zeta(2s-1)/\zeta(2s)^2-1)$, together with its local compact-circle
analogues at each finite place.  This framework unifies the archimedean circle, the
$p$-adic compact circle, and Hecke-character modes at the level of *spectral
operators and meromorphic spectral zeta functions*.  It does **not** unify them at the
level of $p$-adic interpolation of the global zeta or global heat trace:

* the local compact-circle heat trace is $p$-adically analytic in time (Theorem 1),
  but the finite-level zeta is not continuously interpolable in the level except at the
  reflection center (Theorem 2);
* the global multiplicative adelic zeta has a dense pole wall from archimedean trivial
  zeros (Theorem 3);
* the global multiplicative adelic heat trace and moments fail termwise p-adically
  because conductor multiplicities are units (Theorem 4);
* Kubota--Leopoldt interpolation applies to individual Hecke $L$-values and to
  Euler-factor-corrected local values on fixed progressions, not to literal global
  $\zeta$ values (Theorem 5).

Thus there is no canonical $p$-adic "global adelic KK zeta" in the literal sense; the
correct $p$-adic objects are local analytic heat traces and character-wise $p$-adic
$L$-functions.  Any global renormalisation must address the dense pole wall and the
non-decaying conductor multiplicities; the restricted-product renormalisations of
direction d1 and the additive product-formula model of `smxveokvc/m8` are separate
responses to different parts of this obstruction.

---

## 8. Numerical and symbolic certification

All scripts are in `.ultramath/smxvgo1ze/m2/`; outputs are saved next to them.  No
floating-point arithmetic is used in the exact checks; PARI/GP is used at 70--100
$p$-adic digits in `checks_padic.py`.

### 8.1 `checks_local_exact.py` and `out_local_exact.txt`

* Verifies for $p\in\{2,3,5,7\}$, $\alpha\in\{1,2,3\}$ and $1\le n\le30$ that
  $$v_p\!\left(\frac{(-1)^n\zeta_{\alpha,p}(-n)}{n!}\right)
  =\alpha n-v_p(n!)
  =\left(\alpha-\frac1{p-1}\right)n+\frac{s_p(n)}{p-1}.$$
* Verifies the boundary valuation $v_p(a_n t^n)=1/(p-1)$ along $n=p^j$ at
  $v_p(t)=1/(p-1)-\alpha$.
* Verifies the zero-dominance inequality $v_p(a_n)>v_p(a_1)$ for $2\le n<100$ whenever
  $\alpha>1/(p-1)$.
* Verifies the finite-level tail valuation
  $v_p(\zeta_{\alpha,p}(-k)-\zeta_{\alpha,n}(-k))=(1+\alpha k)(n+1)-1$ and
  $\Theta_{p,n}(0)=p^n$.

### 8.2 `checks_level.py` and `out_level.txt`

Verifies the block-sum valuation formulas (3.3) for $p\in\{2,3,5\}$,
$\alpha\in\{1,2\}$, $s\in\{-2,-1,0,1,2\}$ with $\alpha s\in\mathbb Z$, $n_0\in\{0,1,3\}$,
$j\in\{1,2,3\}$, and the heat-trace increment valuations (3.4)--(3.5).  It confirms the
unique exceptional continuous case $\alpha s=1$ with
$\zeta_{\alpha,n}(1/\alpha)=(p-1)n/p$.

### 8.3 `checks_global.py` and `out_global.txt`

* Computes $\zeta(-m)=(-1)^mB_{m+1}/(m+1)$ from Bernoulli numbers for $0\le m\le15$,
  confirms $F(0)=-1/3$, simple zeros of $F$ at negative odd integers and double poles at
  negative even integers, and $Z_R(0)=-4/3$.
* Checks the limit (6.1) for $p\in\{3,5,7\}$, $k\in\{-1,-3,-5,0\}$ and $j=1,2$:
  for example, at $p=5$, $k=-1$:
  $\zeta(-1)=-1/12$, limit $=(1-5)(-1/12)=1/3$, and
  $v_5(\zeta(-21)-1/3)=2$, $v_5(\zeta(-101)-1/3)=3$; the convergence rate increases
  with $j$.
* Verifies that for $q\equiv1\pmod p$ prime and $p\in\{2,3,5,7\}$, both $q$ and
  $P(q)=q-2$ are $p$-adic units (the sample primes used in Theorem 4).

### 8.4 `checks_padic.py` and `out_padic.txt`

Using PARI/GP p-adic arithmetic with precision 70--100:

* For $p\in\{3,5,7\}$, $\alpha=2$ and $v_p(t)\in\{0,1,2\}$, and also for
  $(p,\alpha,tv)\in\{(2,1,1),(2,1,2),(3,1,0),(3,1,1)\}$, the direct exponential
  series (2.2) and the Taylor series (2.3) agree exactly as p-adic numbers.
* The dilation identity (2.9) holds for $p=3,5,7$, and
  $v_p(\Theta_p(t)/t)=\alpha$ for $|t|_p\le1$ in the cases covered by (2.8)
  (in particular $\alpha=2$, $p=3,5,7$).
* For finite levels $n=3,5,10$ and $p\in\{3,5,7\}$, the error valuations
  $v_p(\Theta_p(t)-\Theta_{p,n}(t))$ are $12,18,33$, equal to
  $(\alpha+1)(n+1)-1+v_p(t)=3(n+1)$ with $\alpha=2,v_p(t)=1$.
* $\Theta_{p,5}(0)=p^5$ for $p=3,5,7$ ($243,3125,16807$), while the infinite-level
  value is $0$ in $\mathbb Q_p$.

---

## 9. Ledger, limitations, and open problems

### 9.1 Proved in this report

1. **Theorem 1**: existence, analyticity, exact radius and boundary divergence, Taylor
   coefficients, dilation identity, zero location, finite-level convergence and moment
   tails for the local p-adic compact-circle heat trace.
2. **Theorem 2**: exact iff criterion for level-variable interpolation of
   $\zeta_{\alpha,n}(s)$; nowhere continuity of $\Theta_{p,n}(t)$ in level; continuous
   weight obstruction.
3. **Theorem 3**: trivial-zero parity wall for $F$ and dense pole wall for $Z_R$; no
   p-adic meromorphic/continuous interpolation and weight robustness.
4. **Theorem 4**: p-adic termwise divergence of the multiplicative adelic heat trace
   and moments from conductor units at Dirichlet primes.
5. **Theorem 5**: universal Euler-factor discontinuity of literal $\zeta$ at negative
   integers with exact limit, and class-wise Kubota--Leopoldt interpolation of the
   corrected values.

### 9.2 Standard external inputs

* Classical zeta meromorphic continuation, trivial zeros, Bernoulli nonvanishing.
* Kubota--Leopoldt existence/interpolation formula (1.6).
* Dirichlet's theorem on primes in arithmetic progressions (for Theorem 4).
* Known local compact-circle spectrum/heat kernel from `smxvenfuf/m2`; known
  multiplicative adelic zeta from `smxvenfuf/m3`; known prime-tower and additive-model
  results cited above.

No Riemann hypothesis, zero-free region, PNT, or uniformity hypothesis is used.

### 9.3 Failed approaches and dead ends (recorded)

1. **Direct multiplication of local p-adic heat traces or zetas over $p$**: already
   known to diverge (`smxvenfuf/m2`, Proposition 14); not a route to a canonical adelic
   object without renormalization.
2. **Interpolating the literal local zeta $\zeta_{\alpha,p}(s)$ in $s$**: impossible by
   `smxvenfuf/m2`, Theorem 9; no analytic weight cures it.  The positive result is the
   heat trace in the time variable (Theorem 1), not interpolation of $\zeta$ in $s$.
3. **Interpolating the finite-level zeta in the level $n$**: possible only at
   $s=1/\alpha$ (Theorem 2); all other integer-exponent cases fail by constant finite
   valuations of increments, and no nonzero continuous weight helps.
4. **Interpolating $Z_R(s)$ or $F(z)$ on negative integers**: impossible because of
   dense poles from trivial zeros (Theorem 3); eliminating poles by clearing denominators
   leaves literal $\zeta$ values subject to the Euler-factor discontinuity (Theorem 5).
5. **Summing individual p-adic $L$-functions over the adelic spectrum**: termwise
   divergence in $\mathbb Q_p$ due to conductor multiplicities at primes
   $q\equiv1\pmod p$ (Theorem 4); a p-adic measure/renormalization over conductors would
   be required and is not constructed here.
6. **Using a continuous weight to repair level or spectral interpolation**: impossible
   unless the weight vanishes identically (Theorem 2(c) and Theorem 3(5)); the only
   exception is the genuinely continuous linear level function at $s=1/\alpha$.

### 9.4 Open problems

1. **Renormalized p-adic adelic heat trace.**  The archimedean adelic heat trace
   $\Theta_{\mathrm{ad},R}(t)$ is well-defined for real $t>0$ (by `smxvenfuf/m3`), but
   its p-adic analogue diverges termwise (Theorem 4).  Can a canonical p-adic
   renormalization (zeta-regularized sum or subtractive counterterms at primes
   $q\equiv1\pmod p$) be defined, and does it relate to the restricted products of
   direction d1?
2. **Zeros of $\Theta_p(t)$ for small $\alpha$.**  For $\alpha\le1/(p-1)$ the disk
   $D_p$ has radius $\le1$, and Theorem 1(3) does not locate zeros beyond $t=0$.  A
   Strassmann/Newton-polygon analysis of $\Theta_p(t)/t$ on $D_p$ is open.
3. **Multivariable p-adic interpolation in $(s,\alpha)$.**  In the local model, both
   $\zeta_{\alpha,p}(s)$ in $\alpha$ and in $s$ fail simple continuity because $p$ is
   the base of the exponential; a two-variable Amice theory or a Frobenius-twisted
   interpolation might be possible but is not attempted.
4. **Trivial-zero-free adelic ratios.**  Products/ratios of shifted $L$-functions with
   matched parities can cancel the $F$ pole wall; whether a natural adelic KK observable
   with such a cancellation admits a positive Kubota--Leopoldt interpolation on each
   progression is open.
5. **p=2 Kubota--Leopoldt analogue of Theorem 5.**  We stated Theorem 5 for odd
   $\ell$; the analogous limit formula at $\ell=2$ should hold with the Teichmüller
   character mod $4$, but the standard $2$-adic interpolation has extra parity
   conventions and is left as a routine verification.

---

## Appendix A. Verification of the Kubota--Leopoldt normalization used in Theorem 5

We use (1.6) with the Teichmüller character $\omega$ mod $\ell$ (order $\ell-1$):
$$L_\ell(1-n,\chi)=\bigl(1-\chi\omega^{-n}(\ell)\ell^{n-1}\bigr)
L(1-n,\chi\omega^{-n}),\qquad n\ge1. \tag{A.1}$$
For $\chi=1$ and $n$ divisible by $\ell-1$, $\omega^{-n}=1$ and (A.1) gives
$$L_\ell(1-n,1)=(1-\ell^{n-1})\zeta(1-n)=\zeta_\ell(1-n),$$
which is the normalization of `smxvday9w/m2`, equation (1) there.  For $\chi=\omega^{1-r}$
even and $k\equiv r\pmod{\ell-1}$, $k=1-n$, we have $\chi\omega^{-n}=1$, so (A.1)
gives $L_\ell(k,\chi)=(1-\ell^{-k})\zeta(k)$; this is exactly (6.6).  The limit check in
`out_global.txt` independently confirms (6.1) at the primes and negative integers listed.

## Appendix B. Summary of exact formulas

| Quantity | Formula |
|---|---|
| local eigenvalues | $p^{\alpha r}$, multiplicity $(p-1)p^{r-1}$ ($r\ge1$) |
| local zeta | $\zeta_{\alpha,p}(s)=(p-1)/(p^{\alpha s}-p)$ |
| negative values | $\zeta_{\alpha,p}(-n)=(p-1)p^{\alpha n}/(1-p^{\alpha n+1})$ |
| heat trace | $\Theta_p(t)=1+\sum_{r\ge1}(p-1)p^{r-1}e^{-t p^{\alpha r}}$ |
| Taylor coefficient | $a_n=(-1)^n\zeta_{\alpha,p}(-n)/n!$ |
| coefficient valuation | $v_p(a_n)=\alpha n-v_p(n!)=(\alpha-\frac1{p-1})n+\frac{s_p(n)}{p-1}$ |
| radius | $\varrho_p=p^{\alpha-1/(p-1)}$ |
| dilation | $\Theta_p(t)=p\Theta_p(p^\alpha t)+(p-1)(e^{-t p^\alpha}-1)$ |
| finite-level trace at 0 | $\Theta_{p,n}(0)=p^n$ |
| level zeta at $1/\alpha$ | $\zeta_{\alpha,n}(1/\alpha)=(p-1)n/p$ |
| adelic zeta | $Z_R(s)=R^{2s}(\zeta(2s-1)/\zeta(2s)^2-1)$ |
| conductor series | $F(z)=\zeta(z-1)/\zeta(z)^2=\sum_f P(f)f^{-z}$ |
| wall | $F(0)=-1/3$, $F(-m)=0$ simple for $m$ odd, double pole for $m\ge2$ even |
| adelic value at 0 | $Z_R(0)=-4/3$ |
| Euler-factor limit | $\lim_{j}\zeta(k-(\ell-1)\ell^j)=(1-\ell^{-k})\zeta(k)$ |
