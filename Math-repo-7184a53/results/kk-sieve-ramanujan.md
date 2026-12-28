# Finite sieve stages, Ramanujan duality, and modularity of prime-restricted KK towers

**Member:** m4 (swarm `smxut12bf`, direction d3).  
**Inputs built on:** `results/kk-modular.md` §1, `results/kk_modular.py`, and the KK setup of `results/kk-sum.md`, `results/kk-primes.md`.  
**Reproduction:** `python3 results/kk_sieve_ramanujan.py` reproduces [`kk_sieve_ramanujan_certificate.txt`](kk_sieve_ramanujan_certificate.txt) (0.35 s, mpmath at 80 digits); the printed output used below is in that certificate.

## 0. Scope and notation

For a circle of circumference $L$, the KK momentum modes are $k\in\mathbb Z$ with masses
$m_k^2=M^2+(2\pi k/L)^2$.  A heat-kernel regulator replaces a momentum sum by
\[
  \sum_{|k|\text{ restricted}} e^{-t k^2}
\]
(with $t>0$; the physical $L$ is restored by $t\mapsto t(2\pi/L)^2$).  The
prime-restricted tower keeps $|k|$ prime.  For an integer $y\ge 2$ put
\[
  P_y:=\prod_{p\le y}p,\qquad \varphi(P_y)=\#(\mathbb Z/P_y\mathbb Z)^\times ,
\]
and define the finite-sieve theta sums
\[
  \theta_P(t):=\sum_{\substack{n\in\mathbb Z\\(n,P)=1}}e^{-tn^2},\qquad
  \theta_P^+(t):=\sum_{\substack{n\ge 1\\(n,P)=1}}e^{-tn^2}
  \quad(P\ge 2).
\]
Thus $\theta_P^+(t)=\frac12\theta_P(t)$ because $0$ is not coprime to $P$ when
$P\ge 2$.  The Ramanujan sum is
\[
  c_P(m):=\sum_{\substack{1\le r\le P\\(r,P)=1}}e^{2\pi i m r/P}\in\mathbb Z .
\]
The Fourier transform convention is $\widehat f(\xi)=\int_{\mathbb R}f(x)e^{-2\pi i\xi x}\,dx$.
We write $\Theta(z):=\sum_{n\in\mathbb Z}e^{2\pi i n^2z}$ ($\operatorname{Im}z>0$)
and $F_P(z):=\sum_{(n,P)=1}e^{2\pi i n^2z}$.

The finite-sieve idea was stated in `results/kk-modular.md` §1.  Below we prove
it with the correct normalization, sharpen the dual-width statement, give the
exact congruence-group modularity law, and quantify the error from the
composite units $n\ge y^2$ that the sieve mistakes for primes.

---

## 1. Poisson–Ramanujan duality (normalization and proof)

### Result 1 (exact duality)
Let $P\ge2$ and let $f\in\mathcal S(\mathbb R)$ (or let $f$ be a Gaussian).
Then
\[
  \boxed{\quad
  \sum_{\substack{n\in\mathbb Z\\(n,P)=1}}f(n)
  =\frac1P\sum_{m\in\mathbb Z}\widehat f\!\left(\frac mP\right)c_P(m).
  \quad} \tag{1.1}
\]
If moreover $f$ is even, then
\[
  \boxed{\quad
  \sum_{\substack{n\ge1\\(n,P)=1}}f(n)
  =\frac1{2P}\sum_{m\in\mathbb Z}\widehat f\!\left(\frac mP\right)c_P(m).
  \quad} \tag{1.2}
\]
For $f_t(x)=e^{-tx^2}$ one has $\widehat f_t(\xi)=\sqrt{\pi/t}\,e^{-\pi^2\xi^2/t}$, hence
\[
  \theta_P(t)=\frac1P\sqrt{\frac{\pi}{t}}
  \sum_{m\in\mathbb Z}c_P(m)e^{-\pi^2m^2/(tP^2)}, \tag{1.3}
\]
and the positive-$n$ version has prefactor $1/(2P)$.

**Proof.**  For $x\in\mathbb R$, periodize over the cosets of $P\mathbb Z$:
\[
  G_P(x):=\sum_{k\in\mathbb Z}f(x+kP).
\]
This is $P$-periodic, and its Fourier expansion is
\[
  G_P(x)=\sum_{m\in\mathbb Z}a_m e^{2\pi imx/P},\qquad
  a_m=\frac1P\int_0^P G_P(x)e^{-2\pi imx/P}\,dx
      =\frac1P\int_{\mathbb R}f(u)e^{-2\pi imu/P}\,du
      =\frac1P\widehat f(m/P).
\]
Evaluating $G_P$ at every reduced residue $r\bmod P$ and summing gives
\[
  \sum_{\substack{n\in\mathbb Z\\(n,P)=1}}f(n)
  =\sum_{r\in(\mathbb Z/P\mathbb Z)^\times}G_P(r)
  =\frac1P\sum_{m\in\mathbb Z}\widehat f(m/P)
    \sum_{r\in(\mathbb Z/P\mathbb Z)^\times}e^{2\pi imr/P},
\]
which is (1.1).  For even $f$ and $P\ge2$, the term $n=0$ is absent because
$\gcd(0,P)=P>1$; pairing $n$ with $-n$ gives (1.2).  Inserting
$\widehat f_t$ gives (1.3). $\square$

**Remark (normalization).**  The factor $1/(2P)$ in `results/kk-modular.md` (1)
is therefore the formula for the **positive** half-sum of an even function.
The full lattice sum over $n\in\mathbb Z$ has prefactor $1/P$.  For $P=1$ the
point $n=0$ is present, so the positive sum carries the additional subtraction
$f(0)/2$: $\sum_{n\ge1}f(n)=\frac12(\sum_m\widehat f(m)-f(0))$.

---

## 2. Arithmetic of the Ramanujan coefficients

### Result 2 (Ramanujan sums)
For every $P\ge1$ and $m\in\mathbb Z$,
\[
  c_P(m)=\sum_{\substack{d\mid P\\d\mid m}}d\,\mu(P/d), \tag{2.1}
\]
and $c_P(0)=\varphi(P)$.  The function $c_P(m)$ is multiplicative in $P$:
$c_{P_1P_2}=c_{P_1}c_{P_2}$ for $(P_1,P_2)=1$.  For squarefree $P$,
\[
  c_P(m)=\prod_{p\mid P}\begin{cases}p-1,&p\mid m,\\ -1,&p\nmid m,\end{cases}
  =(-1)^{\omega(P/g)}\varphi(g),\qquad g:=\gcd(m,P), \tag{2.2}
\]
where $\omega$ counts prime factors.  Moreover
\[
  |c_P(m)|\le\varphi(P),\qquad
  |c_P(m)|\le\gcd(m,P)\quad(P\ \text{squarefree}), \tag{2.3}
\]
and the Parseval identity holds:
\[
  \sum_{m=0}^{P-1}|c_P(m)|^2=P\,\varphi(P). \tag{2.4}
\]

**Proof.**  Using $\mathbf 1_{(r,P)=1}=\sum_{d\mid(r,P)}\mu(d)$,
\[
  c_P(m)=\sum_{r\bmod P}\sum_{d\mid(r,P)}\mu(d)e^{2\pi imr/P}
  =\sum_{d\mid P}\mu(d)\sum_{s\bmod P/d}e^{2\pi ims/(P/d)}
  =\sum_{\substack{d\mid P\\P/d\mid m}}\mu(d)\frac Pd .
\]
Putting $q=P/d$ gives (2.1).  Multiplicativity follows from the Chinese remainder
theorem, and for prime powers the formula gives
$c_{p^a}(m)=\varphi(p^a)$ if $p^a\mid m$, $-p^{a-1}$ if $p^{a-1}\mid m$ but
$p^a\nmid m$, and $0$ otherwise; specializing to squarefree $P$ gives (2.2).
The first bound is the triangle inequality in the defining sum; the second
follows prime-by-prime from (2.2).  Finally,
\[
  \sum_{m\bmod P}|c_P(m)|^2
  =\sum_{r,r'\in(\mathbb Z/P\mathbb Z)^\times}
     \sum_{m\bmod P}e^{2\pi im(r-r')/P}
  =P\,\#\{r=r'\}=P\varphi(P).
  \qquad\square
\]
Numerical checks at $P=30,210,2310$ are in certificate §A
(maximal discrepancy from the Fourier definition $<1.2\times10^{-75}$ at
80-digit precision; Parseval exact; $|c_P(m)|\le\gcd(m,P)$ checked).

---

## 3. Exact modularity of every finite sieve stage

### Result 3 (modularity level and multiplier)
For $P\ge1$ let $F_P(z)=\sum_{(n,P)=1}e^{2\pi i n^2z}$.  Then
\[
  \boxed{\quad F_P(z)=\sum_{d\mid P}\mu(d)\,\Theta(d^2z),\qquad \Theta(z)=\sum_{n\in\mathbb Z}e^{2\pi i n^2z}. \quad} \tag{3.1}
\]
In particular, $F_P$ is a theta series of weight $1/2$ on the congruence group
$\Gamma_0(4P^2)$ (with the standard theta multiplier system), and its level
divides $4P^2$.  More explicitly, if
$\gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\Gamma_0(4P^2)$, then
\[
  \boxed{\quad
  F_P(\gamma z)=\nu(\gamma)\,(cz+d)^{1/2}F_P(z),\qquad
  \nu(\gamma)=\varepsilon_d^{-1}\left(\frac c d\right),
  \quad} \tag{3.2}
\]
where $\varepsilon_d=1$ for $d\equiv1\pmod4$, $\varepsilon_d=i$ for
$d\equiv3\pmod4$, and $\left(\frac c d\right)$ is the Kronecker symbol.

**Proof.**  Inclusion-exclusion gives, for every $n$,
$\mathbf 1_{(n,P)=1}=\sum_{d\mid(n,P)}\mu(d)$, and summing against
$e^{2\pi i n^2z}$ (absolutely convergent for $\operatorname{Im}z>0$) yields
(3.1).  For the transformation law we use the standard theta multiplier lemma
(obtained from Poisson summation and quadratic reciprocity): for
$\gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\Gamma_0(4)$,
\[
  \Theta(\gamma z)=\varepsilon_d^{-1}\left(\frac c d\right)(cz+d)^{1/2}\Theta(z). \tag{3.3}
\]
Now fix $\gamma\in\Gamma_0(4P^2)$ and a divisor $\delta\mid P$.  Put
\[
  \eta_\delta:=\begin{pmatrix}a&\delta^2b\\ c/\delta^2&d\end{pmatrix}.
\]
Because $4P^2\mid c$, the integer $c/\delta^2$ is divisible by $4$, so
$\eta_\delta\in\Gamma_0(4)$ and $\det\eta_\delta=1$.  Moreover
$\delta^2\gamma z=\eta_\delta(\delta^2z)$.  Applying (3.3) to
$\eta_\delta$ gives
\[
  \Theta(\delta^2\gamma z)
   =\varepsilon_d^{-1}\left(\frac{c/\delta^2}{d}\right)(cz+d)^{1/2}\Theta(\delta^2z).
\]
Since $\gamma\in\Gamma_0(4P^2)$ implies $\gcd(P,d)=1$, we have
$\gcd(\delta,d)=1$ and $\left(\frac{\delta^2}{d}\right)=1$, hence
$\left(\frac{c/\delta^2}{d}\right)=\left(\frac c d\right)$ independently of
$\delta$.  Summing with weights $\mu(\delta)$ proves (3.2). $\square$

**Remark.**  The inclusion–exclusion form (3.1) is the precise sense in which
every finite sieve stage is modular.  The group level grows like $4P^2$;
nothing here asserts a uniform modularity as $P\to\infty$.  Certificate §D
checks (3.1) to $<6\times10^{-82}$, and certificate §E checks the scalar
transformation (3.2) at $P=30$ (level $3600$) for
$\gamma=(1,0;3600,1)$ and for a matrix with nontrivial multiplier,
$\gamma=(5143,10;3600,7)$ where $\nu=-i$, with residuals
$8.4\times10^{-81}$ and $4.1\times10^{-76}$.

**Spectral-zeta corollary.**  Taking the Mellin transform of $F_P$ gives the
finite-sieve spectral zeta function of the momentum operator:
\[
  Z_P(s):=\sum_{\substack{n\ge1\\(n,P)=1}}n^{-2s}
  =\zeta(2s)\prod_{p\mid P}(1-p^{-2s}),\qquad \operatorname{Re}s>\tfrac12. \tag{3.4}
\]
Thus finite sieve stages do not reproduce the prime zeta $P(2s)$; they remove
finitely many Euler factors.  This is the analytic counterpart of the level
growth in (3.2).

---

## 4. Quantitative dual truncation and growth of the dual width

Put
\[
  a=a_{P,t}:=\frac{\pi^2}{tP^2},\qquad
  D_{P,t}(M):=\frac{\sqrt{\pi/t}}{2P}\sum_{|m|\le M}c_P(m)e^{-am^2}.
\]

### Result 4 (rigorous truncation bound)
For every integer $M\ge0$,
\[
  \boxed{\quad
  \left|\theta_P^+(t)-D_{P,t}(M)\right|
  \le E_{P,t}(M):=
  \frac{\varphi(P)}P\sqrt{\frac{\pi}{t}}\,
  \frac{e^{-a(M+1)^2}}{1-e^{-2a(M+1)}} .
  \quad} \tag{4.1}
\]
Consequently, if $M_*(P,t;\varepsilon)$ denotes the least $M$ for which the
right side is $\le\varepsilon$, then for fixed $P,t$ and $\varepsilon\to0^+$,
\[
  M_*(P,t;\varepsilon)
  =\frac{P\sqrt t}{\pi}\sqrt{\log\frac1\varepsilon}\,\bigl(1+o(1)\bigr). \tag{4.2}
\]
For fixed $t,\varepsilon$ and large $P$ the bound is $O(P\sqrt t\sqrt{\log(1/\varepsilon)+\log\varphi(P)})$;
in the range $\log\varphi(P)\ll\log(1/\varepsilon)$ it is linear in $P$.

**Proof.**  By (1.2) and the triangle inequality,
\[
  \left|\theta_P^+(t)-D_{P,t}(M)\right|
  \le\frac{\sqrt{\pi/t}}{2P}\sum_{|m|>M}|c_P(m)|e^{-am^2}
  \le\frac{\sqrt{\pi/t}}P\varphi(P)\sum_{m=M+1}^\infty e^{-am^2},
\]
using $|c_P(m)|\le\varphi(P)$.  Write $m=N+j$ with $N=M+1$, $j\ge0$; then
$m^2\ge N^2+2Nj$, so
\[
  \sum_{m=M+1}^\infty e^{-am^2}
  \le e^{-aN^2}\sum_{j=0}^\infty e^{-2aNj}
  =\frac{e^{-aN^2}}{1-e^{-2aN}}.
\]
This gives (4.1).  For (4.2), invert the monotone bound (4.1).  With
$A=(\varphi(P)/P)\sqrt{\pi/t}$ and $N=M+1$,
\[
  E_{P,t}(M)=A\,\frac{e^{-aN^2}}{1-e^{-2aN}}.
\]
For fixed $P,t$ and $M\to\infty$ the denominator tends to $1$, so
$\log(1/E_{P,t})\sim aN^2$, and solving $E_{P,t}\sim\varepsilon$ gives
$N\sim a^{-1/2}\sqrt{\log(1/\varepsilon)}=P\sqrt t\,\pi^{-1}\sqrt{\log(1/\varepsilon)}$.
For large $P$ use $1-e^{-u}\ge u/(1+u)$, which yields the stated logarithmic
dependence. $\square$

### Result 4b (termwise absolute tail is genuinely of width $P\sqrt t\sqrt{\log(1/\varepsilon)}$)
For squarefree $P$ one has $|c_P(m)|\ge1$ for every $m$ (by (2.2)).  Hence
\[
  2\sum_{m>M}e^{-am^2}
  \le \sum_{|m|>M}|c_P(m)|e^{-am^2}
  \le 2\varphi(P)\sum_{m>M}e^{-am^2}. \tag{4.3}
\]
Using $\int_{M+1}^{\infty}e^{-ax^2}dx\le\sum_{m>M}e^{-am^2}\le\int_M^\infty e^{-ax^2}dx$
and $\int_X^\infty e^{-ax^2}dx\sim e^{-aX^2}/(2aX)$, the least $M$ making the
*termwise absolute* tail $<\varepsilon$ is also
\[
  \frac{P\sqrt t}{\pi}\sqrt{\log\frac1\varepsilon}\,\bigl(1+o(1)\bigr)
  \qquad(\varepsilon\to0^+). \tag{4.4}
\]
This is a statement about the absolute series.  The actual signed truncation
error can be smaller by arithmetic cancellation (see certificate §B); we do
not claim (4.1) is optimal for signed errors.

**Numerical certificate.**  At $\varepsilon=10^{-30}$ the least $M$ with (4.1)
and the observed errors are:

| $P$ | $t$ | $M$ from (4.1) | direct vs dual $|\text{diff}|$ | bound (4.1) |
|---:|---:|---:|---:|---:|
| 30 | 0.7 | 66 | $1.74\times10^{-32}$ | $1.85\times10^{-31}$ |
| 30 | 3.0 | 136 | $1.10\times10^{-31}$ | $6.90\times10^{-31}$ |
| 210 | 0.7 | 466 | $1.22\times10^{-33}$ | $9.80\times10^{-31}$ |
| 210 | 3.0 | 966 | $1.84\times10^{-33}$ | $8.82\times10^{-31}$ |

Thus the empirical cutoffs $|m|\lesssim200$ and $2600$ quoted in
`results/kk-modular.md` (1) for $t=3$ are conservative; the rigorous
$10^{-30}$ bound needs only $|m|\le136$ and $|m|\le966$
(equivalently $N=M+1=137,967$ in the tail estimate).  Certificate §C also records the
ratio $M/(P\sqrt t)=2.617,2.655,2.698$ for $P=30,210,2310$ at $t=3$, showing
the $P\sqrt t\sqrt{\log}$ law with the slowly varying $\log\varphi(P)$
correction.

---

## 5. Recovering primes: the error from $n\ge y^2$

Let $y\ge2$ be an integer, $P_y=\prod_{p\le y}p$, and let
\[
  E_y(t):=\sum_{\substack{n\ge2\ \text{composite}\\ P^-(n)>y}}e^{-tn^2},
\]
where $P^-(n)$ is the least prime factor of $n$.

### Result 5 (exact prime extraction)
For every $t>0$,
\[
  \boxed{\quad
  \Theta_{\rm pr}(t):=\sum_{p\ \rm prime}e^{-tp^2}
  =\sum_{p\le y}e^{-tp^2}+\theta_{P_y}^+(t)-e^{-t}-E_y(t).
  \quad} \tag{5.1}
\]
If $q$ is the smallest prime $>y$, then
\[
  \boxed{\quad
  0\le E_y(t)\le e^{-t q^4}\left(1+\frac{1}{2tq^2}\right)
  \le e^{-tq^4}+\frac{e^{-tq^4}}{2tq^2}.
  \quad} \tag{5.2}
\]
In particular $E_y$ is supported on $n\ge q^2>y^2$; this is the precise
$n\ge y^2$ correction to the statement that primes are the units modulo
$P_y$.

**Proof.**  An integer $n\ge2$ with $(n,P_y)=1$ has no prime factor $\le y$.
It is therefore either a prime $p>y$, or a composite all of whose prime
factors are $>y$.  Also $n=1$ is a unit, giving the term $e^{-t}$ in
$\theta_{P_y}^+$.  Hence
\[
  \theta_{P_y}^+(t)=e^{-t}+\sum_{p>y}e^{-tp^2}+E_y(t),
\]
which rearranges to (5.1).  For a composite $n$ with $P^-(n)>y$, both prime
factors are $\ge q$, so $n\ge q^2$.  Therefore
\[
  E_y(t)\le\sum_{n=q^2}^{\infty}e^{-tn^2}
  =e^{-tq^4}+\sum_{n=q^2+1}^{\infty}e^{-tn^2}
  \le e^{-tq^4}+\int_{q^2}^{\infty}e^{-tx^2}\,dx.
\]
Integrating by parts (or using the Gaussian tail bound) gives
$\int_X^\infty e^{-tx^2}\,dx\le e^{-tX^2}/(2tX)$ for $X>0$; taking $X=q^2$
proves (5.2). $\square$

Combining (5.1) and Result 4 gives a fully explicit finite-sieve
approximation to the prime heat trace:
\[
  \left|
  \Theta_{\rm pr}(t)-
  \left[\sum_{p\le y}e^{-tp^2}
       +\frac{\sqrt{\pi/t}}{2P_y}
          \sum_{|m|\le M}c_{P_y}(m)e^{-\pi^2m^2/(tP_y^2)}
       -e^{-t}\right]
  \right|
  \le E_{P_y,t}(M)+E_y(t), \tag{5.3}
\]
with both errors given explicitly in (4.1) and (5.2).  The cost is visible:
to make $E_y(t)\le\varepsilon$ one needs $tq^4\gtrsim\log(1/\varepsilon)$,
hence $y\gtrsim t^{-1/4}(\log(1/\varepsilon))^{1/4}$ and
$\log P_y=\sum_{p\le y}\log p$ grows linearly in $y$ (by the prime number theorem), so $P_y$ is exponential in $y$; the dual width in (4.1) then
grows like $P_y\sqrt t\sqrt{\log(1/\varepsilon)}$.  Thus each finite stage is
exactly modular, but the number of dual modes needed to resolve the prime
restriction grows exponentially with the sieve cutoff.  This quantifies the
"dual width grows with $P$" observation of `results/kk-modular.md`.

**Certificate §A/F.**  Below $y^2$ the equivalence
`$(n,P_y)=1\iff n$ is prime $>y$` has $0$ mismatches for $y=5,7,11$
(certificate §A).  For $y=5,7$ and $t=0.01,0.1,0.7$, certificate §F verifies
(5.1) and (5.2); for example at $y=5,t=0.01$, $q=7$,
\[
  E_5(0.01)=3.7375713\times10^{-11},\qquad
  e^{-tq^4}\left(1+\frac1{2tq^2}\right)=7.5514196\times10^{-11},
\]
and the identity residual is $0$ to 80 digits.  At $y=7,t=0.01$, $q=11$,
$E_7(0.01)=2.5998297\times10^{-64}$ against bound $3.6741395\times10^{-64}$.

---

## 6. Relation to the KK tower and what is established

1. **Finite sieve mask = union of cosets.**  Replacing the prime restriction
   $|k|$ prime by $(k,P_y)=1$ replaces the non-lattice prime set by
   $\bigcup_{r\in(\mathbb Z/P_y)^\times}(r+P_y\mathbb Z)$, a finite union of
   shifted momentum lattices.  Poisson duality (Result 1) applies exactly,
   and the dual coefficients are Ramanujan sums.  This is the precise finite
   stage behind §1 of `results/kk-modular.md`.

2. **Exact modularity, with growing level.**  By Result 3 every finite stage
   is a weight-$1/2$ theta series on $\Gamma_0(4P_y^2)$; equivalently, after
   Mellin transform its spectral zeta is the finite-Euler-factor expression
   (3.4).  The level grows quadratically in $P_y$; no single congruence group
   or fixed lattice handles the limit $y\to\infty$.

3. **Cost of the dual description.**  Result 4 gives a rigorous bound and the
   asymptotic linear-in-$P\sqrt t$ width with a $\sqrt{\log(1/\varepsilon)}$
   factor, plus a matching lower bound for the termwise absolute tail
   (Result 4b).  This sharpens the numerical cutoffs in the earlier note and
   shows explicitly how the width depends on the accuracy and on $P$.

4. **What the sieve misses.**  Result 5 isolates the exact error: composite
   numbers all of whose prime factors exceed $y$, necessarily supported on
   $n\ge q_{>y}^2>y^2$, with the explicit Gaussian bound (5.2).  This is the
   quantitative content of the earlier statement "primes are exactly the units
   below $y^2$", including the unit $n=1$ and the small primes $p\le y$ that
   must be added back.

### Status and limitations

* Results 1, 2, and the inclusion–exclusion (3.1) are re-derivations (with the
  factor normalization clarified); (1.1)–(1.3) and (5.1) are exact identities.
* The truncation bound (4.1), its inversion (4.2), and the prime-extraction
  bound (5.2)–(5.3) are new rigorous estimates.  Numerical checks certify all
  stated numbers at $P=30,210$ (and width arithmetic at $P=2310$).
* The modularity level $4P^2$ in Result 3 is proved as a level *dividing*
  $4P^2$; we do not claim it is minimal for every $P$.
* The actual signed truncation error can be much smaller than (4.1); only the
  termwise absolute tail (4.3)–(4.4) is proved to have the stated leading
  width.  Finding the exact signed-error width is left open.

---

## 7. Reproducibility details

`kk_sieve_ramanujan.py` runs in under a second with Python 3 and `mpmath`
at 80 decimal digits.  It prints:

* §A: Ramanujan-sum formula, Fourier definition, Parseval, and the unit/prime
  equivalence below $y^2$ for $P=30,210,2310$;
* §B: direct vs dual theta sums and rigorous bound (4.1) for $P=30,210$ and
  $t=0.7,3.0$ at $\varepsilon=10^{-30}$;
* §C: minimal bound-width $M$ and the ratio $M/(P\sqrt t)$ for
  $P=30,210,2310$;
* §D: inclusion–exclusion identity (3.1);
* §E: modular transformation laws (3.2) for $P=30$ and two elements of
  $\Gamma_0(3600)$;
* §F: prime extraction (5.1) and error bound (5.2) at $y=5,7$.

The companion output file is `kk_sieve_ramanujan_certificate.txt`.  Direct Gaussian sums are
truncated only after the summand is below $10^{-100}$; the smallest observed
identity residual is machine-zero, and the largest allowed residual in the
prime-extraction check is $10^{-70}$.
