# No finite Stieltjes interpolant for the massless fractional Matsubara sequence $|n|^{-\alpha}$, $0<\alpha<2$

**Swarm `smy570aac`, member `m2`, direction `d1` (QFT6).**

**Status.** This report proves one narrow theorem: for $\beta=2\pi$ and every $0<\alpha<2$, the massless fractional sequence $c_n=|n|^{-\alpha}$ ($n\ne0$) has **no** finite Stieltjes interpolant. Hence the critical zero-mode coefficient is $+\infty$ and no finite $c_0$ can restore reflection positivity. The single-temperature Stieltjes classification and the reduction to the interpolant existence problem are imported from the accepted report `smy550znf/m2` and are not claimed here. The new input is an explicit finite-$N$ dual certificate, a closed-form lower bound $B_N(\alpha)$ that diverges as $N\to\infty$, and its Legendre-polynomial integral representation. Deterministic checks are in `verify.py`; `verify_output.txt` ends in `ALL CHECKS PASSED`.

---

## 0. Result

Put $\beta=2\pi$, $\Omega=1$, so the Matsubara frequencies are $\omega_n=n$. For $0<\alpha<2$ let
$$
c_n:=|n|^{-\alpha},\qquad n\in\mathbb Z\setminus\{0\}.
\tag{0.1}
$$
By the accepted single-temperature classification (`smy550znf/m2`, Theorem 1 and equation (0.6)), a measurable Stieltjes interpolant with finite value at the origin is a positive Borel measure $\rho$ on $(0,\infty)$ such that
$$
\int_{(0,\infty)}\frac{d\rho(\lambda)}{\lambda}<\infty,
\qquad
F(z):=\int_0^\infty \frac{2\lambda}{\lambda^2+z}\,d\rho(\lambda),
\qquad
F(n^2)=2\pi n^{-\alpha}\quad(n\ge1).
\tag{0.2}
$$
The value $F(0)=\int 2\lambda^{-1}d\rho(\lambda)<\infty$ would be the critical zero-mode coefficient: $c_0^{\rm crit}=F(0)/(2\pi)$.

### Theorem 1 (no finite interpolant for $0<\alpha<2$)

Fix $0<\alpha<2$. There does **not** exist a positive Borel measure $\rho$ on $(0,\infty)$ satisfying (0.2). Equivalently, there is no positive Borel measure $\mu$ on $(0,\infty)$ with $\int t^{-1}d\mu(t)<\infty$ and
$$
\int_{(0,\infty)}\frac{d\mu(t)}{t+i^2}=2\pi i^{-\alpha}\qquad(i=1,2,\ldots).
\tag{0.3}
$$

More quantitatively, let $P_N$ be the Legendre polynomial
$$
P_N(y):=\frac{1}{2^N N!}\frac{d^N}{dy^N}(y^2-1)^N,
\qquad N\ge1,
\tag{0.4}
$$
and define the explicit numbers
$$
\boxed{\;
B_N(\alpha):=\pi\sum_{i=1}^{N}(-1)^{i+1}\binom{N}{i}\binom{N+i}{i}i^{-\alpha}.
\;}
\tag{0.5}
$$
Then:

1. **Finite-$N$ lower bound.** For every $N\ge1$ and every positive Borel measure $\mu$ on $(0,\infty)$ satisfying $\int_0^\infty t^{-1}d\mu(t)<\infty$ and the first $N$ equations of (0.3),
   $$
   \boxed{\;
   \int_{(0,\infty)}\frac{d\mu(t)}{t}\ \ge\ B_N(\alpha).
   \;}
   \tag{0.6}
   $$
2. **Exact integral representation.**
   $$
   B_N(\alpha)=\frac{\pi}{\Gamma(\alpha)}
   \int_0^1(-\log x)^{\alpha-1}\frac{1-P_N(1-2x)}{x}\,dx
   =\frac{\pi}{\Gamma(\alpha)}
   \int_0^\infty u^{\alpha-1}\bigl[1-P_N(1-2e^{-u})\bigr]\,du>0.
   \tag{0.7}
   $$
3. **Divergence.**
   $$
   \lim_{N\to\infty}B_N(\alpha)=+\infty.
   \tag{0.8}
   $$

Consequently, no finite Stieltjes interpolant exists, $c_0^{\rm crit}=+\infty$, and (combining with Theorem 1 and Theorem 2 of `smy550znf/m2`) the covariance with nonzero modes $c_n=|n|^{-\alpha}$ is not reflection positive for any finite $c_0\in\mathbb R$.

**Notation.** All measures below are positive Borel measures on $(0,\infty)$. The letter $i$ is used both as an integer index and in the Legendre argument $1-2x$; in the latter case it is clear from the context.

---

## 1. Reduction to a Stieltjes function on $(0,\infty)$

Given a measure $\rho$ satisfying (0.2), define the measure $\mu$ by the push-forward of $2\lambda\,d\rho(\lambda)$ under $\lambda\mapsto t=\lambda^2$:
$$
\int_{(0,\infty)} h(t)\,d\mu(t)
 :=\int_{(0,\infty)} h(\lambda^2)\,2\lambda\,d\rho(\lambda)
 \qquad(h\ge0\text{ Borel}).
\tag{1.1}
$$
Then for $z\notin(-\infty,0]$,
$$
F(z)=\int_0^\infty\frac{d\mu(t)}{z+t},
\qquad
F(0)=\int_0^\infty\frac{d\mu(t)}{t}<\infty,
\tag{1.2}
$$
and $F(n^2)=2\pi n^{-\alpha}$ becomes
$$
\int_0^\infty\frac{d\mu(t)}{n^2+t}=2\pi n^{-\alpha}.
\tag{1.3}
$$
Thus (0.2) is equivalent to (1.3) together with $\int t^{-1}d\mu<\infty$. This proves item 1 of the theorem if we establish (0.6) for every measure satisfying (1.3) for $i=1,\dots,N$.

---

## 2. The finite-$N$ dual certificate

We need the following purely algebraic lemma.

### Lemma 2 (positive partial-fraction certificate)

Let $N\ge1$, $M:=\lfloor N/2\rfloor$, and set
$$
a_0:=1,\qquad
a_i:=\frac{(-1)^i}{2}\binom{N}{i}\binom{N+i}{i}\quad(1\le i\le N).
\tag{2.1}
$$
Then
$$
\boxed{\;
f_N(t):=\sum_{i=0}^{N}\frac{a_i}{t+i^2}
 =\frac{Q_N(t)^2}{\prod_{i=0}^{N}(t+i^2)}
 \qquad(t\notin\{0,-1,-4,\ldots,-N^2\}),
\;}
\tag{2.2}
$$
where
$$
Q_N(t):=\sum_{i=0}^{M}(-1)^{M+i}
 \frac{(N+i)!}{i!\,(M-i)!\,(M+i)!}
 \prod_{\substack{0\le j\le M\\ j\ne i}}(t+j^2).
\tag{2.3}
$$
In particular $f_N(t)\ge0$ for every $t>0$.

#### Proof of Lemma 2

Let
$$
D_N(t):=\prod_{i=0}^{N}(t+i^2),\qquad
R_N(t):=D_N(t)f_N(t)=\sum_{i=0}^{N}a_i\prod_{\substack{0\le j\le N\\ j\ne i}}(t+j^2).
\tag{2.4}
$$
We compare the values of the two polynomials $R_N$ and $Q_N^2$ at the $N+1$ distinct negative points $t=-m^2$, $m=0,\dots,N$.

For $m=0$, only the $i=0$ term survives in (2.4), and
$$
R_N(0)=a_0\prod_{j=1}^{N}j^2=(N!)^2.
\tag{2.5}
$$
For $1\le m\le N$, only the $i=m$ term survives:
$$
R_N(-m^2)
 =a_m\prod_{\substack{0\le j\le N\\j\ne m}}(j^2-m^2).
\tag{2.6}
$$
The elementary product
$$
\prod_{\substack{0\le j\le N\\j\ne m}}(j^2-m^2)
 =(-1)^m\frac{(N-m)!\,(N+m)!}{2}
\tag{2.7}
$$
(check by separating the factors $j-m$ and $j+m$) together with (2.1) gives
$$
R_N(-m^2)
 =\left(\frac{(N+m)!}{2\,m!}\right)^2\qquad(1\le m\le N).
\tag{2.8}
$$

Now evaluate $Q_N$. For $0\le m\le M$, formula (2.3) is the Lagrange interpolation formula at the nodes $0,-1^2,\ldots,-M^2$ with the values
$$
Q_N(0)=(-1)^M N!,\qquad
Q_N(-m^2)=(-1)^M\frac{(N+m)!}{2\,m!}\quad(1\le m\le M).
\tag{2.9}
$$
Thus $Q_N(-m^2)^2=R_N(-m^2)$ for $0\le m\le M$.

For $M<m\le N$, substituting $t=-m^2$ into (2.3) and separating the product over $j=0,\dots,M$ gives
$$
Q_N(-m^2)
 =-\frac{m\,(m+M)!}{(m-M-1)!}
 \sum_{i=0}^{M}
 \frac{(-1)^i(N+i)!}{i!\,(M-i)!\,(M+i)!\,(i^2-m^2)}.
\tag{2.10}
$$
The terminating hypergeometric sum is the Chu–Vandermonde identity
$$
\sum_{i=0}^{M}
 \frac{(-1)^i(N+i)!}{i!\,(M-i)!\,(M+i)!\,(i^2-m^2)}
 =(-1)^{M+1}\frac{(N+m)!\,(m-M-1)!}{2\,m\,m!\,(m+M)!}.
\tag{2.11}
$$
Here is an elementary proof of (2.11). Put $R:=M$ if $N=2M$ and $R:=M+1$ if $N=2M+1$, and define the polynomial
$$
F_N(i):=\prod_{k=1}^{R}(i+M+k)=\frac{(N+i)!}{(M+i)!}.
$$
Then $B_i=\frac1{M!}\binom{M}{i}F_N(i)$. We use the finite beta-sum identity
$$
\sum_{i=0}^{M}\frac{(-1)^i\binom{M}{i}}{i+a}
 =\frac{M!}{a(a+1)\cdots(a+M)}
\tag{2.11a}
$$
(proved by $\int_0^1x^{a+i-1}(1-x)^Mdx=B(a,M+1)$ and analytic continuation in $a$). Let $m\in\{M+1,\ldots,N\}$. Since $R-2\le M-1$, polynomial division by $i^2-m^2$ gives
$$
\frac{F_N(i)}{i^2-m^2}
 =Q(i)+\frac{F_N(m)}{2m(i-m)}-\frac{F_N(-m)}{2m(i+m)},
 \qquad \deg Q\le M-1.
\tag{2.11b}
$$
The alternating binomial sum of any polynomial of degree $<M$ vanishes (it is the $M$-th finite difference of that polynomial), and $F_N(-m)=0$ because the factor with $k=m-M\in\{1,\ldots,R\}$ vanishes. Applying (2.11a) to the two remaining fractions in (2.11b), first with $a=-m$ and then with $a=m$, gives
$$
\sum_{i=0}^{M}\frac{(-1)^i B_i}{i^2-m^2}
 =\frac1{M!}\frac{F_N(m)}{2m}\cdot
 M!\,\frac{(-1)^{M+1}(m-M-1)!}{m!}.
$$
Since $F_N(m)=(N+m)!/(m+M)!$, this is precisely (2.11).
Inserting (2.11) into (2.10) yields
$$
Q_N(-m^2)=(-1)^M\frac{(N+m)!}{2\,m!},
\qquad M<m\le N.
\tag{2.12}
$$
Together with (2.9), this shows
$$
Q_N(-m^2)^2=R_N(-m^2)\qquad(0\le m\le N).
\tag{2.13}
$$
Both $R_N$ and $Q_N^2$ are polynomials of degree at most $N$ and they agree at the $N+1$ distinct points $-m^2$. Hence $R_N=Q_N^2$ identically, and (2.2) follows. Since a square is nonnegative and $D_N(t)>0$ for $t>0$, the proof is complete. $\square$

### Proof of the lower bound (0.6)

Let $\mu$ satisfy (1.3) for $i=1,\dots,N$ and $\int t^{-1}d\mu<\infty$. Each of the functions $t\mapsto(t+i^2)^{-1}$ is integrable with respect to $\mu$, and so is $t^{-1}$. Since $f_N$ is a finite linear combination of these functions,
$$
\int_{(0,\infty)} f_N(t)\,d\mu(t)
 =a_0\int\frac{d\mu(t)}{t}
  +\sum_{i=1}^{N}a_i\int\frac{d\mu(t)}{t+i^2}
 =\int\frac{d\mu(t)}{t}
  +2\pi\sum_{i=1}^{N}a_i i^{-\alpha}.
\tag{2.14}
$$
The left-hand side is finite, and it is nonnegative by Lemma 2. Using (2.1),
$$
\int\frac{d\mu(t)}{t}
 \ge -2\pi\sum_{i=1}^{N}a_i i^{-\alpha}
 =\pi\sum_{i=1}^{N}(-1)^{i+1}\binom{N}{i}\binom{N+i}{i}i^{-\alpha}
 =B_N(\alpha).
\tag{2.15}
$$
This proves (0.6).

---

## 3. Legendre integral representation and divergence

### 3.1 Proof of (0.7)

The classical binomial (Rodrigues) expansion of the Legendre polynomial is
$$
P_N(1-2x)=\sum_{i=0}^{N}(-1)^i\binom{N}{i}\binom{N+i}{i}x^i,
\qquad x\in\mathbb R.
\tag{3.1}
$$
For $i\ge1$ and $\alpha>0$,
$$
i^{-\alpha}=\frac{1}{\Gamma(\alpha)}\int_0^1x^{i-1}(-\log x)^{\alpha-1}\,dx.
\tag{3.2}
$$
Inserting (3.1) and (3.2) into (0.5) and using (3.1) gives
$$
\begin{aligned}
B_N(\alpha)
 &=\pi\sum_{i=1}^{N}(-1)^{i+1}\binom{N}{i}\binom{N+i}{i}i^{-\alpha}\\
 &=\frac{\pi}{\Gamma(\alpha)}
   \int_0^1(-\log x)^{\alpha-1}
   \sum_{i=1}^{N}(-1)^{i+1}\binom{N}{i}\binom{N+i}{i}x^{i-1}\,dx\\
 &=\frac{\pi}{\Gamma(\alpha)}
   \int_0^1(-\log x)^{\alpha-1}\frac{1-P_N(1-2x)}{x}\,dx.
\end{aligned}
\tag{3.3}
$$
The substitution $x=e^{-u}$ (so $dx/x=-du$) gives the second equality in (0.7). Finally, for $x\in[0,1]$, the argument $1-2x$ lies in $[-1,1]$, where $|P_N|\le1$; hence $1-P_N(1-2x)\ge0$ and the integrand is nonnegative. It is not identically zero (at $x=1$, the integrand has the sign of $1-(-1)^N$; if $N$ is even it is positive near $x=1$, and if $N$ is odd it is positive near $x=0$ because $P_N(1)=1$). Thus $B_N(\alpha)>0$.

### 3.2 Proof of (0.8)

We use the elementary weak convergence of Legendre polynomials: if $-\infty<a<b<\infty$ are such that $[a,b]\subset(-1,1)$ and $g\in C([a,b])$, then
$$
\lim_{N\to\infty}\int_a^b g(y)P_N(y)\,dy=0.
\tag{3.4}
$$
Indeed, from (2.4) one has the antiderivative identity
$$
\frac{d}{dy}\bigl(P_{N+1}(y)-P_{N-1}(y)\bigr)=(2N+1)P_N(y)
\tag{3.5}
$$
and $|P_k|\le1$; integration by parts gives the bound $O(1/N)$ for $C^1$ functions $g$, and uniform approximation by piecewise $C^1$ functions gives (3.4).

Fix $0<\varepsilon<1$ and $0<\delta<(\varepsilon,1)$. By (3.3),
$$
B_N(\alpha)\ge \frac{\pi}{\Gamma(\alpha)}
\int_\varepsilon^{1-\delta}(-\log x)^{\alpha-1}
\frac{1-P_N(1-2x)}{x}\,dx,
\tag{3.6}
$$
because the omitted parts of the integral are nonnegative. The function
$w(x)=(-\log x)^{\alpha-1}/x$ is continuous on the compact interval
$[\varepsilon,1-\delta]\subset(0,1)$, and $1-2x$ maps this interval into
$[2\delta-1,1-2\varepsilon]\subset(-1,1)$. Hence (3.4) applies and gives
$$
\lim_{N\to\infty}\int_\varepsilon^{1-\delta}
w(x)P_N(1-2x)\,dx=0.
\tag{3.7}
$$
Therefore, for every $0<\varepsilon<1$ and $0<\delta<1-\varepsilon$,
$$
\liminf_{N\to\infty}B_N(\alpha)
\ge \frac{\pi}{\Gamma(\alpha)}
\int_\varepsilon^{1-\delta}\frac{(-\log x)^{\alpha-1}}{x}\,dx.
\tag{3.8}
$$
Letting first $\delta\downarrow0$ (monotone convergence, the integrand being nonnegative and integrable on $(\varepsilon,1)$) gives
$$
\liminf_{N\to\infty}B_N(\alpha)
\ge\frac{\pi}{\Gamma(\alpha)}
\int_\varepsilon^{1}\frac{(-\log x)^{\alpha-1}}{x}\,dx
=\frac{\pi}{\Gamma(\alpha)}
\frac{(-\log\varepsilon)^\alpha}{\alpha}.
\tag{3.9}
$$
Consequently, for every $\varepsilon\in(0,1)$,
$$
\liminf_{N\to\infty}B_N(\alpha)
\ge\frac{\pi}{\Gamma(\alpha)}
\frac{(-\log\varepsilon)^\alpha}{\alpha}.
\tag{3.10}
$$
Letting $\varepsilon\downarrow0$ makes the right-hand side tend to $+\infty$. This proves (0.8) and Theorem 1. $\square$

---

## 4. Consequences for the reflection-positive massless kernel

Combine Theorem 1 with `smy550znf/m2`:

* By Theorem 2 of `smy550znf/m2`, if a finite $c_0\ge0$ gave reflection positivity for the covariance with $c_n=|n|^{-\alpha}$ ($n\ne0$), then there would exist a positive measure $\rho$ with $\int\lambda^{-1}d\rho<\infty$ and $c_n=(2\pi)^{-1}\int 2\lambda(\lambda^2+n^2)^{-1}d\rho(\lambda)$. Setting $z=\lambda^2$ and using (0.6) of that report gives exactly (0.2). Theorem 1 here rules this out.
* Equivalently, the critical zero-mode variance is $c_0^{\rm crit}=+\infty$: the formal spectral measure $\rho_\alpha(dE)=2\sin(\pi\alpha/2)E^{-\alpha}dE$ (equation (4.8) of `smy550znf/m2`) reproduces all nonzero modes, but $\int E^{-1}d\rho_\alpha(E)=\infty$, and Theorem 1 proves that **no other** positive measure with finite $\int E^{-1}d\rho$ can reproduce them.
* This resolves the explicitly open point in §5.4 and "Not claimed" of `smy550znf/m2` for the whole range $0<\alpha<2$: not only is the value of the critical zero mode not closed-form—no finite value exists.
* Proposition 4 of `smy550znf/m2` (conditional positivity modulo constants on mean-zero test functions for $0<\alpha<2$) is unaffected: it concerns the nonzero sector, while the present theorem proves that the zero-mode subtraction term necessarily diverges, so it cannot be replaced by any finite constant $c_0$.

new" string="true">At the endpoints: $\alpha=2$ and $\alpha>2$ were already excluded in Theorems 3(3),(4) of `smy550znf/m2`. In fact the Legendre argument above does not use $\alpha<2$: (0.6)--(0.8) hold for every $\alpha>0$ and give an independent proof of the no-go there too. At $\alpha=0$ monotonicity of $F$ would force the constant function $2\pi$, which is not a Stieltjes transform of a finite positive measure on $(0,\infty)$ with finite $\int t^{-1}d\mu$. Thus the negative answer holds for every $\alpha\ge0$ in the massless family.

---

## 5. Verification

`verify.py` is deterministic and performs exact symbolic checks together with high-precision numerical checks:

1. The Legendre binomial expansion (3.1) for $N\le10$.
2. The algebraic square identity (2.2) for $N\le10$, using exact rational arithmetic; it also checks the values (2.9), (2.12) of $Q_N(-m^2)$.
3. The finite Chu–Vandermonde identity (2.11) for $0\le M<m\le N\le8$.
4. Numerical equality of the sum (0.5) and the integral (0.7) for several $\alpha\in\{1/4,1/2,1,3/2,7/4\}$ and $N$.
5. Positivity and growth of $B_N(\alpha)$ for $N=10,20,40,80,120$ and the same sample values of $\alpha$.

The symbolic identities are exact; no numerical step is used as a substitute for a proof.

---

## 6. What is new, what is imported, and what is not claimed

### New results of this report

* **Lemma 2:** the explicit positive certificate
  $\sum_{i=0}^N a_i/(t+i^2)=Q_N(t)^2/\prod_{i=0}^N(t+i^2)$ with
  $a_i=(-1)^i\binom Ni\binom{N+i}i/2$ ($i\ge1$), including the Lagrange–Chu evaluation of $Q_N$.
* **Finite-$N$ quantitative bound (0.6):** every admissible measure satisfies $\int t^{-1}d\mu\ge B_N(\alpha)$.
* **Integral representation (0.7) and divergence (0.8):** the Legendre-polynomial identity and weak convergence argument proving $B_N(\alpha)\to\infty$.
* **Theorem 1:** nonexistence of a positive measure with finite $\int\lambda^{-1}d\rho$ matching the nonzero fractional Matsubara modes for every $0<\alpha<2$.

### Imported/archived (not new)

* The single-temperature Stieltjes classification, the critical zero-mode formula $c_0^{\rm crit}=F(0)/(2\pi)$, the uniqueness reduction, the formal measure $\rho_\alpha$, and the conditional positivity statement are from `smy550znf/m2` (Theorems 1, 2, Proposition 4, and §5.4); they are used as stated, not re-proved.
* The standard Legendre polynomial facts: Rodrigues formula, the binomial expansion (3.1), the bound $|P_N|\le1$ on $[-1,1]$, and the antiderivative identity (3.5). The weak convergence (3.4) is proved directly from (3.5).
* The Gamma integral (3.2) and the finite Chu–Vandermonde sum (2.11) are classical elementary identities.

### Not claimed

* No literature-priority claim and no exhaustive literature search.
* No statement about measures with $\int t^{-1}d\mu=\infty$ beyond the formal measure $\rho_\alpha$: the theorem only concerns *finite* Stieltjes interpolants.
* No interacting-field or non-translation-invariant extension is asserted.
* No claim that the explicit lower bound $B_N(\alpha)$ is the exact finite-$N$ minimum; it is a sufficient certificate for the divergence result.
* Numerical checks corroborate the algebra and asymptotics but do not replace the analytic proofs.
