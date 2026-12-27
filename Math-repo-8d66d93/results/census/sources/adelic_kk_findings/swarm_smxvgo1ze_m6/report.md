# Polynomial-dispersion adelic Kaluza--Klein spectral densities: exact renormalized Euler products, physical-half-plane obstructions, and the binary Epstein identity

*Member m6, swarm `smxvgo1ze`, direction d4.  All numerical and symbolic
claims are certified by [`polynomial_adelic_checks.py`](polynomial_adelic_checks.py),
with saved output [`polynomial_adelic_checks.txt`](polynomial_adelic_checks.txt).*

## 0. Summary

The p-adic KK local model with a polynomial dispersion relation is the
Fourier multiplier $|P(\xi)|_p^\alpha$ on $L^2(\mathbb Q_p^d)$; its
canonical finite KK quantity is the Igusa spectral-zeta density over one
momentum cell,
$$
\zeta_{P,p}(s)=\int_{\mathbb Z_p^d}|P(\xi)|_p^{-\alpha s}\,d\xi
=Z_{P,p}(-\alpha s),\qquad
Z_{P,p}(\sigma)=\int_{\mathbb Z_p^d}|P(\xi)|_p^\sigma\,d\xi .
\tag{0.1}
$$
We study the **global finite-place adelic object** obtained by multiplying
these local densities over all primes with the canonical Mertens
renormalization.  The main new results are:

1. **Monomial dispersions** (Theorem 3.1).  For
   $P(x)=\prod_{i=1}^r x_i^{m_i}$ on $\mathbb Z_p^d$,
   $$
   \lim_{X\to\infty}(\log X)^r\prod_{p\le X}Z_{P,p}(\sigma)
   =e^{-r\gamma}\prod_{i=1}^r\zeta(1+m_i\sigma),
   \qquad \operatorname{Re}\sigma>0 .
   \tag{0.2}
   $$
   The convergence region is exactly $\operatorname{Re}\sigma>0$
   (equivalently $\operatorname{Re}s<0$ for $s=-\sigma/\alpha$), although
   each local integral converges on the larger half-plane
   $\operatorname{Re}\sigma>-\min_i(1/m_i)$.  The difference between local
   and global convergence is a sharp obstruction.

2. **Diagonal quadratic dispersions** (Theorem 4.1).  For
   $d=2m$ and $d=2m+1$ the renormalized products are exact ratios of
   $\zeta$- and quadratic Dirichlet $L$-functions:
   $$
   \begin{aligned}
   d=2m,\ D=(-1)^m\prod_i a_i\ \text{non-square}:&\quad
   e^{-\gamma}C_S^{-1}\frac{\zeta_S(1+\sigma)L_S(m+\sigma,\chi_D)}{L_S(m,\chi_D)},\\
   d=2m,\ m\ge2,\ D\ \text{square}:&\quad
   e^{-\gamma}C_S^{-1}\frac{\zeta_S(1+\sigma)\zeta_S(m+\sigma)}{\zeta_S(m)},\\
   d=2,\ D\ \text{square}:&\quad
   e^{-2\gamma}C_S^{-2}\zeta_S(1+\sigma)^2,\\
   d=2m+1:&\quad
   e^{-\gamma}C_S^{-1}\frac{\zeta_S(1+\sigma)\zeta_S(d+2\sigma)}{\zeta_S(d+\sigma)} .
   \end{aligned}
   \tag{0.3}
   $$
   Here $S$ is the finite set of bad primes and $C_S=\prod_{p\in S}(1-p^{-1})$.
   This yields complete pole/zero descriptions: in particular the zeros of
   the even-dimensional nonprincipal zeta include the zeros of a Dirichlet
   $L$-function (together with those of $\zeta_S(1+\sigma)$), and in odd
   dimension Riemann zeros appear as poles through a denominator
   $\zeta_S(d+\sigma)$.

3. **Binary Epstein identity** (Corollary 4.3).  For $Q(x,y)=x^2+y^2$,
   including the prime $2$, there is an exact identity with the archimedean
   Epstein zeta $Z_Q^\infty(t)=\sum_{(m,n)\ne(0,0)}(m^2+n^2)^{-t}$:
   $$
   \lim_{X\to\infty}\log X\prod_{p\le X}Z_{Q,p}(\sigma)
   =Z_{Q,2}(\sigma)\frac{2e^{-\gamma}}{\pi}(1-2^{-1-\sigma})
     Z_Q^\infty(1+\sigma),
   \qquad \operatorname{Re}\sigma>0,
   \tag{0.4}
   $$
   where $Z_{Q,2}(\sigma)=\frac{\frac12+2^{-\sigma-2}}{1-2^{-2\sigma-2}}$.
   Thus in this unique binary case the renormalized product of all finite
   p-adic KK densities is, up to an explicit elementary factor, the
   archimedean Epstein zeta at the shifted argument $1+\sigma$.

4. **The cusp $P=x^2+y^3$** (Theorem 5.1) has the exact product
   $$
   \lim_{X\to\infty}\log X\prod_{\substack{p\le X\\p\ \mathrm{odd}}}Z_{x^2+y^3,p}(\sigma)
   =2e^{-\gamma}\zeta_{\{2\}}(1+\sigma)\zeta_{\{2\}}(5+6\sigma)
    \prod_{p\ge3}N_p(\sigma),
   \tag{0.5}
   $$
   with $N_p(\sigma)=1-p^{-2-\sigma}+p^{-2-2\sigma}-p^{-5-5\sigma}$.
   The extra Euler product $\prod N_p$ is not a single linear Euler
   factor; it converges absolutely for $\operatorname{Re}\sigma>-1/2$.
   Extracting $F_p=(1-p^{-2-\sigma})(1-p^{-5-5\sigma})/(1-p^{-2-2\sigma})$
   gives an extra product $H$ holomorphic and nonvanishing on
   $\operatorname{Re}\sigma>-3/4$, hence meromorphic continuation to
   that half-plane with simple poles at $\sigma=0,-2/3,-1/2$ and
   residue $2e^{-\gamma}$ at $\sigma=0$.

5. **Physical-half-plane no-go theorems** (Section 6).  In the actual
   spectral half-plane $s>0$ (i.e. $\sigma=-\alpha s<0$), the local
   factors are finite but the partial products **diverge super-logarithmically**:
   for real $s>0$ below the local convergence abscissa,
   $$
   \log\prod_{\substack{p\le X\\p\notin S}}\zeta_{P,p}(s)
   =\sum_i \frac{X^{m_i\alpha s}}{m_i\alpha s\log X}-r\log\log X
     +o\!\left(\frac{X^{m_{\max}\alpha s}}{\log X}\right)
   \quad\text{(monomial),}
   \tag{0.6}
   $$
   with analogous formulas for quadratic and cusp $P$ (Theorem 6.1).  No
   $s$-independent multiplicative counterterm $A(X)$ can make the product
   converge to a finite nonzero limit on any open set of physical $s$
   (Corollary 6.2).  Moreover the renormalized polynomial-dispersion zeta
   has a pole at $s=0$, while both the archimedean circle zeta
   $2R^{2s}\zeta(2s)$ and the local compact-circle p-adic zeta
   $(p-1)|L|_p^{\alpha s}/(p^{\alpha s}-p)$ are finite at $s=0$; hence
   they cannot be two localizations of the same global adelic spectral
   zeta (Proposition 6.3).

All convergence statements about prime products use the prime number
theorem (Mertens' theorem); the nonprincipal quadratic case uses PNT in
arithmetic progressions (Dirichlet), unconditionally.  No Riemann
hypothesis is assumed.

---

## 1. Local polynomial-dispersion KK densities and renormalization

Let $p$ be a prime, $\mu$ the Haar measure on $\mathbb Q_p$ with
$\mu(\mathbb Z_p)=1$, $d\ge1$, $\alpha>0$ and
$P\in\mathbb Z_p[x_1,\dots,x_d]\setminus\{0\}$.  The p-adic KK operator is
the nonnegative self-adjoint Fourier multiplier
$$
D_{P,p}^\alpha\psi_\xi=|P(\xi)|_p^\alpha\psi_\xi,\qquad \xi\in\mathbb Q_p^d .
$$
Because $\mathbb Q_p^d$ is noncompact, the canonical local KK quantity is
the spectral-zeta density over the compact unit momentum cell
(0.1).  By m4, Prop. 2.1, $Z_{P,p}(\sigma)$ converges absolutely for
$\operatorname{Re}\sigma>-\operatorname{lct}(P)$ and extends to a
rational function of $q=p^{-\sigma}$.

For $P(x)=x^m$ one has the elementary shell summation
$$
Z_{x^m,p}(\sigma)=\sum_{k\ge0}p^{-km\sigma}\mu\{|x|_p=p^{-k}\}
=\sum_{k\ge0}(1-p^{-1})p^{-k(1+m\sigma)}
=\frac{1-p^{-1}}{1-p^{-1-m\sigma}},
\tag{1.1}
$$
which converges for $\operatorname{Re}\sigma>-1/m$.  Equivalently in
terms of $q=p^{-\sigma}$, $Z_{x^m,p}=(p-1)/(p-q^m)$.  **Typographical
remark:** the second displayed identity in m4, Theorem 3.1 reads
$(p-1)q^{m_i}/(p-q^{m_i})$; the correct numerator is $(p-1)$, not
$(p-1)q^{m_i}$.  The first identity of m4 (3.1) and all residue formulas
are unaffected.  For $P=\prod_{i=1}^r x_i^{m_i}$ Fubini gives
$$
Z_{P,p}(\sigma)=\prod_{i=1}^r\frac{1-p^{-1}}{1-p^{-1-m_i\sigma}} .
\tag{1.2}
$$

In the spectral variable $s$ one has
$$
\zeta_{x^m,p}(s)=Z_{x^m,p}(-\alpha s)
=(1-p^{-1})\sum_{k\ge0}p^{-k}p^{km\alpha s},
\tag{1.3}
$$
i.e. the p-adic momentum shells have eigenvalues $p^{-km\alpha}$ and
normalized multiplicities $(1-p^{-1})p^{-k}$; the local density
converges for $\operatorname{Re}s<1/(m\alpha)$.

### 1.1 Canonical Mertens renormalization

Let $S$ be a finite set of primes (empty for monomials, the bad primes for
quadratics/cusp).  Suppose that uniformly on compact subsets of a
half-plane $\Omega$,
$$
Z_{P,p}(\sigma)=(1-p^{-1})^r R_p(\sigma),\qquad
R_p(\sigma)=1+O(p^{-1-\delta}),\qquad p\notin S,
\tag{1.4}
$$
for some integer $r=r(P,S)\ge1$ and $\delta=\delta(\sigma)>0$.  Put
$$
C_S=\prod_{p\in S}(1-p^{-1}).
\tag{1.5}
$$
We define the **renormalized finite-place adelic KK density**
$$
\mathcal Z_{P,S}(\sigma)
:=\lim_{X\to\infty}(\log X)^r
  \prod_{\substack{p\le X\\p\notin S}}Z_{P,p}(\sigma)
=\frac{e^{-r\gamma}}{C_S^{\,r}}
  \prod_{p\notin S}R_p(\sigma),
\tag{1.6}
$$
whenever the right-hand side converges.  Here we used Mertens' theorem
$\prod_{p\le X,p\notin S}(1-p^{-1})\sim e^{-\gamma}/(C_S\log X)$.
The exponent $r$ is the **Mertens index** of the local family.  For
$S=\varnothing$ we write $\mathcal Z_P=\mathcal Z_{P,\varnothing}$.

Formula (1.6) makes precise what "all-place product" can mean here: the
naive product over $p$ is not absolutely convergent; the factor
$(\log X)^r$ is the minimal counterterm dictated by the $(1-p^{-1})^r$
tail.  No $\theta(X)$-type counterterm occurs for these polynomial
densities, in contrast with the compact-circle zetas of direction d1.

### 1.2 Product-formula reminder

For $q\in\mathbb Q^d$ with $P(q)\ne0$ the product formula gives
$$
\prod_v |P(q)|_v=1 .
\tag{1.7}
$$
Consequently a literal product of local eigenvalue weights
$|P(q_v)|_v^{-\alpha s}$ at all places is identically $1$ on diagonal
rational momenta: no nontrivial global multiplication operator on
$\mathbb A_{\mathbb Q}^d$ arises without quotienting by $\mathbb Q^d$ or
renormalizing.  The object (1.6) is a renormalized spectral density, not
the spectrum of such a naive product; this distinction is essential and
is the source of the no-go statements in Section 6.  For the additive
product-formula operator we refer to m5/m8; here the renormalization is
multiplicative and produces genuine $\zeta$- and $L$-values.

---

### 1.3 The archimedean place

For a positive definite integral quadratic form $Q$ on $\mathbb Z^d$, the
archimedean analogue of the local KK spectral density is the Epstein zeta
$$
Z_Q^\infty(t)=\sum_{m\in\mathbb Z^d\setminus\{0\}}Q(m)^{-t}
=\frac{\pi^{t}}{\Gamma(t)}\int_0^\infty \tau^{t-1}
 \bigl(\Theta_Q(\tau)-1\bigr)\,d\tau,
\qquad
\Theta_Q(\tau)=\sum_{m\in\mathbb Z^d}e^{-\pi \tau Q(m)},
\tag{1.8}
$$
i.e. the Mellin transform of the archimedean theta/heat trace (m4,
Section 7).  A general all-place product would multiply $Z_Q^\infty$ by
the finite-place densities $Z_{Q,p}$.  We show in Corollary 4.3 that for
the binary form $x^2+y^2$ such a relation holds exactly after Mertens
renormalization and an explicit elementary factor, while in general it
fails (Remark 4.4 and Proposition 6.3).  For non-quadratic $P$ the
archimedean analogue would be a real Igusa integral over a fundamental
domain; no canonical positive-definite lattice sum of the same type is
available, and no such identification is claimed here.

---

## 2. Analytic lemmas

We record the standard prime-sum estimates used below.  They are
consequences of the prime number theorem; the arithmetic-progression
version is Dirichlet's theorem together with PNT in progressions.

**Lemma 2.1 (Mertens).**  For every finite $S$,
$$
\prod_{\substack{p\le X\\p\notin S}}(1-p^{-1})
=\frac{e^{-\gamma}}{C_S\log X}\left(1+O\left(\frac1{\log X}\right)\right),
\qquad X\to\infty,
\tag{2.1}
$$
and
$$
\sum_{\substack{p\le X\\p\notin S}}\frac1p
=\log\log X+M_S+O\left(\frac1{\log X}\right).
\tag{2.2}
$$

**Lemma 2.2 (prime sums).**  For every fixed $0<\delta<1$,
$$
\sum_{p\le X}p^{-1+\delta}
=\frac{X^\delta}{\delta\log X}
 +O\!\left(\frac{X^\delta}{\log^2 X}\right).
\tag{2.3}
$$
If $\chi$ is a nonprincipal quadratic Dirichlet character and
$0<\delta<1$, then
$$
\sum_{\substack{p\le X\\\chi(p)=1}}p^{-1+\delta}
=\frac12\frac{X^\delta}{\delta\log X}
 +o\!\left(\frac{X^\delta}{\log X}\right),
\tag{2.4}
$$
and likewise for the set $\chi(p)=-1$.  Consequently
$$
\sum_{p\le X}(1+\chi(p))p^{-1+\delta}
=\frac{X^\delta}{\delta\log X}(1+o(1)).
\tag{2.5}
$$

*Proof.*  (2.3) follows by partial summation from $\theta(x)=x+o(x)$:
writing $d\theta(t)=\log t\,d\pi(t)$,
$$
\sum_{p\le X}p^{-1+\delta}
=\int_{2^-}^{X}\frac{t^{-1+\delta}}{\log t}\,d\theta(t)
=\frac{X^\delta}{\delta\log X}+O\!\left(\frac{X^\delta}{\log^2X}\right)+O(1).
$$
For (2.4), PNT in arithmetic progressions modulo the conductor $q$ gives
$\theta(x;a,q)\sim x/\varphi(q)$ for every reduced class $a$; summing
over the classes with $\chi(a)=1$ gives the factor $1/2$ for a
nonprincipal real character.  The remaining estimates follow by
subtraction.  $\square$

**Lemma 2.3 (Euler products).**  If $R_p(\sigma)=1+O(p^{-1-\delta})$
uniformly on compact subsets of a domain $\Omega$, then
$\prod_{p\notin S}R_p(\sigma)$ converges absolutely and locally uniformly
on $\Omega$ to a holomorphic nonzero function.  If
$R_p=1+a_p+O(p^{-1-\delta})$ with $\sum_{p\notin S}|a_p|<\infty$ then
the same holds.

This is immediate from $\sum_p|R_p-1|<\infty$ and the standard infinite
product criterion.

---

## 3. Monomial dispersions

**Theorem 3.1 (monomial adelic KK density).**  Let
$P(x_1,\dots,x_d)=\prod_{i=1}^r x_i^{m_i}$ with $1\le r\le d$ and
integers $m_i\ge1$.  Then for $\operatorname{Re}\sigma>0$,
$$
\boxed{\ \mathcal Z_P(\sigma)
=\lim_{X\to\infty}(\log X)^r\prod_{p\le X}Z_{P,p}(\sigma)
=e^{-r\gamma}\prod_{i=1}^r\zeta(1+m_i\sigma)\ } .
\tag{3.1}
$$
Equivalently, in the spectral variable $s=-\sigma/\alpha$,
$$
\mathcal Z_P(-\alpha s)
=e^{-r\gamma}\prod_{i=1}^r\zeta(1-m_i\alpha s),
\qquad \operatorname{Re}s<0.
\tag{3.2}
$$

*Proof.*  By (1.2), for every prime $p$,
$$
Z_{P,p}(\sigma)
=(1-p^{-1})^r\prod_{i=1}^r(1-p^{-1-m_i\sigma})^{-1}.
\tag{3.3}
$$
For $\operatorname{Re}\sigma>0$ we have
$\operatorname{Re}(1+m_i\sigma)>1$, so the Euler product for
$\zeta(1+m_i\sigma)$ converges absolutely and equals
$\prod_p(1-p^{-1-m_i\sigma})^{-1}$.  Multiplying (3.3) over $p\le X$,
using Lemma 2.1 with $S=\varnothing$ and Lemma 2.3, gives (3.1).  The
right-hand side is meromorphic on $\mathbb C$ and gives the unique
meromorphic continuation.  $\square$

**Corollary 3.2 (singularities and functional equations).**
(a) In the convergence half-plane $\operatorname{Re}\sigma>0$ the
function $\mathcal Z_P$ has no zeros and has a pole of order $r$ at
$\sigma=0$, with leading term
$$
\mathcal Z_P(\sigma)\sim
\frac{e^{-r\gamma}}{\prod_{i=1}^r m_i}\,\frac1{\sigma^r},
\qquad \sigma\to0.
\tag{3.4}
$$
In the spectral variable $s=-\sigma/\alpha$ this is a pole at $s=0$
with leading coefficient
$(-1)^r e^{-r\gamma}/(\alpha^r\prod_i m_i)s^{-r}$.

(b) The zeros of the analytic continuation in $\operatorname{Re}\sigma<0$
include $\sigma=(\rho-1)/m_i$ for every zero $\rho$ of $\zeta$ and every
$i$, and the trivial zeros $\sigma=-(2k+1)/m_i$ ($k\ge1$).  Poles occur
only at $\sigma=0$.

(c) If all $m_i=m$, put
$\Lambda_P(\sigma)=\prod_{i=1}^r\pi^{-(1+m\sigma)/2}
\Gamma((1+m\sigma)/2)\mathcal Z_P(\sigma)$ (up to the constant
$e^{-r\gamma}$).  Then with $\xi(z)=\pi^{-z/2}\Gamma(z/2)\zeta(z)$,
$\xi(z)=\xi(1-z)$,
$$
e^{r\gamma}\Lambda_P(\sigma)
=\xi(1+m\sigma)^r=\xi(-m\sigma)^r
=e^{r\gamma}\Lambda_P\!\left(-\frac1m-\sigma\right).
\tag{3.5}
$$
For unequal $m_i$ the completed product is
$\prod_i\xi(1+m_i\sigma)$ and the functional equation exchanges the
factors $1+m_i\sigma\leftrightarrow -m_i\sigma$ factorwise.

(d) The local zeta density $Z_{P,p}(\sigma)$ converges for
$\operatorname{Re}\sigma>-\min_i(1/m_i)$, whereas the global product
(3.1) converges only for $\operatorname{Re}\sigma>0$.  The strip
$-\min_i(1/m_i)<\operatorname{Re}\sigma\le0$ is therefore a genuine
local-to-global gap: every local factor is finite there, but the global
Euler product is not (see Section 6 for the opposite physical
half-plane).

---

## 4. Diagonal quadratic dispersions

Let
$$
Q(x)=\sum_{i=1}^d a_i x_i^2,\qquad a_i\in\mathbb Z\setminus\{0\},
\qquad \Delta=\prod_{i=1}^d a_i,
\tag{4.1}
$$
and put
$$
S=\{2\}\cup\{p:\ p\mid 2\Delta\},\qquad C_S=\prod_{p\in S}(1-p^{-1}).
\tag{4.2}
$$
For $d=2m$ even set $D=(-1)^m\Delta$.  Let $\chi_D$ be the primitive
quadratic Dirichlet character attached to the squareclass of $D$ (if
$D\in(\mathbb Q^\times)^2$, $\chi_D$ is principal).  For $p\notin S$
one has $p\nmid 2D$ and
$$
e_p:=\eta_p\bigl((-1)^m\Delta\bigr)=\chi_D(p).
\tag{4.3}
$$
For $d$ odd we set $e_p=1$.  Define, for $\operatorname{Re}s>1$,
$$
\zeta_S(s)=\prod_{p\notin S}(1-p^{-s})^{-1}
=\zeta(s)\prod_{p\in S}(1-p^{-s}),
\tag{4.4}
$$
and for a nonprincipal quadratic character
$$
L_S(s,\chi_D)=\prod_{p\notin S}(1-\chi_D(p)p^{-s})^{-1}
=L(s,\chi_D)\prod_{p\in S}(1-\chi_D(p)p^{-s}).
\tag{4.5}
$$
When $D$ is a square we interpret $L_S(s,\chi_D)=\zeta_S(s)$.

From m4, Theorem 4.1 (accepted) and elementary algebra we record the
local factors valid for every $p\notin S$:
$$
\begin{aligned}
d=2m:\quad
Z_{Q,p}(\sigma)
&=\frac{(p-1)(p^m-e_p)}{(p-q)(p^m-e_p q)}
=(1-p^{-1})\frac{1-e_p p^{-m}}
 {(1-p^{-1-\sigma})(1-e_p p^{-m-\sigma})},\\
d=2m+1:\quad
Z_{Q,p}(\sigma)
&=\frac{(p-1)(p^d-q)}{(p-q)(p^d-q^2)}
=(1-p^{-1})\frac{1-p^{-d-\sigma}}
 {(1-p^{-1-\sigma})(1-p^{-d-2\sigma})},
\end{aligned}
\tag{4.6}
$$
where $q=p^{-\sigma}$.  The symbolic identities are checked in
`polynomial_adelic_checks.py` (all `True`).

**Theorem 4.1 (quadratic adelic KK densities).**  For $\operatorname{Re}\sigma>0$
the following limits exist and equal the displayed meromorphic functions:
$$
\boxed{
\begin{array}{ll}
d=1: & \displaystyle
\mathcal Z_{Q,S}(\sigma)
=e^{-\gamma}C_S^{-1}\zeta_S(1+2\sigma),\\[3mm]
d=2m,\ D\ \text{non-square}: & \displaystyle
\mathcal Z_{Q,S}(\sigma)
=e^{-\gamma}C_S^{-1}
 \frac{\zeta_S(1+\sigma)L_S(m+\sigma,\chi_D)}{L_S(m,\chi_D)},\\[3mm]
d=2m,\ m\ge2,\ D\ \text{square}: & \displaystyle
\mathcal Z_{Q,S}(\sigma)
=e^{-\gamma}C_S^{-1}
 \frac{\zeta_S(1+\sigma)\zeta_S(m+\sigma)}{\zeta_S(m)},\\[3mm]
d=2,\ D\ \text{square}: & \displaystyle
\mathcal Z_{Q,S}(\sigma)
=e^{-2\gamma}C_S^{-2}\zeta_S(1+\sigma)^2,\\[3mm]
d=2m+1\ (d\ge1): & \displaystyle
\mathcal Z_{Q,S}(\sigma)
=e^{-\gamma}C_S^{-1}
 \frac{\zeta_S(1+\sigma)\zeta_S(d+2\sigma)}{\zeta_S(d+\sigma)} .
\end{array}}
\tag{4.7}
$$
The Mertens index is $r_Q=2$ in the split binary case $d=2$, $D$ a
square, and $r_Q=1$ in all other cases.  The formula for $d=2m+1$
includes $d=1$ by cancellation
$\zeta_S(1+\sigma)/\zeta_S(1+\sigma)=1$.  The all-prime version is
obtained by multiplying by the finite bad factor:
$$
\mathcal Z_Q^{\mathrm{all}}(\sigma)
:=\lim_{X\to\infty}(\log X)^{r_Q}\prod_{p\le X}Z_{Q,p}(\sigma)
=\left(\prod_{p\in S}Z_{Q,p}(\sigma)\right)\mathcal Z_{Q,S}(\sigma).
\tag{4.7a}
$$
The same convention applies to the cusp in Theorem 5.1.

*Proof.*  For $p\notin S$, factor out $(1-p^{-1})$ from (4.6).  In the
even case the remaining factor is
$$
R_p(\sigma)=\frac{1-\chi_D(p)p^{-m}}
 {(1-p^{-1-\sigma})(1-\chi_D(p)p^{-m-\sigma})}.
\tag{4.8}
$$
If $\chi_D$ is nonprincipal, multiplying over $p\notin S$ and using
$\prod_{p\notin S}(1-\chi_D(p)p^{-s})^{-1}=L_S(s,\chi_D)$ gives
$$
\prod_{p\notin S}R_p(\sigma)
=\zeta_S(1+\sigma)\frac{L_S(m+\sigma,\chi_D)}{L_S(m,\chi_D)}.
\tag{4.9}
$$
If $D$ is a square, $\chi_D(p)=1$ for $p\notin S$.  Then for $m\ge2$
(4.8) is
$(1-p^{-m})/[(1-p^{-1-\sigma})(1-p^{-m-\sigma})]$, whose product is
$\zeta_S(1+\sigma)\zeta_S(m+\sigma)/\zeta_S(m)$.  For $m=1$ the same
expression would contain $\zeta_S(1)$ in the denominator; instead one
must factor out $(1-p^{-1})^2$:
$$
Z_{Q,p}(\sigma)=\left(\frac{1-p^{-1}}{1-p^{-1-\sigma}}\right)^2,
\tag{4.10}
$$
so $r_Q=2$ and the product is $\zeta_S(1+\sigma)^2$.

For $d=2m+1$, the remaining factor is
$$
R_p(\sigma)=\frac{1-p^{-d-\sigma}}
 {(1-p^{-1-\sigma})(1-p^{-d-2\sigma})},
\tag{4.11}
$$
whose product over $p\notin S$ is
$\zeta_S(1+\sigma)\zeta_S(d+2\sigma)/\zeta_S(d+\sigma)$.  In all cases
the factors satisfy the hypothesis of Lemma 2.3 on compact subsets of
$\operatorname{Re}\sigma>0$ (absolute convergence except for the
conditionally convergent numerator at $m=1$ in the nonprincipal case,
which converges to the finite nonzero value $1/L_S(1,\chi_D)$ by
Dirichlet's theorem).  Lemma 2.1 now gives (4.7).  $\square$

**Corollary 4.2 (poles, zeros, residues, functional equations).**
We list the structure of the good-prime zeta (4.7); finite $S$-factors
only add zeros/poles on finitely many vertical lines and do not change
the statements in $\operatorname{Re}\sigma>0$.

(a) In $\operatorname{Re}\sigma>0$ every function in (4.7) is holomorphic
and nonvanishing; the boundary point $\sigma=0$ is a pole:
- $d=1$: simple pole, residue $e^{-\gamma}C_S^{-1}/2$;
- $d=2m$ nonprincipal: simple pole, residue $e^{-\gamma}C_S^{-1}$;
- $d=2m,\ m\ge2$, square $D$: simple pole, residue $e^{-\gamma}C_S^{-1}$;
- $d=2$, square $D$: double pole, leading coefficient
  $e^{-2\gamma}C_S^{-2}\sigma^{-2}$;
- $d=2m+1$ odd: simple pole, residue $e^{-\gamma}C_S^{-1}$.

(b) Analytic continuation and divisor:
- $d=1$: poles at $\sigma=0$; zeros at $(\rho-1)/2$ for zeros $\rho$ of
  $\zeta$ and at $-(2k+1)/2$ ($k\ge1$).
- $d=2m$ nonprincipal: poles at $\sigma=0$ only in
  $\operatorname{Re}\sigma>-m$; zeros are those of $L_S(m+\sigma,\chi_D)$,
  i.e. $\sigma=\rho_\chi-m$ for zeros $\rho_\chi$ of $L(s,\chi_D)$, plus
  the zeros of $\zeta_S(1+\sigma)$ (for example $\sigma=\rho-1$).
  Under GRH the nontrivial $L$-zeros lie on
  $\operatorname{Re}\sigma=-m+1/2$.
- $d=2m,\ m\ge2$, square $D$: poles at $\sigma=0$ and $\sigma=1-m$;
  zeros at zeros of $\zeta_S(1+\sigma)$ and $\zeta_S(m+\sigma)$.
- $d=2$, square $D$: double pole at $\sigma=0$; zeros are double zeros
  coming from $\zeta_S(1+\sigma)$.
- $d=2m+1$ odd: poles at
  $$
  \sigma=0,\qquad \sigma=\frac{1-d}{2},\qquad
  \sigma=\rho-d\quad(\rho\ \text{a zero of }\zeta),
  \tag{4.12}
  $$
  and zeros at $\sigma=\rho-1$ ($\zeta$-zeros from the numerator
  $\zeta_S(1+\sigma)$), at $\sigma=(\rho-d)/2$ (from
  $\zeta_S(d+2\sigma)$), and at $\sigma=1-d$ (from the pole of
  $\zeta_S(d+\sigma)$ in the denominator).

(c) Functional equation.  With $\xi(z)=\pi^{-z/2}\Gamma(z/2)\zeta(z)$,
$\xi(z)=\xi(1-z)$, the odd-dimensional density
$\mathcal Z_{\rm odd}(\sigma)=e^{-\gamma}C_S^{-1}
\zeta_S(1+\sigma)\zeta_S(d+2\sigma)/\zeta_S(d+\sigma)$ (for $S=\varnothing$)
has completed form
$$
\Lambda_{\rm odd}(\sigma)
=\frac{\xi(1+\sigma)\xi(d+2\sigma)}{\xi(d+\sigma)}
\tag{4.13}
$$
(up to constants), whose functional equation under $\sigma\mapsto-\sigma$
is read directly from $\xi(z)=\xi(1-z)$:
$\xi(1+\sigma)\xi(d+2\sigma)/\xi(d+\sigma)$ maps to
$\xi(-\sigma)\xi(1-d-2\sigma)/\xi(1-d-\sigma)$.  For even $d$ the
completed form is
$\xi(1+\sigma)\Lambda_L(m+\sigma,\chi_D)$ (nonprincipal) or
$\xi(1+\sigma)\xi(m+\sigma)/\xi(m)$ (square $D$, $m\ge2$), with the
standard functional equation
$\Lambda_L(s,\chi_D)=\varepsilon_D\Lambda_L(1-s,\chi_D)$ for the real
quadratic character ($|\varepsilon_D|=1$).

*Proof.*  Read off (4.7) and use that $\zeta(s)\neq0$ for
$\operatorname{Re}s\ge1$ and $L(s,\chi_D)\neq0$ for
$\operatorname{Re}s\ge1$; for the residue at $\sigma=0$ use
$\zeta_S(1+\sigma)\sim1/\sigma$ and $\zeta_S(1+2\sigma)\sim1/(2\sigma)$.
$\square$

**Corollary 4.3 (binary Epstein identity).**  Let $Q(x,y)=x^2+y^2$,
$\chi=\chi_{-4}$, $\beta(s)=L(s,\chi_{-4})$.  Then
$$
Z_{Q,p}(\sigma)=\frac{(p-1)(p-\chi(p))}{(p-q)(p-\chi(p)q)}
\quad(p\ \text{odd}),
\tag{4.14}
$$
while at $p=2$ splitting $\mathbb Z_2^2$ by parities gives
$$
Z_{Q,2}(\sigma)
=\frac{\frac12+2^{-\sigma-2}}{1-2^{-2\sigma-2}}
=\frac{1/2}{1-2^{-1-\sigma}} .
\tag{4.15}
$$
For $\operatorname{Re}\sigma>0$,
$$
\mathcal Z_{Q,\{2\}}(\sigma)
:=e^{-\gamma}C_{\{2\}}^{-1}
 \frac{\zeta_{\{2\}}(1+\sigma)L_{\{2\}}(1+\sigma,\chi)}
 {L_{\{2\}}(1,\chi)}
=\frac{2e^{-\gamma}}{\pi}(1-2^{-1-\sigma})\,Z_Q^\infty(1+\sigma),
\tag{4.16}
$$
and including $p=2$,
$$
\boxed{\
\lim_{X\to\infty}\log X\prod_{p\le X}Z_{Q,p}(\sigma)
=Z_{Q,2}(\sigma)\frac{2e^{-\gamma}}{\pi}(1-2^{-1-\sigma})
 \,Z_Q^\infty(1+\sigma)\ } ,
\tag{4.17}
$$
where $Z_Q^\infty(t)=\sum_{(m,n)\ne(0,0)}(m^2+n^2)^{-t}=4\zeta(t)\beta(t)$
is the archimedean Epstein zeta (m4, (7.1)).  Equivalently,
$$
\lim_{X\to\infty}\log X\prod_{p\le X}Z_{Q,p}(\sigma)
=Z_{Q,2}(\sigma)\frac{8e^{-\gamma}}{\pi}
 (1-2^{-1-\sigma})\zeta(1+\sigma)\beta(1+\sigma).
\tag{4.18}
$$

*Proof.*  The local formula (4.14) is (4.6).  For $Z_{Q,2}$ split by the
four parity classes: both even contributes
$\frac14 2^{-2\sigma}Z_{Q,2}$; exactly one odd contributes $\frac12$;
both odd gives $Q=2\cdot\text{odd}$ and contributes
$\frac14 2^{-\sigma}$.  Solving gives (4.15).  Formula (4.16) is (4.7)
with $S=\{2\}$, $C_S=\frac12$, $L_S=L=\beta$ because $\chi(2)=0$ and
$\zeta_S(t)=\zeta(t)(1-2^{-t})$; using $\beta(1)=\pi/4$ and
$Z_Q^\infty(t)=4\zeta(t)\beta(t)$ gives the second equality.  Finally
(4.17) follows because the all-prime renormalized limit equals
$Z_{Q,2}(\sigma)$ times the good-prime limit: indeed
$\prod_{p\le X}Z_{Q,p}=Z_{Q,2}\prod_{p\le X,p\ne2}Z_{Q,p}$ and the
same $(\log X)$ counterterm is used.  $\square$

The archimedean Epstein zeta is the Mellin transform of the lattice
theta/heat trace: with
$\Theta_Q(t)=\sum_{(m,n)\in\mathbb Z^2}e^{-\pi tQ(m,n)}$,
$$
\int_0^\infty t^{s-1}\bigl(\Theta_Q(t)-1\bigr)\,dt
=\pi^{-s}\Gamma(s)Z_Q^\infty(s).
\tag{4.19}
$$
Thus (4.17) is equivalently a Mellin-transformed identity between the
renormalized product of all finite p-adic KK partition densities and the
archimedean theta/heat trace of the lattice $\mathbb Z^2$.

**Remark 4.4 (scope of the Epstein identity).**  The identity (4.17) is
special to binary quadratic forms with class number one: the archimedean
Epstein zeta of a positive definite binary form is $w\,\zeta(t)L(t,\chi_D)$
only for the principal form in a class-number-one order, whereas the
p-adic local factors (4.6) depend only on $d$ and the determinant
squareclass, not on the integral equivalence class.  For higher $d$ the
archimedean Epstein zeta involves additional Hecke/cusp data (for example
$d=4$, $\sum_{\mathbb Z^4}$ involves $\zeta(t)\zeta(t-1)$ and elementary
factors), while the p-adic global product (4.7) has different shifts
$\zeta(1+\sigma)\zeta(m+\sigma)/\zeta(m)$.  Thus (4.17) is a genuine
local-global coincidence, not a general all-place product formula.

---

## 5. The cusp dispersion $P=x^2+y^3$

**Theorem 5.1 (cusp adelic KK density).**  Let $P(x,y)=x^2+y^3$ and
$S=\{2\}$.  For every odd prime $p$, m4 Theorem 5.1 gives
$$
Z_{P,p}(\sigma)
=\frac{(p-1)(p^5+p^3q^2-p^3q-q^5)}{(p-q)(p^5-q^6)},
\qquad q=p^{-\sigma}.
\tag{5.1}
$$
It factors as
$$
Z_{P,p}(\sigma)=(1-p^{-1})
\frac{N_p(\sigma)}{(1-p^{-1-\sigma})(1-p^{-5-6\sigma})},
\qquad
N_p(\sigma)=1-p^{-2-\sigma}+p^{-2-2\sigma}-p^{-5-5\sigma}.
\tag{5.2}
$$
For $\operatorname{Re}\sigma>0$,
$$
\boxed{\
\mathcal Z_{P,\{2\}}(\sigma)
=\lim_{X\to\infty}\log X\prod_{\substack{p\le X\\p\ {\rm odd}}}Z_{P,p}(\sigma)
=2e^{-\gamma}\zeta_{\{2\}}(1+\sigma)\zeta_{\{2\}}(5+6\sigma)
 \prod_{p\ge3}N_p(\sigma)\ } .
\tag{5.3}
$$
The product $\prod_{p\ge3}N_p(\sigma)$ converges absolutely and locally
uniformly for $\operatorname{Re}\sigma>-1/2$.  Indeed, putting
$A=p^{-2-\sigma}$, $B=p^{-2-2\sigma}$, $C=p^{-5-5\sigma}$, the dominant
term for $\operatorname{Re}\sigma<0$ is $B$, so
$N_p(\sigma)=1+O(p^{-2-2\operatorname{Re}\sigma})$ there; the critical
line for absolute convergence is $\operatorname{Re}\sigma=-1/2$.
Hence (5.3), with $\zeta_{\{2\}}(1+\sigma)$ understood by meromorphic
continuation, is valid on $\operatorname{Re}\sigma>-1/2$.

To reach the pole $\sigma=-2/3$ of $\zeta_{\{2\}}(5+6\sigma)$, extract
further Euler factors.  Put
$$
F_p(\sigma):=\frac{(1-A)(1-C)}{1-B},
\qquad
H_p(\sigma):=\frac{N_p(\sigma)}{F_p(\sigma)}
 =\frac{N_p(\sigma)(1-B)}{(1-A)(1-C)} .
\tag{5.3b}
$$
Then
$$
\prod_{p\ge3}F_p(\sigma)
=\zeta_{\{2\}}(2+2\sigma)\,
 \zeta_{\{2\}}(2+\sigma)^{-1}\,
 \zeta_{\{2\}}(5+5\sigma)^{-1},
\tag{5.3c}
$$
and consequently
$$
\mathcal Z_{P,\{2\}}(\sigma)
=2e^{-\gamma}
 \frac{\zeta_{\{2\}}(1+\sigma)\zeta_{\{2\}}(5+6\sigma)
       \zeta_{\{2\}}(2+2\sigma)}
      {\zeta_{\{2\}}(2+\sigma)\zeta_{\{2\}}(5+5\sigma)}
 H(\sigma),
\qquad H(\sigma):=\prod_{p\ge3}H_p(\sigma).
\tag{5.3d}
$$
Here $H$ is holomorphic and nonvanishing on
$\operatorname{Re}\sigma>-3/4$.  Indeed, on this half-plane
$A,B,C\to0$ uniformly as $p\to\infty$, and
$$
\log H_p(\sigma)
 =-B^2+AB-AC+BC
 +O\bigl(\text{terms of total degree }\ge3\text{ in }A,B,C\bigr),
\tag{5.3e}
$$
whose leading exponent is $-4-4\operatorname{Re}\sigma$ (from $B^2$).
All monomials in (5.3e) have $p$-exponents
$2a+2b+5c+(a+2b+5c)\operatorname{Re}\sigma$ with $a+b+c\ge2$; on any
compact subset of $\operatorname{Re}\sigma>-3/4$ these are at most
$-1-\eta$ for some $\eta>0$, so the sum over $p$ converges absolutely
and locally uniformly.  (The bound $O(p^{-4-2\sigma})$ is not uniform
for $\operatorname{Re}\sigma<0$: $B^2=p^{-4-4\sigma}$ dominates the
$A^2$ term $p^{-4-2\sigma}$.)  This extraction still reaches the needed
point $\sigma=-2/3$.

Consequently (5.3d) gives meromorphic continuation of
$\mathcal Z_{P,\{2\}}$ to $\operatorname{Re}\sigma>-3/4$.  In this
half-plane the simple poles are at
$$
\sigma=0,\qquad \sigma=-\frac23,\qquad \sigma=-\frac12
\tag{5.3f}
$$
(from $\zeta_{\{2\}}(1+\sigma)$, $\zeta_{\{2\}}(5+6\sigma)$ and
$\zeta_{\{2\}}(2+2\sigma)$ respectively).  The denominator zeta factors
have arguments $2+\sigma$ and $5+5\sigma$ with real part $>5/4>1$, hence
no zeros there, and $H$ is nonvanishing; zeros come from the three
numerator zeta factors.  At $\sigma=-3/4$ the bounding series
$\sum_p p^{-1}$ for the $B^2$ term diverges, so the Euler product for
$H$ ceases to converge there; no meromorphic continuation past
$\operatorname{Re}\sigma=-3/4$ is asserted here (see Section 8).  At
$\sigma=0$, $N_p(0)=1-p^{-5}$, $H(0)=1$, and
$\prod_{p\ge3}N_p(0)=\zeta_{\{2\}}(5)^{-1}$, so the residue is exactly
$$
\operatorname*{Res}_{\sigma=0}\mathcal Z_{P,\{2\}}(\sigma)
=2e^{-\gamma}\zeta_{\{2\}}(5)\,\zeta_{\{2\}}(5)^{-1}
=2e^{-\gamma}.
\tag{5.3g}
$$

*Proof.*  Factor the numerator and denominator of (5.1).  With
$u=1/p$ and $q=p^{-\sigma}$ one computes
$$
\frac{Z_{P,p}(\sigma)}{1-p^{-1}}
=\frac{1-qu^2+q^2u^2-q^5u^5}{(1-qu)(1-q^6u^5)}
=\frac{N_p(\sigma)}{(1-p^{-1-\sigma})(1-p^{-5-6\sigma})}.
\tag{5.4}
$$
The identity is checked symbolically in the script.  Since
$N_p(\sigma)=1+O(p^{-2-2\operatorname{Re}\sigma})$ for
$\operatorname{Re}\sigma>-1/2$, the product $\prod_{p\ge3}N_p$
converges absolutely there.  For $\operatorname{Re}\sigma>0$, the two
zeta Euler products give $\zeta_{\{2\}}(1+\sigma)$ and
$\zeta_{\{2\}}(5+6\sigma)$; the extraction (5.3b)--(5.3e) proves the
meromorphic continuation to $\operatorname{Re}\sigma>-3/4$.  Finally
$C_{\{2\}}=1/2$ gives $e^{-\gamma}C_{\{2\}}^{-1}=2e^{-\gamma}$.
$\square$

**Remark 5.2.**  Unlike the monomial and quadratic cases, the remaining
Euler product $\prod_{p\ge3}N_p(\sigma)$ has factors
$1-p^{-2-\sigma}+p^{-2-2\sigma}-p^{-5-5\sigma}$ which are not a single
linear Euler factor $1-\chi(p)p^{-as-b}$.  Whether this product can be
written as a finite product of Riemann zeta and Dirichlet $L$-functions,
and its precise natural boundary beyond the certified half-plane
$\operatorname{Re}\sigma>-3/4$, are left open (see Section 8).  The
explicit poles at $\sigma=0,-2/3,-1/2$ in (5.3f) should be compared with
the local cusp poles at $\operatorname{Re}\sigma=-1$ and $-5/6$ (m4,
Corollary 5.2): global poles are not simply unions of local poles.

---

## 6. The physical half-plane: divergence and no-go theorems

Let $\sigma=-\alpha s$, so that $s>0$ corresponds to the physical
spectral half-plane $\operatorname{Re}\sigma<0$.  The local integral
$Z_{P,p}(-\alpha s)$ may be finite (indeed it is for
$0<s<\operatorname{lct}(P)/\alpha$), but the global product over primes
is badly divergent.

**Theorem 6.1 (physical divergence).**  Let $s>0$ be real and below the
local convergence abscissa:
$\alpha s<\operatorname{lct}(P)$ (so $0<\alpha s<1$ in all cases below
except monomial where $m_i\alpha s<1$).  Then as $X\to\infty$:

(i) **Monomial** $P=\prod_{i=1}^r x_i^{m_i}$:
$$
\log\prod_{p\le X}Z_{P,p}(-\alpha s)
=\sum_{i=1}^r\frac{X^{m_i\alpha s}}{m_i\alpha s\log X}
-r\log\log X
+o\!\left(\frac{X^{m_{\max}\alpha s}}{\log X}\right).
\tag{6.1}
$$

(ii) **Quadratic** $Q$ with $d\ge2$:
$$
\log\prod_{\substack{p\le X\\p\notin S}}Z_{Q,p}(-\alpha s)
=\frac{c_Q\,X^{\alpha s}}{\alpha s\log X}
-r_Q\log\log X
+o\!\left(\frac{X^{\alpha s}}{\log X}\right),
\tag{6.2}
$$
where $c_Q=2$ if $d=2$ and $D$ is a square (split binary), and $c_Q=1$
otherwise; $r_Q$ is the Mertens index from Theorem 4.1.  For $d=1$,
$$
\log\prod_{p\le X}Z_{Q,p}(-\alpha s)
=\frac{X^{2\alpha s}}{2\alpha s\log X}
-\log\log X
+o\!\left(\frac{X^{2\alpha s}}{\log X}\right).
\tag{6.3}
$$

(iii) **Cusp** $P=x^2+y^3$.  Put $\rho=\alpha s$ and
$0<\rho<5/6$, and let $\delta(\rho):=\max(\rho,6\rho-4)>0$.  Then
$$
\log\prod_{\substack{p\le X\\p\ {\rm odd}}}Z_{P,p}(-\rho)
=\frac{X^{\rho}}{\rho\log X}
+\mathbf 1_{\rho>2/3}\frac{X^{6\rho-4}}{(6\rho-4)\log X}
-\log\log X
+o\!\left(\frac{X^{\delta(\rho)}}{\log X}\right).
\tag{6.4}
$$
Equivalently, the leading behavior is
$$
\log\prod_{\substack{p\le X\\p\ {\rm odd}}}Z_{P,p}(-\rho)
\sim
\begin{cases}
\dfrac{X^\rho}{\rho\log X}, & 0<\rho<\dfrac45,\\[3mm]
\dfrac52\,\dfrac{X^{4/5}}{\log X}, & \rho=\dfrac45,\\[3mm]
\dfrac{X^{6\rho-4}}{(6\rho-4)\log X}, & \dfrac45<\rho<\dfrac56.
\end{cases}
\tag{6.4a}
$$
In particular the leading exponent changes from $\rho$ to $6\rho-4$
at $\rho=4/5$; the second denominator $(1-p^{-5+6\rho})^{-1}$ of the
local cusp factor, not the numerator $N_p$, is responsible for the
change of regime on $(4/5,5/6)$.

*Proof.*  We prove (i), the others being analogous.  Put
$\rho=\alpha s$ and $\delta_i=m_i\rho\in(0,1)$.  From (1.2), for $p$
large,
$$
\log Z_{P,p}(-\rho)
=\sum_{i=1}^r\left[\log(1-p^{-1})
 -\log(1-p^{-1+\delta_i})\right].
\tag{6.5}
$$
Now $-\log(1-p^{-1+\delta_i})
=\sum_{k\ge1}p^{-k(1-\delta_i)}/k$.  The $k=1$ term is
$p^{-1+\delta_i}$; by Lemma 2.2 its sum is
$X^{\delta_i}/(\delta_i\log X)+O(X^{\delta_i}/\log^2X)$.  For $k\ge2$,
if $2(1-\delta_i)>1$ the series over $p$ converges, while if
$2(1-\delta_i)\le1$ the $k=2$ sum is at most
$O(X^{2\delta_i-1}/\log X)=o(X^{\delta_i}/\log X)$ because
$2\delta_i-1<\delta_i$ for $\delta_i<1$; the terms with $k\ge3$ have
exponents $k\delta_i-(k-1)\le2\delta_i-1$ and are smaller.  Also
$\sum_{p\le X}\log(1-p^{-1})=-\log\log X+O(1)$ by Lemma 2.1.  This gives
(6.1).  For (6.2), expand (4.6) at $\sigma=-\rho$:
- for $d=2m$, $m\ge2$ (or $d=2m+1$, $d\ge3$), all factors except
  $(1-p^{-1+\rho})^{-1}$ and $(1-p^{-1})^{-1}$ are summable, giving
  leading $\sum p^{-1+\rho}$ and $-\log\log X$;
- for $d=2$, $e_p=\chi_D(p)$,
  $$
  Z_{Q,p}(-\rho)=\frac{(1-p^{-1})(1-\chi_D(p)p^{-1})}
  {(1-p^{-1+\rho})(1-\chi_D(p)p^{-1+\rho})},
  $$
  whose logarithm has leading first-order term
  \((1+\chi_D(p))p^{-1+\rho}\).  If $\chi_D$ is principal this is
  $2p^{-1+\rho}$ (giving $c_Q=2$, $r_Q=2$); if nonprincipal, Lemma 2.2
  gives $c_Q=1$ and the remaining terms give $r_Q=1$.
For $d=1$, (4.6) reduces to
$Z_{Q,p}(-\rho)=(1-p^{-1})/(1-p^{-1+2\rho})$, giving (6.3) with
$\delta=2\rho$.  For the cusp, put $\rho=\alpha s\in(0,5/6)$ and use (5.2):
$$
Z_{P,p}(-\rho)=(1-p^{-1})
 \frac{1-p^{-2+\rho}+p^{-2+2\rho}-p^{-5+5\rho}}
 {(1-p^{-1+\rho})(1-p^{-5+6\rho})}.
\tag{6.4b}
$$
For $0<\rho<5/6$ the numerator satisfies
$$
\log\bigl(1-p^{-2+\rho}+p^{-2+2\rho}-p^{-5+5\rho}\bigr)
=-p^{-2+\rho}+p^{-2+2\rho}-p^{-5+5\rho}+O(p^{-4+4\rho}),
\tag{6.4c}
$$
where $p^{-2+2\rho}$ is the dominant numerator correction for
$\rho>0$ (it is not $O(p^{-2+\rho})$), and the quadratic error
$p^{-4+4\rho}$ dominates the other degree-$\ge2$ terms.  Summing, each of the three positive exponents $2\rho-1$, $5\rho-4$,
$4\rho-3$ is strictly smaller than $\delta(\rho)=\max(\rho,6\rho-4)$
whenever it is positive (at the boundary values it gives at most
$\log\log X$), so
$$
\sum_{p\le X}\bigl(-p^{-2+\rho}+p^{-2+2\rho}-p^{-5+5\rho}+O(p^{-4+4\rho})\bigr)
=o\!\left(\frac{X^{\delta(\rho)}}{\log X}\right).
$$  For the two denominator factors,
$$
-\log(1-p^{-1+\rho})
=\sum_{k\ge1}\frac{p^{-k(1-\rho)}}k,
\qquad
-\log(1-p^{-5+6\rho})
=\sum_{k\ge1}\frac{p^{-k(5-6\rho)}}k .
$$
The $k=1$ term of the first sum gives
$X^\rho/(\rho\log X)+O(X^\rho/\log^2X)$; its $k\ge2$ terms are
$o(X^\rho/\log X)$.  The $k=1$ term of the second sum is
$\sum_{p\le X}p^{-5+6\rho}$: it is $O(1)$ for $\rho<2/3$,
$O(\log\log X)$ at $\rho=2/3$, and
$X^{6\rho-4}/((6\rho-4)\log X)(1+o(1))$ for $\rho>2/3$; its $k\ge2$
terms have exponents $k(5-6\rho)$ with
$1-k(5-6\rho)\le 6\rho-4$ for $k\ge2$, hence are
$o(X^{\delta(\rho)}/\log X)$.  Finally
$\sum_{p\le X}\log(1-p^{-1})=-\log\log X+O(1)$ by Lemma 2.1.
Combining these estimates gives (6.4) and (6.4a).  $\square$

**Corollary 6.2 (no $s$-independent multiplicative renormalization in
the physical strip).**  Let $P$ be any of the polynomials above and
$0<s<s_{\mathrm{loc}}(P):=\operatorname{lct}(P)/\alpha$.  There is no
function $A(X)$ independent of $s$ such that
$$
A(X)\prod_{\substack{p\le X\\p\notin S}}\zeta_{P,p}(s)
\tag{6.6}
$$
converges to a finite nonzero limit for every $s$ in a nonempty open
subset $U\subset(0,s_{\mathrm{loc}}(P))$.

*Proof.*  Suppose such $A$ existed.  Choose two distinct real
$s_1,s_2\in U$.  Then the ratio of (6.6) at $s_1$ and $s_2$ must tend
to a finite nonzero limit (the $A(X)$'s cancel).  But by Theorem 6.1 the
logarithm of this ratio equals
$$
\frac{c_1X^{\delta_1}}{\delta_1\log X}
-\frac{c_2X^{\delta_2}}{\delta_2\log X}
-(r_1-r_2)\log\log X
+o\!\left(\frac{X^{\max(\delta_1,\delta_2)}}{\log X}\right),
\tag{6.7}
$$
with $c_j>0$, $\delta_1\ne\delta_2>0$ (for monomials and quadratics
$\delta_j$ is a positive constant multiple of $s_j$; for the cusp
$\delta_j=\max(\alpha s_j,6\alpha s_j-4)$ is strictly increasing in
$s_j$; at the breakpoint the two positive coefficients add).  If $\delta_1>\delta_2$ this tends to
$+\infty$, if $\delta_2>\delta_1$ to $-\infty$, contradiction.
$\square$

In particular no power $(\log X)^A$, no $e^{cX}$ with constant $c$, and
no $e^{c\theta(X)}$ can renormalize the product in the physical strip;
a counterterm must depend on $s$ through
$\exp(\sum_i\sum_{p\le X}p^{-1+m_i\alpha s})$ or its analogue, which is
not a canonical $s$-independent local product.  This is the sharp
dichotomy: in the convergence strip $\operatorname{Re}s<0$ the Mertens
renormalization is canonical and exact; in the physical strip
$\operatorname{Re}s>0$ only analytic continuation of the resulting
$\zeta/L$ functions is available.

**Proposition 6.3 (incompatibility with compact-circle models).**
Let $\mathcal Z^{\mathrm{ren}}_P(s)=\mathcal Z_{P,S}(-\alpha s)$ be any
renormalized polynomial-dispersion zeta from Theorems 3.1, 4.1 or 5.1.
Then:

(a) $\mathcal Z^{\mathrm{ren}}_P$ has a pole at $s=0$ (order $r$ for
monomials, order $1$ for quadratics and cusp, order $2$ for the split
binary quadratic).

(b) The archimedean circle spectral zeta $2R^{2s}\zeta(2s)$ is
holomorphic at $s=0$ with value $-1$, and has its unique pole at
$s=1/2$ (with trivial zeros at negative integers).

(c) The local compact-circle p-adic zeta
$\zeta_{\alpha,L,p}(s)=(p-1)|L|_p^{\alpha s}/(p^{\alpha s}-p)$ is
holomorphic at $s=0$ with finite nonzero value $-1$, and has poles at
$s=1/\alpha+2\pi i k/(\alpha\log p)$, $k\in\mathbb Z$.

Consequently no identity of the form
$\mathcal Z^{\mathrm{ren}}_P(s)=A(s)\cdot 2R^{2s}\zeta(2s)$ or
$=A(s)\cdot\zeta_{\alpha,L,p}(s)$ can hold with $A(s)$ holomorphic and
nonzero at $s=0$; the singularity sets and zero distributions are
incompatible (compare also the $L$-zeros in Corollary 4.2 with the
trivial zeros of the circle zeta).  The prime-restricted archimedean
tower $2R^{2s}P(2s)$ (reviewed in the problem context), whose natural
boundary is $\operatorname{Re}s=0$, is likewise incompatible with the
meromorphic function $\mathcal Z^{\mathrm{ren}}_P(s)$.  Thus the
compact-circle local models and the polynomial-dispersion local models
cannot be two localizations of one and the same global multiplicative
adelic spectral zeta.

*Proof.*  Immediate from the explicit formulas; note that the
characteristic feature is structural, not a normalization constant: a
pole at $s=0$ cannot be removed by multiplying by a unit.

**Remark 6.4 (what a global framework can and cannot be).**
The results give a precise answer for polynomial dispersions:

- **Can:** one can define a canonical finite-place global zeta as the
  Mertens-renormalized Euler product (1.6); it converges in
  $\operatorname{Re}s<0$ and extends meromorphically with exact
  $\zeta/L$ factorizations, residues, zeros and functional equations.
  In the binary case it coincides, up to an explicit elementary factor,
  with the archimedean Epstein zeta at $1+\sigma$ (Corollary 4.3).
- **Cannot:** the naive product over all places cannot converge in the
  physical half-plane, cannot be made convergent there by any
  $s$-independent multiplicative counterterm (Corollary 6.2), and cannot
  be identified with the archimedean circle or local compact-circle
  zetas (Proposition 6.3).  The product formula (1.7) explains the
  structural obstruction on the adelic side: local weights multiply to
  $1$ on rational momenta, so a nontrivial global spectral object must
  involve quotienting/renormalization rather than a raw product.

---

## 7. Numerical and symbolic certification

The script [`polynomial_adelic_checks.py`](polynomial_adelic_checks.py)
(60-digit mpmath arithmetic; exact `sympy` algebra for identities) produces
[`polynomial_adelic_checks.txt`](polynomial_adelic_checks.txt).  It
performs five independent groups of checks.

### 7.1 Symbolic factorizations

The script verifies symbolically (with positive symbols $p,q,\sigma$,
$q=p^{-\sigma}$) all four identities used in the proofs:
monomial, even quadratic, odd quadratic, and cusp.  All evaluate to
`True`.

### 7.2 Brute-force local integrals

For $p=3$, $K=5$ and $p=5$, $K=4$, the script sums
$|P(x,y)|_p^\sigma$ over all residue classes modulo $p^K$ with
$\sigma=2$, giving rigorous lower/upper bounds (width $p^{-K\sigma}$
from the zero classes).  The closed formulas of (1.2), (4.6), (5.1)
lie inside the intervals.  Representative outputs:

```
mono p=3: formula=0.4464851458946110863269642  brute_mid=0.4464859588259928090690113  width=3.55e-6
quad p=3: formula=0.8901098901098901098901099  brute_mid=0.8901098994276474623932448  width=2.32e-8
cusp p=3: formula=0.6847103084309755925980165  brute_mid=0.6847103290399285000128117  width=1.16e-7
```

The $p=2$ formula (4.15) for $x^2+y^2$ is checked by the same residue
sum for $K=4,6,8,9$; e.g. at $K=9$,
formula $=0.571428571428571429$, brute midpoint
$=0.5714285708963871$, width $7.45\times10^{-9}$.

### 7.3 Renormalized Euler products vs closed forms

Products over all $p\le 500000$ are compared at 60-digit precision to
Theorem 4.1 and 5.1 after dividing by the exact finite Mertens product
$\prod_{p\le X,p\notin S}(1-p^{-1})^{r_Q}$, so that the comparison
isolates the Euler product $\prod R_p(\sigma)$.  Representative results
(the residual is tail-limited; see below):

| $P$ | $S$ | $r$ | $R_X$ | $R_{\rm pred}$ | $|R_X-R_{\rm pred}|$ |
|---|---:|---:|---:|---:|---:|
| $x^2$, $\sigma=1$ | $\varnothing$ | 1 | $1.2020569031594178$ | $\zeta(3)=1.2020569031595943$ | $1.77\times10^{-13}$ |
| $xy^3$, $\sigma=1$ | $\varnothing$ | 2 | $1.7803501053968993$ | $\zeta(2)\zeta(4)=1.7803503584727860$ | $2.53\times10^{-7}$ |
| $x^2+y^2$, $\sigma=1$ | $\{2\}$ | 1 | $1.4386966317577894$ | $1.4387953908040806$ | $9.88\times10^{-5}$ |
| $x^2-y^2$, $\sigma=1$ | $\{2\}$ | 2 | $1.5220166146984397$ | $1.5220170474062881$ | $4.33\times10^{-7}$ |
| $x^2+y^2+z^2$, $\sigma=1$ | $\{2\}$ | 1 | $1.2213542661041972$ | $1.2213544397191020$ | $1.74\times10^{-7}$ |
| $x_1^2+\cdots+x_4^2$, $\sigma=1$ | $\{2\}$ | 1 | $1.0517997902644905$ | $1.0517997902646450$ | $1.54\times10^{-13}$ |
| $x_1^2+x_2^2+x_3^2+3x_4^2$, $\sigma=1$ | $\{2,3\}$ | 1 | $1.1431995808642630$ | $1.1431997434622479$ | $1.63\times10^{-7}$ |
| $x^2+y^3$, $\sigma=1$ | $\{2\}$ | 1 | $1.1905350045397368$ | $1.1905351737736987$ | $1.69\times10^{-7}$ |

The slow $9.9\times10^{-5}$ residual for $x^2+y^2$ is exactly the
conditional tail of $\prod_p(1-\chi_{-4}(p)/p)$ (Dirichlet $L(1,\chi)$);
the $10^{-7}$ residuals are tails $\sum_{p>X}p^{-2}\sim1/(X\log X)$.
The saved output keeps 30-digit values; for instance the monomial row is
$R_X=1.20205690315941775551495931025$ versus
$\zeta(3)=1.20205690315959428539973816151$, and the complex
$x^2+y^2$ row is
$1.4007099936761497133-0.095578961854063166687i$ versus
$1.4008058653129727673-0.095585334961346419553i$.
Complex checks at $\sigma=0.8+0.4i$ (monomial) and $\sigma=1+0.3i$
(quadratic) match to $3.8\times10^{-11}$ and $9.6\times10^{-5}$
respectively.  The all-prime identity (4.17) including $p=2$ gives
$1.0769008032316721$ versus prediction $1.0771004227723651$ (difference
$2.0\times10^{-4}$).  This difference is accounted for by two finite-$X$
effects: the Mertens factor
$\log X\prod_{p\le X,p\ne2}(1-p^{-1})=1.1227879$ versus its asymptotic
value $2e^{-\gamma}=1.1229190$, and the conditional $L(1,\chi)$ tail of
the good-prime product; the exact finite-Mertens comparison in the table
above isolates the latter.  Dividing the all-prime product by the exact
finite all-prime Mertens product gives
$R_{\mathrm{all},X}=1.9182622$ versus
$R_{\mathrm{all,pred}}=\frac43 R_{\mathrm{pred}}=1.9183939$ (difference
$1.3\times10^{-4}$), again the conditional $L$-tail.

### 7.4 Physical-half-plane divergence

For monomial $x^2$ ($\alpha=1$, $s=0.25$, $\delta=0.5$), quadratic
$x^2+y^2$ ($s=0.5$) and cusp at $s=0.5$ and $s=0.82$, the script
computes $\log\prod_{p\le X}Z_{P,p}(-\alpha s)$ for
$X=10^3,10^4,10^5,5\cdot10^5$ and compares with Theorem 6.1.  At
$X=5\cdot10^5$, monomial gives $\log P_X=131.771$ vs leading $107.771$
(ratio $1.223$, approaching $1$ with the expected
$O(1/\log X)$ correction); quadratic and cusp at $s=0.5$ give $131.404$
and $133.171$, respectively, with the same leading term $107.771$.  At
the cusp point $s=0.82\in(4/5,5/6)$ one has $\rho=0.82$ and
$6\rho-4=0.92>\rho$; the script obtains at $X=5\cdot10^5$
$\log P_X=26034.8$, while
$X^{0.82}/(0.82\log X)=4378.5$ and
$X^{0.92}/(0.92\log X)=14496.1$, and
$\log P_X/(\text{lead}_1+\text{lead}_2)=1.379$, decreasing from
$1.892$ at $X=10^3$.  This confirms the change of leading regime at
$\rho=4/5$ in (6.4a).  In all cases the growth is much faster than
logarithmic, confirming the physical-strip divergence.

### 7.5 Reproducibility

Run
```
python3 polynomial_adelic_checks.py > polynomial_adelic_checks.txt
```
from this directory.  All arithmetic is exact symbolic (`sympy`) or
60-digit `mpmath`; no random or external data are used.

---

## 8. Proved / computed / open ledger

| Item | Status | Where |
|---|---|---|
| Monomial renormalized Euler product = $e^{-r\gamma}\prod\zeta(1+m_i\sigma)$ | Proved | Thm 3.1 |
| Convergence domain $\operatorname{Re}\sigma>0$; local gap | Proved | Thm 3.1, Cor 3.2(d) |
| Quadratic good-prime products in all $d$, $D$ cases | Proved | Thm 4.1 |
| Pole/zero/residue/functional-equation structure | Proved | Cor 4.2 |
| Binary $x^2+y^2$ all-prime identity with archimedean Epstein | Proved | Cor 4.3 |
| Cusp global product with $N_p$ factors; $\prod N_p$ converges for $\operatorname{Re}\sigma>-1/2$ | Proved | Thm 5.1 |
| Physical-half-plane divergence asymptotics | Proved | Thm 6.1 |
| No $s$-independent multiplicative renormalization in physical strip | Proved | Cor 6.2 |
| Incompatibility with circle and compact p-adic zetas | Proved | Prop 6.3 |
| $p=2$ local integral for $x^2+y^2$ | Proved | (4.15) |
| Symbolic/local/global/numerical checks (60 digits) | Computed | Section 7 and script |
| Cusp extraction $F_p$ and continuation to $\operatorname{Re}\sigma>-3/4$; poles $0,-2/3,-1/2$ | Proved | Thm 5.1, (5.3b)-(5.3g) |
| Analytic continuation / natural boundary of cusp $H$ beyond $\operatorname{Re}\sigma=-3/4$ | Open | Remark 5.2 |
| Non-factorization of cusp product into $\zeta/L$ | Open | Remark 5.2 |
| General Newton-nondegenerate $P$: Mertens index and global product | Open | — |
| All-place (including archimedean) identity for non-binary $Q$ | Open | Remark 4.4 |
| Global self-adjoint operator on an adele quotient realizing (1.6) | Obstructed by product formula; precise realization open | Remark 6.4 |
| p-adic interpolation of these global zeta/L values | Belongs to d2 | — |

### Assumptions

- PNT/Mertens for (2.1)--(2.3) and Theorem 6.1 (unconditional).
- PNT in arithmetic progressions for the nonprincipal quadratic divergence
  in Theorem 6.1(ii) (unconditional, Dirichlet).
- Local Igusa formulas (1.1), (4.6), (5.1) are quoted from the accepted
  m4 report; the $p=2$ formula (4.15) is proved here.
- No RH is assumed; GRH is mentioned only as a conditional description
  of zero locations in Corollary 4.2(b).

### Files

- [`polynomial_adelic_checks.py`](polynomial_adelic_checks.py): reproducible
  60-digit symbolic/numerical verification.
- [`polynomial_adelic_checks.txt`](polynomial_adelic_checks.txt): complete
  saved output.
- Read-only inputs: `.ultramath/smxvenfuf/m4/report.md` (local Igusa
  formulas, accepted), `.ultramath/smxvenfuf/m2/report.md` (compact
  p-adic circle zeta), `.ultramath/smxvenfuf/m3/report.md` (multiplicative
  adelic $C_{\mathbb Q}^1$), `.ultramath/smxveokvc/m8/report.md` and
  `.ultramath/smxvenfuf/m5/report.md` (additive product-formula model,
  cited for contrast only).
