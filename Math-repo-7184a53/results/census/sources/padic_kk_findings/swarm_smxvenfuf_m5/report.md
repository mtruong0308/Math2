# Adelic Kaluza--Klein theory: the product-formula obstruction and the renormalized additive Laplacian

*Swarm `smxvenfuf`, member `m5`, direction `d4`.  All files cited below are in
`.ultramath/smxvenfuf/m5/`.*

## 0. Summary of results

We formulate Kaluza--Klein reduction on the compact **adelic circle**
$C_{\mathbb A}=\mathbb A_{\mathbb Q}/\mathbb Q$ (the adele ring modulo the
diagonal rationals) and prove four sharp structural results.

1. **Product-formula obstruction (Theorem 2.1).**  The Pontryagin dual of
   $C_{\mathbb A}$ is the discrete group $\mathbb Q$; the character
   $\chi_q(x)=\psi(qx)$ ($q\in\mathbb Q$) has "adelic momentum" $|q|_{\mathbb A}$.
   By the product formula $|q|_{\mathbb A}:=\prod_v |q|_v=1$ for every
   $q\in\mathbb Q^\times$.  Hence any KK Laplacian whose eigenvalue on the
   $q$-th mode is a function of $|q|_{\mathbb A}$ alone is scalar on the
   orthogonal complement of the constants: the product-formula Laplacian is
   $I-|\chi_0\rangle\langle\chi_0|$, has infinite multiplicity, is not compact,
   and its heat trace is $+\infty$ for every $t>0$.  There is no product-formula
   adelic KK mass tower.

2. **Finite-level collapse (Theorem 3.2).**  For every compact open subgroup
   $K\subset\mathbb A_{\mathbb Q,f}$ there is $N\in\mathbb Q_{>0}$ with
   $K=N\prod_p\mathbb Z_p$, and
   $$\mathbb A_{\mathbb Q}/(\mathbb Q+K)\;\cong\;\mathbb R/N\mathbb Z .$$
   Thus every finite-level adelic quotient of $C_{\mathbb A}$ is an
   archimedean circle; its KK Laplacian has modes $k/N$ and spectral zeta
   $2N^{2s}\zeta(2s)$, exactly the archimedean circle $S^1(L)$ of the dossier
   (up to the standard $2\pi$ convention).  No finite-level adelic quotient
   produces a genuinely p-adic or product-formula spectrum.

3. **Renormalized additive Laplacian (Lemma 4.1 and Theorems 4.2--4.3).**  The canonical
   additive renormalisation
   $$E_2(q):=\sum_v\bigl(|q|_v^2-1\bigr)\qquad(q\in\mathbb Q^\times),\qquad E_2(0):=0,$$
   is a finite sum (all but finitely many terms vanish), is nonnegative, and
   vanishes exactly at $q=\pm1$.  It is proper: $\{q:E_2(q)\le T\}$ is finite
   for every $T$.  Hence the diagonal operator
   $\Delta_{E_2}\chi_q=E_2(q)\chi_q$ is self-adjoint, positive, has compact
   resolvent, discrete spectrum with finite multiplicities, a three-dimensional
   kernel ($q=0,\pm1$), and finite heat trace
   $$\Theta_{E_2}(t)=1+2\sum_{\substack{a,b\ge1\\(a,b)=1}}e^{-tE_2(a/b)},\qquad t>0,$$
   which is real-analytic on $(0,\infty)$.

4. **No zeta function, no Mellin transform, no Euler product (Theorem
   5.1, Corollaries 5.2--5.3, Proposition 5.4).**  The counting function of positive eigenvalues satisfies, for
   all sufficiently large $T$,
   $$N_{E_2}^+(T):=\#\{q\in\mathbb Q:E_2(q)\in(0,T]\}
      \ \ge\ C_2\,e^{c\,T^{1/3}(\log T)^{1/3}}$$
   (and an explicit finite-$T$ lower bound is
   $(\prod_{p\le P}p)\lfloor\sqrt{T/2}\rfloor$ with
   $\sum_{p\le P}(p^2-1)\le T/2$).  Consequently
   $$\zeta_{E_2}(s):=\sum_{E_2(q)>0}E_2(q)^{-s}$$
   diverges for **every** $s\in\mathbb C$; the heat trace blows up as
   $t\to0^+$ faster than every $t^{-N}$ (in fact at least
   $\exp(c\,t^{-1/2}(\log(1/t))^{-1/6})$); the Mellin transform
   $\int_0^\infty t^{s-1}(\Theta_{E_2}(t)-3)\,dt$ diverges for every $s$; and
   $e^{-tE_2(q)}$ is not multiplicative, so there is no Euler product.
   Moreover (Theorem 5.5) the same failure occurs for **every** positive
   additive weight $w=(w_v)$: positivity forces $w_\infty/p^2\le w_p\le w_\infty p^2$,
   which still yields $N_w^+(T)\ge\exp(cT^{1/5}/(\log T)^{4/5})$.

5. **The prime-restricted KK tower is the single-prime stratum (Theorem 7.2).**
   For prime powers, $E_2(\pm p^n)=(p^n-p^{-n})^2$; in particular the
   prime-restricted zeta of the dossier is
   $$2\sum_p (p-p^{-1})^{-2s}
     =2\sum_{k\ge0}\binom{2s+k-1}{k}P(2s+2k),\qquad \Re s>\tfrac12,$$
   and it extends meromorphically to $\Re s>0$ with singularities
   $1/(2k),\rho/(2k)$ (squarefree $k$) and natural boundary $\Re s=0$,
   in exact agreement with Chapter 12 of the dossier.  The full adelic zeta
   $\zeta_{E_2}$ diverges because the composite strata proliferate faster than
   any power, even though every single-prime stratum is well behaved.

6. **Hecke/Tate contrast (Section 8).**  Every unitary Hecke character of
   $\mathbb Q$ is trivial on $\mathbb Q^\times$, and $\mathbb Q^\times$ acts
   transitively on $\mathbb Q^\times$; hence Hecke characters cannot split the
   additive adelic momenta.  Tate's unfolding identity shows that Hecke Euler
   products live in the Mellin transform on the multiplicative idele class
   group, not in the additive KK character spectrum.

All numerical checks are in `adelic_kk_checks.py` / `adelic_kk_checks.txt`
(high precision and certified intervals) and `exact_count.c` /
`exact_count.txt` (exact integer enumeration).

---

## 1. The adelic circle, characters, and the product formula

Let $\mathbb A=\mathbb A_{\mathbb Q}=\mathbb R\times\mathbb A_f$,
$\mathbb A_f=\prod'_p\mathbb Q_p$, be the adele ring of $\mathbb Q$.  Write
$|\cdot|_v$ for the normalised absolute value at the place $v$:
$|x|_\infty$ is the usual archimedean absolute value and
$|p|_p=p^{-1}$, $|x|_p=p^{-v_p(x)}$ for $x\in\mathbb Q_p^\times$.  Choose
Haar measure $dx=dx_\infty\prod_p dx_p$ with $dx_p(\mathbb Z_p)=1$ and
$dx_\infty$ Lebesgue.  Embed $\mathbb Q$ diagonally in $\mathbb A$.

**Lemma 1.1 (compactness and fundamental domain).**
$\mathbb Q$ is dense in $\mathbb A_f$, and
$$F:=[0,1)\times\prod_p\mathbb Z_p$$
is a fundamental domain for $\mathbb A/\mathbb Q$.  In particular
$C_{\mathbb A}:=\mathbb A/\mathbb Q$ is compact.

*Proof.*  For density: let $x_f\in\mathbb A_f$ and let
$K=\prod_p p^{n_p}\mathbb Z_p$ be a basic open subgroup ($n_p=0$ for almost
all $p$).  Enlarge the finite set $S$ of places with $n_p\ne0$ or
$x_p\notin\mathbb Z_p$.  By weak approximation/CRT in $\mathbb Z[1/N_S]$
($N_S=\prod_{p\in S}p$) choose $q\in\mathbb Q$, with denominator supported in
$S$, such that $q-x_p\in p^{n_p}\mathbb Z_p$ for $p\in S$; then
$q-x_p\in\mathbb Z_p$ for $p\notin S$.  Hence $x_f-q\in K$.  Density gives
surjectivity of $F\to\mathbb A/\mathbb Q$: subtract $q\in\mathbb Q$ to make the
finite part lie in $\prod_p\mathbb Z_p$, then subtract an integer to put the
archimedean coordinate in $[0,1)$.  Injectivity: if
$(x_\infty,z)-(x'_\infty,z')\in\mathbb Q$, then this rational lies in
$\prod_p\mathbb Z_p$, hence in $\mathbb Z$; its archimedean absolute value is
$<1$, so it is $0$. $\square$

Fix the standard additive character $\psi$ of $\mathbb A/\mathbb Q$: for
$x=(x_\infty,(x_p))$,
$$\psi(x)=e^{2\pi i x_\infty}\prod_p e^{-2\pi i \{x_p\}_p},$$
where $\{x_p\}_p\in\mathbb Z[1/p]$ is the $p$-adic fractional part.  For
$q\in\mathbb Q$, $q-\sum_p\{q\}_p\in\mathbb Z$, so $\psi(q)=1$.  By
Pontryagin duality the dual of $C_{\mathbb A}$ is the discrete group
$\mathbb Q$:
$$\chi_q(x):=\psi(qx),\qquad q\in\mathbb Q.$$
The functions $\{\chi_q\}_{q\in\mathbb Q}$ form an orthonormal basis of
$L^2(C_{\mathbb A})$ (the measure of $F$ is $1$), and Plancherel reads
$$\int_{C_{\mathbb A}}|f|^2\,dx=\sum_{q\in\mathbb Q}|\widehat f(q)|^2,\qquad
\widehat f(q)=\int_{C_{\mathbb A}}f(x)\overline{\chi_q(x)}\,dx .$$

**Product formula.**  For $q=\pm\prod_p p^{n_p}\in\mathbb Q^\times$
(finite support) one has $|q|_\infty=\prod_p p^{n_p}$ and $|q|_p=p^{-n_p}$,
hence
$$|q|_{\mathbb A}:=\prod_v|q|_v
  =\Bigl(\prod_p p^{n_p}\Bigr)\Bigl(\prod_p p^{-n_p}\Bigr)=1. \tag{1.1}$$
For $q=0$ set $|0|_{\mathbb A}=0$.

Numerically, (1.1) is exact by unique factorisation; `adelic_kk_checks.py`
verifies $\log|q|_\infty+\sum_p v_p(q)\log p=0$ at 80 decimal digits for all
6087 coprime pairs $a,b\le100$, with maximal residual $1.3\times10^{-80}$.

---

## 2. KK Laplacians on $C_{\mathbb A}$ and the product-formula obstruction

By a **KK Laplacian on the adelic circle** we mean a self-adjoint operator
$\Delta$ on $L^2(C_{\mathbb A})$ which is diagonal in the Pontryagin
character basis:
$$\Delta\chi_q=\lambda(q)\chi_q,\qquad \lambda(q)\in\mathbb R,\quad q\in\mathbb Q.$$
This is the adelic analogue of $-\partial_y^2$ on $S^1$, whose characters
$e^{2\pi i k y}$ have eigenvalues $(2\pi k/L)^2$.  Concretely, a free scalar
field on an external space $X\times C_{\mathbb A}$ is expanded as
$\Phi(x,y)=\sum_{q\in\mathbb Q}\Phi_q(x)\chi_q(y)$; the internal Laplacian
assigns to the $q$-th KK mode the mass squared $\lambda(q)$, so the external
field $\Phi_q$ satisfies the Klein--Gordon equation with mass $\lambda(q)$.
The **KK tower** is the multiset $\{\lambda(q):q\in\mathbb Q\}$; the
**heat trace** is
$\operatorname{Tr}e^{-t\Delta}=\sum_{q\in\mathbb Q}e^{-t\lambda(q)}$ when it
converges, and the **spectral zeta** is
$\sum_{\lambda(q)>0}\lambda(q)^{-s}$.

**Theorem 2.1 (product-formula obstruction).**  Let
$\lambda(q)=F(|q|_{\mathbb A})$ for some $F:[0,\infty)\to\mathbb R$.  Then
$\lambda(q)=F(1)$ for every $q\in\mathbb Q^\times$ and $\lambda(0)=F(0)$.
Consequently
$$\Delta=F(0)\,|\chi_0\rangle\langle\chi_0|
      +F(1)\bigl(I-|\chi_0\rangle\langle\chi_0|\bigr). \tag{2.1}$$
If $F(1)\ne0$, the eigenvalue $F(1)$ has infinite multiplicity and $\Delta$ is
not compact; if $F(1)=0$, $\Delta=F(0)P_0$ is a finite-rank (hence compact)
operator, but its kernel $\chi_0^\perp$ is infinite-dimensional, so it has no
compact resolvent and its heat operator is not trace class.  In both cases
$\Delta$ never has compact resolvent, and
$\operatorname{Tr}e^{-t\Delta}=+\infty$ for every $t>0$ (in the convention
that the trace counts the infinite-rank part).

*Proof.*  Immediate from (1.1) and the Plancherel basis.  The orthogonal
projection onto $\mathbb C\chi_0$ is $P_0=|\chi_0\rangle\langle\chi_0|$; on
$\chi_0^\perp=\overline{\operatorname{span}}\{\chi_q:q\ne0\}$, which is
infinite-dimensional, $\Delta$ acts by the scalar $F(1)$.  A nonzero scalar
multiple of the identity on an infinite-dimensional Hilbert space is not
compact. $\square$

**Corollary 2.2 (the naive product-formula Laplacian).**  For the physical
choice $\lambda(q)=|q|_{\mathbb A}^2$ (i.e. $F(x)=x^2$),
$$\Delta_{\mathrm{prod}}=I-P_0,\qquad
e^{-t\Delta_{\mathrm{prod}}}=P_0+e^{-t}(I-P_0). \tag{2.2}$$
The "tower" consists of $0$ with multiplicity $1$ and $1$ with infinite
multiplicity; there is no finite-multiplicity KK tower and no trace-class heat
operator.  The factorisation of the absolute value across all places is
exactly what destroys the KK tower.

*Remark 2.3.*  The obstruction is not that no function of the tuple
$(|q|_v)_v$ can be nonconstant; functions such as $\sum_v(|q|_v^2-1)$ are
nonconstant.  It is that the product formula constrains the tuple to the
hypersurface $\prod_v x_v=1$, so every function of the product alone is
constant on $\mathbb Q^\times$.  The additive renormalisation in Section 4 is
the minimal way to extract a nonconstant proper energy from the same tuple.

---

## 3. Finite-level collapse: all finite-level adelic quotients are circles

In the archimedean theory one may pass to finite-level quotients
$\frac1N\mathbb Z/\mathbb Z\subset S^1$ or to $S^1(L)$ with different radii.
The adelic analogue is the quotient by $\mathbb Q+K$ for a compact open
subgroup $K\subset\mathbb A_f$.

**Lemma 3.1.**  Every compact open subgroup $K\subset\mathbb A_f$ has the form
$K=N\prod_p\mathbb Z_p$ for a unique $N\in\mathbb Q_{>0}$.

*Proof.*  By definition of the restricted product, $K=\prod_p K_p$ with
$K_p$ compact open in $\mathbb Q_p$ and $K_p=\mathbb Z_p$ for almost all $p$.
Every compact open subgroup of $\mathbb Q_p$ is $p^{n_p}\mathbb Z_p$ for some
$n_p\in\mathbb Z$, and $n_p=0$ for almost all $p$.  Set
$N=\prod_p p^{n_p}\in\mathbb Q_{>0}$.  Then $N\mathbb Z_p=p^{n_p}\mathbb Z_p$
because the factors at $p'\ne p$ are $p'$-adic units. $\square$

**Theorem 3.2 (finite-level collapse).**  Let $K=N\prod_p\mathbb Z_p$ with
$N\in\mathbb Q_{>0}$.  Then
$$\mathbb A_{\mathbb Q}/(\mathbb Q+K)\;\cong\;\mathbb R/N\mathbb Z
\;\cong\;\mathbb R/\mathbb Z . \tag{3.1}$$
In particular the Pontryagin dual is $N^{-1}\mathbb Z\cong\mathbb Z$.  With
the standard circle normalisation in which the character $e^{2\pi i kx/N}$ has
eigenvalue $(k/N)^2$ ($k\in\mathbb Z$), the spectral zeta is
$$2\sum_{k\ge1}(k/N)^{-2s}=2N^{2s}\zeta(2s). \tag{3.2}$$

*Proof.*  By Lemma 1.1, $\mathbb Q$ is dense in $\mathbb A_f$, so
$\mathbb Q+K=\mathbb A_f$.  Hence every $(x_\infty,x_f)\in\mathbb A$ is
congruent modulo $\mathbb Q+K$ to $(x_\infty-q,0)$ for some $q\in\mathbb Q$,
so the map $\mathbb R\to\mathbb A/(\mathbb Q+K)$, $x\mapsto[(x,0)]$, is
surjective.  Its kernel is $\{x\in\mathbb R:(x,0)\in\mathbb Q+K\}$.  Now
$\mathbb Q\subset\mathbb A$ is embedded diagonally, so
$\mathbb Q+K=\{(q,q+k):q\in\mathbb Q,\ k\in K\}$.  Thus
$(x,0)=(q,q+k)$ means $x=q\in\mathbb Q$ and $-q=k\in K$, i.e.
$x\in\mathbb Q\cap K$.  Finally
$\mathbb Q\cap N\prod_p\mathbb Z_p=\{q\in\mathbb Q:v_p(q)\ge v_p(N)\ \forall p\}
=N\mathbb Z$.  Therefore the quotient is $\mathbb R/N\mathbb Z$.  The dual
statement and (3.2) are standard Fourier analysis on the circle. $\square$

*Consequence.*  The finite-level adelic KK reduction reproduces **exactly**
the archimedean circle $S^1(L)$ of the dossier (with radius $L/(2\pi)=N$), not
a p-adic tower.  The reason is that the diagonal rationals are dense in the
finite adeles; the p-adic information is washed out by the finite-level
quotient.  The genuinely adelic spectrum is the full dual $\mathbb Q$, which
is obstructed by Theorem 2.1 and repaired only additively below.

---

## 4. The renormalized additive adelic Laplacian $E_2$

The product formula says that the linear term $\sum_v\log|q|_v$ vanishes
identically on $\mathbb Q^\times$.  The first nonvanishing invariant of the
valuation vector $(|q|_v)_v$ is therefore quadratic.  We define
$$E_2(q):=\sum_{v\in\{\infty\}\cup\mathcal P}\bigl(|q|_v^2-1\bigr),
\qquad q\in\mathbb Q^\times,\qquad E_2(0):=0. \tag{4.1}$$
The sum is finite because $|q|_v=1$ for all but finitely many $v$, so the
summand vanishes there.  Explicitly, for $q=\pm a/b$ with $a,b\ge1$,
$(a,b)=1$,
$$E_2\!\left(\pm\frac ab\right)
 =\left(\frac ab\right)^2-1
  +\sum_{p^v\parallel b}(p^{2v}-1)
  +\sum_{p^v\parallel a}(p^{-2v}-1). \tag{4.2}$$
We write
$$A(b):=\sum_{p^v\parallel b}(p^{2v}-1)\ge0,\qquad
B(a):=\sum_{p^v\parallel a}(p^{-2v}-1)\in[-\omega(a),0], \tag{4.3}$$
where $\omega(a)$ is the number of distinct prime divisors of $a$.

**Lemma 4.1 (elementary inequalities).**
(a) For $y\ge2$, $y-1\ge\log_2 y$.
(b) For $x\ge1$, $x^2-1\ge\log_2 x$.
(c) For $a\ge1$, $\omega(a)\le\log_2 a$, and $A(b)\ge2\log_2 b$.

*Proof.*  (a) $f(y)=y-1-\log_2 y$ has $f(2)=0$ and
$f'(y)=1-\frac1{y\ln2}>0$ for $y\ge2$ because $2\ln2>1$.
(b) $g(x)=x^2-1-\log_2 x$ has $g(1)=0$, $g'(1)=2-\frac1{\ln2}>0$ and
$g''(x)=2+\frac1{x^2\ln2}>0$, so $g'\ge0$ and $g\ge0$ on $[1,\infty)$.
(c) The product of $\omega(a)$ distinct primes is at least $2^{\omega(a)}$,
so $a\ge2^{\omega(a)}$.  For $A(b)$, apply (a) with $y=p^{2v}\ge4$:
$p^{2v}-1\ge\log_2(p^{2v})=2v\log_2 p$; summing over $p^v\parallel b$ gives
$A(b)\ge2\log_2 b$. $\square$

**Theorem 4.2 (positivity, kernel, properness).**
(i) $E_2(q)\ge0$ for all $q\in\mathbb Q$, and $E_2(q)=0$ iff $q\in\{0,1,-1\}$.
(ii) $E_2$ is proper: for every $T\in\mathbb R$,
$N_{E_2}(T):=\#\{q\in\mathbb Q:E_2(q)\le T\}<\infty$.
More precisely, if $E_2(\pm a/b)\le T$ with $T\ge0$, then
$$\log_2 a\le2T+5,\qquad \log_2 b\le\frac{3T+6}{2},\qquad
\frac ab\le\sqrt{3T+6}. \tag{4.4}$$

*Proof.*  (i) Assume $q=\pm a/b$ with $a,b\ge1$, $(a,b)=1$; write $x=a/b$.
By (4.2)--(4.3),
$$E_2(q)=x^2-1+A(b)+B(a).$$
We use $A(b)\ge2\log_2 b$ and $B(a)\ge-\omega(a)\ge-\log_2 a$ from
Lemma 4.1(c).
*Case $a<b$.*  Then $b\ge2$ and
$$E_2(q)>-1+2\log_2 b-\log_2 a>-1+2\log_2 b-\log_2 b
 =\log_2 b-1\ge0,$$
with strict inequality throughout (so $E_2(q)>0$).
*Case $b=1$, $a\ge2$.*  Then
$E_2(q)=a^2-1+B(a)\ge a^2-1-\log_2 a\ge0$ by Lemma 4.1(b); for $a\ge2$
the value is in fact positive (at $a=2$ it is $9/4$).
*Case $a\ge b\ge2$.*  Put $x=a/b\ge1$.  Then
$$E_2(q)\ge x^2-1+2\log_2 b-\log_2 a
        =(x^2-1-\log_2 x)+\log_2 b\ge0+1>0,$$
using Lemma 4.1(b) and $\log_2 b\ge1$.  The case $a=b=1$ gives $q=\pm1$
and $E_2=0$; $q=0$ was defined to be $0$.  This proves (i).

(ii) Suppose $E_2(\pm a/b)\le T$.  Set $L=\log_2 a$, $M=\log_2 b$,
$x=a/b$.  From $x^2-1+A(b)+B(a)\le T$ and $B(a)\ge-L$ we get
$$x^2\le T+1+L,\qquad A(b)\le T+1+L. \tag{4.5}$$
By Lemma 4.1(c), $M\le A(b)/2\le(T+1+L)/2$.  Also
$L=M+\log_2 x\le (T+1+L)/2+\frac12\log_2(T+1+L)$ by (4.5), hence
$$L\le T+1+\log_2(T+1+L). \tag{4.6}$$
We claim $L\le2T+5$.  If $L>2T+5$, then $L\ge4$ and $T+1+L<2L$, so
$\log_2(T+1+L)<1+\log_2 L\le1+L/2$ (as $\log_2 L\le L/2$ for $L\ge4$).
Then (4.6) gives $L\le T+2+L/2$, i.e. $L\le2T+4<2T+5$, contradiction.
Thus $L\le2T+5$, and then
$M\le(T+1+L)/2\le(3T+6)/2$ and
$x^2\le T+1+L\le3T+6$, proving (4.4).  In particular only finitely many
pairs $(a,b)$ occur. $\square$

**Theorem 4.3 (spectral theorem).**  The operator $\Delta_{E_2}$ defined by
$$\Delta_{E_2}\chi_q=E_2(q)\chi_q,\qquad q\in\mathbb Q,$$
with domain
$\{\sum_q c_q\chi_q:\sum_q E_2(q)^2|c_q|^2<\infty\}$, is self-adjoint and
nonnegative, has compact resolvent, and its spectrum is the discrete set
$E_2(\mathbb Q)$ with finite multiplicities
$m_\lambda=\#\{q\in\mathbb Q:E_2(q)=\lambda\}$.  Its kernel is
$\operatorname{span}\{\chi_0,\chi_1,\chi_{-1}\}$ (dimension $3$), and its
heat operator is trace class for every $t>0$, with
$$\Theta_{E_2}(t):=\operatorname{Tr}e^{-t\Delta_{E_2}}
 =\sum_{q\in\mathbb Q}e^{-tE_2(q)}
 =1+2\sum_{\substack{a,b\ge1\\(a,b)=1}}e^{-tE_2(a/b)}< \infty . \tag{4.7}$$
The function $\Theta_{E_2}$ is real-analytic on $(0,\infty)$ and
$\lim_{t\to\infty}\Theta_{E_2}(t)=3$.

*Proof.*  Under the unitary Fourier transform
$L^2(C_{\mathbb A})\cong\ell^2(\mathbb Q)$, $\Delta_{E_2}$ is the
multiplication operator by the proper sequence $E_2(q)\ge0$.  Properness
(Theorem 4.2(ii)) is equivalent to compactness of the resolvent and
discreteness of the spectrum with finite multiplicities.  The kernel is
$\{q:E_2(q)=0\}=\{0,\pm1\}$.  For $t>0$,
$\sum_q e^{-tE_2(q)}=\sum_n m_{\lambda_n}e^{-t\lambda_n}<\infty$ because
$\lambda_n\to\infty$ and each $m_{\lambda_n}$ is finite; uniform convergence
on compact subsets of $t\in(0,\infty)$ gives real-analyticity.  As
$t\to\infty$, the three zero modes contribute $3$ and all positive terms
vanish by dominated convergence (or by the above summability). $\square$

**Exact low-lying spectrum.**  Rigorous enumeration using the bounds (4.4)
gives the following exact table (momenta up to sign):
$$
\begin{array}{c|c|c}
\lambda & \text{multiplicity} & q \text{ with } E_2(q)=\lambda\\ \hline
0 & 3 & 0,\ \pm1\\
9/4 & 4 & \pm2,\ \pm1/2\\
121/36 & 2 & \pm3/2\\
241/36 & 2 & \pm2/3\\
64/9 & 4 & \pm3,\ \pm1/3\\
729/100 & 2 & \pm5/2\\
1129/144 & 2 & \pm4/3\\
1984/225 & 2 & \pm5/3\\
8761/900 & 2 & \pm5/6\\
361/36 & 2 & \pm1/6\\
18313/1764 & 2 & \pm7/6
\end{array}
$$
The first positive eigenvalue is $9/4$ and the kernel is $3$-dimensional.  The
appearance of pairs $q$ and $1/q$ with the same eigenvalue occurs for single
prime powers ($E_2(p^n)=E_2(p^{-n})$), but not in general
(e.g. $E_2(3/2)=121/36\ne241/36=E_2(2/3)$).

*Remark 4.4 (other additive energies).*  One may replace the exponent $2$ by
any $\alpha>0$, setting
$E_\alpha(q):=\sum_v(|q|_v^\alpha-1)$.  We prove positivity and properness
for the canonical case $\alpha=2$ above; the Taylor expansion
$E_\alpha(q)=\frac{\alpha^2}{2}\sum_v(\log|q|_v)^2+O(\alpha^3)$ as
$\alpha\to0$ (the linear term is $\alpha\sum_v\log|q|_v=0$ by the product
formula) shows that $E_\alpha>0$ for small $\alpha>0$ as well.  We do not
need positivity for all $\alpha>0$ and leave its classification open; the
logarithmic limit is treated in Section 6.

---

## 5. Counting, divergence of the zeta function, and heat-trace asymptotics

The key point is that properness does not imply a power-law counting function
of eigenvalues: the multiplicative structure of $\mathbb Q$ makes the number
of rationals with bounded $E_2$ grow faster than any power of $T$.

**Theorem 5.1 (counting lower bound).**  For $T\ge8$ let
$P=P(T)\ge2$ be any integer such that
$$S(P):=\sum_{p\le P}(p^2-1)\le\frac T2.$$
Then
$$N_{E_2}^+(T):=\#\{q\in\mathbb Q:E_2(q)\in(0,T]\}
 \ \ge\ \Bigl(\prod_{p\le P}p\Bigr)\Bigl\lfloor\sqrt{\frac T2}\Bigr\rfloor. \tag{5.1}$$
For all sufficiently large $T$ (e.g. $T\ge T_0$), one may take
$P=\lfloor(T\log T/16)^{1/3}\rfloor$, and using the elementary Chebyshev
bounds $\pi(x)\le2x/\log x$ and $\theta(x):=\sum_{p\le x}\log p\ge x/4$
there are constants $c,C>0$ such that
$$N_{E_2}^+(T)\ \ge\ C\,e^{c\,T^{1/3}(\log T)^{1/3}}. \tag{5.2}$$

*Proof.*  Let $\mathcal B_P$ be the set of squarefree $b\ge1$ all of whose
prime factors are at most $P$.  For $b\in\mathcal B_P$,
$$A(b)=\sum_{p\mid b}(p^2-1)\le S(P)\le\frac T2.$$
For every $a$ with $1\le a\le b\sqrt{T/2}$ and $(a,b)=1$, we have $B(a)\le0$
and hence
$$E_2(a/b)=\frac{a^2}{b^2}-1+A(b)+B(a)
 \le\frac T2-1+\frac T2+0=T-1<T.$$
Thus all these reduced fractions are counted in $N_{E_2}^+(T)$ (the fraction
$a/b=1$ contributes $E_2=0$ and is harmless).  For fixed $b$, partition
$(0,b\sqrt{T/2}]$ into $\lfloor\sqrt{T/2}\rfloor$ intervals of length $b$.
Each interval contains exactly $\varphi(b)$ integers coprime to $b$, so the
number of admissible $a$ is at least
$\varphi(b)\lfloor\sqrt{T/2}\rfloor$.  Summing over $b\in\mathcal B_P$,
$$\sum_{b\in\mathcal B_P}\varphi(b)
 =\prod_{p\le P}\bigl(1+\varphi(p)\bigr)
 =\prod_{p\le P}p,$$
which proves (5.1).

For (5.2), take $P=\lfloor(T\log T/16)^{1/3}\rfloor$.  Using
$S(P)\le P^2\pi(P)\le2P^3/\log P$ and the elementary bound
$\pi(P)\le2P/\log P$, one checks for all sufficiently large $T$ that
$S(P)\le T/2$.  Moreover $P\asymp T^{1/3}(\log T)^{1/3}$, and
$\theta(P)\ge P/4$ gives $\prod_{p\le P}p=e^{\theta(P)}\ge e^{P/4}$.
Inserting this into (5.1) yields (5.2). $\square$

The exact enumeration (`exact_count.c`) uses the rigorous search bounds
(4.4) and integer arithmetic with $128$-bit integers; it confirms (5.1) and
gives:

$$
\begin{array}{c|r|r|r|r}
T & N_{E_2}(T) & N_{E_2}^+(T)=N_{E_2}(T)-3 & \text{lower bound (5.1)} & P\#\\ \hline
10  & 23    & 20    & 4    & 2\\
20  & 57    & 54    & 6    & 2\\
30  & 141   & 138   & 18   & 6\\
50  & 543   & 540   & 30   & 6\\
75  & 1591  & 1588  & 180  & 30\\
100 & 4837  & 4834  & 210  & 30\\
150 & 15743 & 15740 & 240  & 30\\
200 & 53933 & 53930 & 2100 & 210
\end{array}
$$
(Here $P\#$ is the primorial of the largest $P$ with $S(P)\le T/2$.)  The
finite-$T$ lower bound is far from sharp; the theorem's content is the
asymptotic super-polynomial growth.

**Corollary 5.2 (divergence of the spectral zeta).**  For every $s\in\mathbb C$
the series
$$\zeta_{E_2}(s)=\sum_{\substack{q\in\mathbb Q\\ E_2(q)>0}}E_2(q)^{-s}$$
diverges.

*Proof.*  If $\Re s\le0$, then $|E_2(q)^{-s}|=E_2(q)^{-\Re s}\ge1$ for
infinitely many $q$, so the terms do not tend to $0$.  If $\Re s>0$, then for
real $\sigma>0$ the partial sum up to $T$ satisfies
$$\sum_{0<E_2(q)\le T}E_2(q)^{-\sigma}
 \ge N_{E_2}^+(T)\,T^{-\sigma}
 \ge C e^{cT^{1/3}(\log T)^{1/3}}T^{-\sigma}\longrightarrow\infty
 \qquad(T\to\infty).$$
Thus $\sum E_2(q)^{-\sigma}$ diverges for every real $\sigma>0$.  By the
standard theorem for generalized Dirichlet series with nonnegative
coefficients (the abscissa of convergence equals the abscissa of absolute
convergence), convergence at any complex $s$ with $\Re s>0$ would imply
convergence of $\sum E_2(q)^{-\sigma}$ for every $\sigma>\Re s$, a
contradiction. $\square$

**Corollary 5.3 (super-polynomial heat-trace blowup; Mellin obstruction).**
As $t\to0^+$,
$$\Theta_{E_2}(t)\ \ge\ \exp\!\Bigl(c\,t^{-1/2}(\log(1/t))^{-1/6}\Bigr)
\qquad\text{for some }c>0, \tag{5.3}$$
so $\Theta_{E_2}(t)$ grows faster than every $t^{-N}$.  Consequently:
(a) the Mellin transform
$\int_0^\infty t^{s-1}(\Theta_{E_2}(t)-3)\,dt$ diverges at $t=0$ for every
$s\in\mathbb C$;
(b) $\Theta_{E_2}$ is $C^\infty$ on $(0,\infty)$ but cannot be extended
continuously (let alone analytically) to $t=0$;
(c) in particular there is no functional equation of Riemann--Jacobi type;
the Dirichlet series defining $\zeta_{E_2}$ has no half-plane of convergence
and hence no meromorphic continuation in the usual sense.

*Proof.*  By (5.2), for $T$ large and $t>0$,
$$\Theta_{E_2}(t)\ge\sum_{0<E_2(q)\le T}e^{-tE_2(q)}
 \ge e^{-tT}N_{E_2}^+(T)\ge e^{cT^{1/3}(\log T)^{1/3}-tT}.$$
Take $T=t^{-3/2}(\log(1/t))^{-3/2}$.  Then
$tT=t^{-1/2}(\log(1/t))^{-3/2}$ while
$T^{1/3}(\log T)^{1/3}\asymp t^{-1/2}(\log(1/t))^{-1/6}$, which dominates
$tT$ as $t\to0^+$.  This gives (5.3).  Since $\Theta_{E_2}(t)-3\ge0$, the integral of the
modulus of the Mellin integrand over $(0,\varepsilon)$ equals
$\int_0^\varepsilon t^{\Re s-1}(\Theta_{E_2}(t)-3)\,dt=+\infty$ for every
$s$; in particular the Mellin transform does not converge absolutely (and for
real $s$ the integral is $+\infty$).  The remaining statements follow. $\square$

**Certified heat-trace values.**  Using the decomposition (4.2), the bounds
$A(b)\ge2\log_2 b$ and $B(a)\ge-\log_2 a$, and the Gaussian/a-tail estimate
described in `adelic_kk_checks.py`, one obtains rigorous intervals:

$$
\begin{array}{c|c|c}
t & \Theta_{E_2}(t)\text{ interval} & \text{dominant tail bound}\\ \hline
2  & [3.0468507315,\ 3.0514652042] & 4.6\cdot10^{-3}\\
3  & [3.0047670651,\ 3.0047670912] & 2.6\cdot10^{-8}\\
5  & [3.00005212975,\ 3.00005212978] & 2.5\cdot10^{-20}\\
10 & [3.00000000066,\ 3.00000000069] & 1.9\cdot10^{-47}\\
20 & [2.99999999999,\ 3.00000000001] & 4.1\cdot10^{-101}
\end{array}
$$
(The $t=20$ interval is padded by $10^{-11}$ for float64 roundoff; the
analytic tail is negligible.)  The values approach $3$ as $t\to\infty$, in
agreement with the three zero modes, and increase slowly as $t$ decreases,
consistent with the super-polynomial lower bound (which has a very small
constant at moderate $t$).

**Proposition 5.4 (no Euler product).**  For $q_1,q_2\in\mathbb Q^\times$,
$$E_2(q_1q_2)=E_2(q_1)+E_2(q_2)
 +\sum_v\bigl(|q_1|_v^2-1\bigr)\bigl(|q_2|_v^2-1\bigr). \tag{5.4}$$
The cross term does not vanish in general: e.g. for $q_1=q_2=2$,
$E_2(4)=225/16$ while $2E_2(2)=9/2$.  Hence $q\mapsto e^{-tE_2(q)}$ is not
multiplicative on $\mathbb Q^\times$ for any $t>0$, and the theta series
$\Theta_{E_2}(t)$ admits no Euler product over the primes.  This is a
structural obstruction: Euler products require a multiplicative height, while
the additive renormalisation of the product formula is not multiplicative.

**Theorem 5.5 (universal obstruction for positive additive weights).**  Let
$w_\infty>0$ and $w_p>0$ for every prime $p$, and define
$$E_w(q):=\sum_v w_v\bigl(|q|_v^2-1\bigr)\qquad(q\in\mathbb Q^\times),
\qquad E_w(0):=0. \tag{5.5}$$
Assume $E_w(q)\ge0$ for all $q\in\mathbb Q$.  Then
$$\frac{w_\infty}{p^2}\le w_p\le w_\infty p^2
\qquad\text{for every prime }p, \tag{5.6}$$
and the counting function of positive values satisfies, for all sufficiently
large $T$,
$$N_w^+(T):=\#\{q\in\mathbb Q:0<E_w(q)\le T\}
 \ \ge\ \exp\!\Bigl(c\,\frac{T^{1/5}}{(\log T)^{4/5}}\Bigr)
 \qquad(c>0). \tag{5.7}$$
Consequently the spectral zeta $\sum_{E_w(q)>0}E_w(q)^{-s}$ diverges for every
$s\in\mathbb C$, and the heat trace blows up faster than every power of
$t^{-1}$ as $t\to0^+$.  In particular **no positive additive weight $w$
gives a convergent adelic KK zeta**; the equal-weight choice $w_v\equiv1$
(Theorem 5.1) is merely the most symmetric instance.

*Proof.*  Evaluating at $q=p$ and $q=1/p$ gives
$$w_\infty(p^2-1)+w_p(p^{-2}-1)\ge0,\qquad
w_\infty(p^{-2}-1)+w_p(p^2-1)\ge0,$$
which are equivalent to (5.6).  Now fix a large integer $P$, put
$n=\pi(P)$, $m=\lfloor n/2\rfloor$, and let $T_P:=2m w_\infty P^4$.  For
every subset $S$ of $m$ primes among the primes $\le P$, let
$b_S=\prod_{p\in S}p$.  By (5.6),
$w_p(p^2-1)\le w_p p^2\le w_\infty p^4\le w_\infty P^4$, and
$w_\infty(b_S^{-2}-1)\le0$.  Hence
$$E_w(1/b_S)=w_\infty(b_S^{-2}-1)+\sum_{p\in S}w_p(p^2-1)
 \le m w_\infty P^4=\frac{T_P}{2}<T_P.$$
For $m\ge2$ the lower bound in (5.6) gives
$E_w(1/b_S)\ge w_\infty\bigl(b_S^{-2}-1+\sum_{p\in S}(1-p^{-2})\bigr)>0$
because $b_S^{-2}-1>-1$ and
$\sum_{p\in S}p^{-2}\le\sum_n n^{-2}-1=\pi^2/6-1<1<|S|$.  Thus the
fractions $1/b_S$ are distinct and have $0<E_w(1/b_S)\le T_P$, so
$N_w^+(T_P)\ge\binom{n}{m}$.  Using the standard lower bound
$\binom{n}{\lfloor n/2\rfloor}\ge2^n/(n+1)$ and
$T_P\le\pi(P)w_\infty P^4\le2w_\infty P^5/\log P$ (Chebyshev
$\pi(P)\le2P/\log P$), we get, for large $T$,
$P\ge c(T\log T)^{1/5}$ and
$N_w^+(T)\ge\exp(c'\pi(P))\ge\exp(c''T^{1/5}/(\log T)^{4/5})$, proving
(5.7).  The zeta and heat-trace assertions follow exactly as in Corollaries
5.2--5.3. $\square$

---

## 6. The logarithmic energy $E_{\log}$

A second canonical renormalisation uses the additive group of logarithms:
$$E_{\log}(q):=\sum_v(\log|q|_v)^2,\qquad q\in\mathbb Q^\times,\qquad
E_{\log}(0):=0. \tag{6.1}$$
Again only finitely many terms are nonzero.  Unlike $E_2$, it is manifestly
nonnegative, with $E_{\log}(q)=0$ iff $|q|_v=1$ for all $v$, i.e. $q=\pm1$.
The product formula is the linear identity $\sum_v\log|q|_v=0$, so no constant
subtraction is needed.

**Proposition 6.1.**  (i) $E_{\log}$ is positive definite on
$\mathbb Q^\times/\{\pm1\}$ and proper.  (ii) Its counting function satisfies
$N_{E_{\log}}^+(T)\ge C\exp(c\sqrt T/\log T)$ for large $T$; hence its
spectral zeta diverges for every $s\in\mathbb C$ and its heat trace satisfies
$\Theta_{E_{\log}}(t)\ge\exp(c'/(t(\log(1/t))^2))$ for small $t>0$, so it
blows up faster than every power of $t^{-1}$.  (iii) For fixed
$q\in\mathbb Q^\times$,
$$E_\alpha(q)=\sum_v(|q|_v^\alpha-1)
 =\frac{\alpha^2}{2}E_{\log}(q)+O(\alpha^3)\qquad(\alpha\to0). \tag{6.2}$$

*Proof sketch.*  (i) Positivity and kernel are immediate.  If
$E_{\log}(a/b)\le T$, then $|\log(a/b)|\le\sqrt T$ and for every
$p\mid ab$, $v_p\log p\le\sqrt T$, so $p\le e^{\sqrt T}$ and
$v_p\le\sqrt T/\log p$.  Hence
$b\le\prod_{p\le e^{\sqrt T}}e^{\sqrt T}
 =\exp(\pi(e^{\sqrt T})\sqrt T)<\infty$, and
$a\le e^{\sqrt T}b$, proving properness.
(ii) Take $P=\lfloor\sqrt T/4\rfloor$.  Using $\pi(P)\le2P/\log P$,
$2\pi(P)^2(\log P)^2\le8P^2\le T/2$ for large $T$.  For every squarefree
$b>1$ with prime factors $\le P$,
$$E_{\log}(1/b)=(\log b)^2+\sum_{p\mid b}(\log p)^2
 \le\pi(P)^2(\log P)^2+\pi(P)(\log P)^2\le T,$$
giving $2^{\pi(P)}-1$ values.  Since $\pi(P)\ge P/(3\log P)$
(Chebyshev), $N_{E_{\log}}^+(T)\ge 2^{\sqrt T/(24\log T)}-1$ for large
$T$, and the heat-trace bound follows by optimizing $T$ as in the proof of
Corollary 5.3.
(iii) Expand $e^{\alpha\log|q|_v}$; the linear term is
$\alpha\sum_v\log|q|_v=0$ by the product formula. $\square$

Numerically, `adelic_kk_checks.py` verifies positivity and zero set of
$E_{\log}$ for all coprime $a,b\le100$, and confirms (6.2) at
$q=3/2,\alpha=10^{-4}$ (ratio $0.9999833$).

---

## 7. Prime sector and the dossier's prime-restricted tower

The existing KK dossier studies the archimedean circle spectrum restricted to
prime momenta: $\zeta_{\mathrm{prime}}(s)=2R^{2s}P(2s)$, where
$P(s)=\sum_p p^{-s}$.  In the adelic operator $\Delta_{E_2}$ this appears
exactly as the single-prime stratum.

**Theorem 7.1 (prime powers).**  For every prime $p$ and $n\ge1$,
$$E_2(\pm p^n)=(p^n-p^{-n})^2. \tag{7.1}$$

*Proof.*  Only the places $\infty$ and $p$ differ from unit: $|p^n|_\infty=p^n$,
$|p^n|_p=p^{-n}$, all other $|p^n|_v=1$.  Hence
$E_2(p^n)=(p^{2n}-1)+(p^{-2n}-1)=p^{2n}+p^{-2n}-2=(p^n-p^{-n})^2$. $\square$

**Theorem 7.2 (prime-restricted zeta identity and continuation).**  For
$\Re s>\tfrac12$,
$$\zeta_{E_2}^{\mathrm{prime}}(s)
 :=2\sum_p(p-p^{-1})^{-2s}
 =2\sum_{k\ge0}\binom{2s+k-1}{k}P(2s+2k), \tag{7.2}$$
with absolute convergence.  The right-hand side extends meromorphically to
$\Re s>0$; there it has the singularities of $2P(2s)$ at $s=1/(2m)$ and
$s=\rho/(2m)$ ($\rho$ a nontrivial zero of $\zeta$, $m$ squarefree) plus a
function holomorphic on $\Re s>-\tfrac12$, and it has natural boundary
$\Re s=0$.  In particular $\zeta_{E_2}^{\mathrm{prime}}$ has the same
prime-tower analytic structure as Chapter 12 of the dossier, with the
variable $2s$ in place of $s$.

*Proof.*  Expand
$$(p-p^{-1})^{-2s}=p^{-2s}(1-p^{-2})^{-2s}
 =\sum_{k\ge0}\binom{2s+k-1}{k}p^{-2s-2k}.$$
For $\Re s=\sigma>\tfrac12$, the double series is absolutely convergent
because $|(1-p^{-2})^{-2s}|\le(1-p^{-2})^{-2\sigma}$ and
$\sum_p p^{-2\sigma-2k}$ converges for $k\ge0$; Fubini and
$P(2s+2k)=\sum_p p^{-2s-2k}$ give (7.2).  For $k\ge1$, the series
$P(2s+2k)$ converges absolutely for $\Re(2s+2k)>1$, i.e.
$\Re s>\tfrac12-k$, and in fact is holomorphic on
$\Re s>\tfrac12-k$ (with singularities only further left, at
$s=1/(2m)-k$ and $s=\rho/(2m)-k$, whose real parts are at most
$\tfrac12-k$).  The binomial coefficient grows at most polynomially in $k$
on compact $s$-sets, while
$P(2s+2k)\le\sum_{n\ge2}n^{-2\Re s-2k}\le C\,4^{-k}$; hence the $k\ge1$
series converges locally uniformly on $\Re s>-\tfrac12$ and defines a
holomorphic function $H(s)$ there.  Therefore
$\zeta_{E_2}^{\mathrm{prime}}(s)=2P(2s)+H(s)$ on $\Re s>\tfrac12$, giving
the meromorphic continuation to $\Re s>0$ with the stated singularities.
Finally, if $\zeta_{E_2}^{\mathrm{prime}}$ extended across an arc of
$\Re s=0$, then $P(2s)=\zeta_{E_2}^{\mathrm{prime}}(s)-H(s)$ would extend
across that arc as well (as $H$ is holomorphic on $\Re s>-\tfrac12$),
contradicting Estermann's natural boundary $\Re s=0$ for $P$. $\square$

The identity (7.2) was verified at $s=2,3$ with mpmath and analytic tail
bounds (`adelic_kk_checks.txt`):
at $s=2$, LHS $=0.4395535315351983012\ldots$ with tail $<6.9\times10^{-18}$
and RHS $=0.4395535315351983078\ldots$ with tail $<3\times10^{-61}$; at
$s=3$, LHS $=0.1813293469639018097\ldots$ with tail $<1.1\times10^{-28}$ and
RHS $=0.1813293469639018097\ldots$ with tail $<8\times10^{-62}$.  The
intervals overlap at both points.

*Newton polygons.*  Because the full additive adelic zeta $\zeta_{E_2}$ has
empty half-plane of convergence (Corollary 5.2), there is no domain on which
to apply Mahler/Amice p-adic interpolation or to draw a Newton polygon for the
full adelic object.  The single-prime stratum reduces to $P(2s)$, whose
p-adic interpolation and Newton-polygon analysis is the subject of the
existing prime-tower note (direction d2), not of the additive adelic
spectrum.

*Interpretation.*  The spectrum of $\Delta_{E_2}$ contains the
prime-restricted tower as its single-prime stratum $q=\pm p$.  The full
operator $\Delta_{E_2}$ is nevertheless not a replacement for the
prime-restricted zeta: its composite strata (rationals with at least two
prime factors, or denominators) are so numerous that the full zeta
$\zeta_{E_2}(s)$ diverges identically (Corollary 5.2), even though every
single-prime stratum converges for $\Re s>\tfrac12$.  This is a precise
sense in which the adelic additive KK spectrum is "too large": the product
formula forces the energy to depend on all places, and the resulting
multiplicity of composite rationals destroys the zeta function.

---

## 8. Hecke characters and Tate factorization: where Euler products live

The dual of the additive adelic circle is $\mathbb Q$, on which
$\mathbb Q^\times$ acts transitively by multiplication.  This has an
immediate consequence for Hecke characters.

**Proposition 8.1 (Hecke characters cannot split additive momenta).**  Let
$\chi:\mathbb A^\times/\mathbb Q^\times\to S^1$ be a unitary Hecke character.
Then $\chi(q)=1$ for every $q\in\mathbb Q^\times$.  Consequently the twisted
weights $\lambda_\chi(q)=\chi(q)|q|_{\mathbb A}^2$ are identically $1$ on
$\mathbb Q^\times$; and more generally any $\mathbb Q^\times$-invariant
weight on $\mathbb Q^\times$ is constant, because $\mathbb Q^\times$ acts
transitively on $\mathbb Q^\times$.

*Proof.*  $\chi$ is by definition a character of the quotient
$\mathbb A^\times/\mathbb Q^\times$, so its restriction to the diagonal
subgroup $\mathbb Q^\times$ is trivial.  Transitivity is immediate: for
$q_1,q_2\in\mathbb Q^\times$, $q_2/q_1\in\mathbb Q^\times$ sends $q_1$ to
$q_2$. $\square$

Thus Hecke characters do not refine the additive KK momentum tower; this
complements the product-formula obstruction (Theorem 2.1).

**Proposition 8.2 (Tate unfolding; the multiplicative factorization).**  Let
$\chi$ be a unitary Hecke character of $\mathbb Q$, and let
$\varphi=\bigotimes_v\varphi_v$ be a factorizable Schwartz function on
$\mathbb A$ (with $\varphi_v=\mathbf 1_{\mathbb Z_v}$ for almost all $v$).
For $\Re s$ sufficiently large (so that all integrals below converge
absolutely) one has the unfolding identity
$$\int_{\mathbb A^\times/\mathbb Q^\times}
 \Bigl(\sum_{q\in\mathbb Q^\times}\varphi(aq)\Bigr)\chi(a)|a|_{\mathbb A}^s\,d^\times a
 =\int_{\mathbb A^\times}\varphi(a)\chi(a)|a|_{\mathbb A}^s\,d^\times a
 =\prod_v\int_{\mathbb Q_v^\times}\varphi_v(x)\chi_v(x)|x|_v^s\,d^\times x. \tag{8.1}$$

*Proof.*  Since $\chi(q_0)=1$ for $q_0\in\mathbb Q^\times$ (Proposition 8.1)
and $|q_0a|_{\mathbb A}=|a|_{\mathbb A}$, the function
$a\mapsto\sum_{q\in\mathbb Q^\times}\varphi(aq)\chi(a)|a|_{\mathbb A}^s$
is $\mathbb Q^\times$-invariant.  Absolute convergence allows us to partition
a fundamental domain of $\mathbb A^\times/\mathbb Q^\times$ and unfold the sum
over $q\in\mathbb Q^\times$ to the whole of $\mathbb A^\times$ (standard
unfolding; the terms are measurable and the total integral is finite).
Finally, by definition of the restricted direct product and the product
measure, the integral of a factorizable function over
$\mathbb A^\times=\prod'_v\mathbb Q_v^\times$ factors as the product of the
local integrals (Fubini/Tonelli under absolute convergence). $\square$

This is the classical Tate/Hecke mechanism.  The Euler product
$\prod_v$ appears in the Mellin transform over the **multiplicative** idele
class group, not in the spectrum of the **additive** KK Laplacian on
$\mathbb A/\mathbb Q$: the additive characters are indexed by the discrete
set $\mathbb Q$ with the product formula, while the Hecke characters are
trivial on that set; their restrictions to the compact norm-one idele class
group $\mathbb A_1^\times/\mathbb Q^\times$ give its dual (the discrete
group of finite-order Hecke characters, i.e. Dirichlet characters).

---

## 9. What an adelic/p-adic KK theory can be: comparison and open ledger

The results above give the following comparison of adelic/p-adic internal spaces:

| Internal space | Pontryagin dual | Natural momentum | KK Laplacian | Spectral zeta | Heat trace |
|---|---|---|---|---|---|
| archimedean circle $S^1(L)$ | $\mathbb Z$ | $k\in\mathbb Z$ | $k^2/R^2$ | $2R^{2s}\zeta(2s)$, pole at $s=\frac12$ | $\sim\sqrt{\pi R^2/t}$, Poisson duality |
| compact p-adic circle $\mathbb Z_p$ (single-place model, not treated here) | $\mathbb Q_p/\mathbb Z_p$ | $\xi$ of level $n$, $|\xi|_p=p^n$ | $|\xi|_p^\alpha$ | single-place theory | single-place theory |
| finite-level adelic quotient $\mathbb A/(\mathbb Q+K)$ | $N^{-1}\mathbb Z\cong\mathbb Z$ | $k/N$ | $(k/N)^2$ | $2N^{2s}\zeta(2s)$ | archimedean circle |
| full additive adelic circle $\mathbb A/\mathbb Q$ | $\mathbb Q$ | $q\in\mathbb Q$, $|q|_{\mathbb A}=1$ | product formula: scalar on $q\ne0$ | diverges ($\infty$ multiplicity) | $+\infty$ |
| renormalized additive $\Delta_{E_2}$ | $\mathbb Q$ | $q\in\mathbb Q$, $E_2(q)$ | spectral weight $\sum_v(|q|_v^2-1)$ | diverges for every $s$ | finite, super-polynomial blowup as $t\to0^+$ |
| logarithmic $\Delta_{E_{\log}}$ | $\mathbb Q$ | $q\in\mathbb Q$, $E_{\log}(q)$ | $\sum_v(\log|q|_v)^2$ | diverges for every $s$ | finite, super-polynomial blowup |

**Conclusions.**

* The product formula is a genuine obstruction to a naive adelic KK mass
  tower: the adelic norm of every nonzero rational momentum is $1$.
* The obvious repair by finite-level quotients fails: every such quotient is
  an archimedean circle (Theorem 3.2).
* The canonical additive repair $E_2$ gives a well-defined compact-resolvent
  operator with an explicit discrete spectrum and finite heat trace, but it has
  no spectral zeta, no Mellin transform, no functional equation and no Euler
  product because its counting function is super-polynomial.  The logarithmic
  energy $E_{\log}$ is even more singular.  Theorem 5.5 shows that no
  positive additive weight $w$ can repair this: positivity forces
  $w_\infty/p^2\le w_p\le w_\infty p^2$, and super-polynomial counting is
  unavoidable.
* The only well-behaved piece of the additive adelic spectrum is the
  single-prime stratum, which reproduces the dossier's prime-restricted zeta
  $2P(2s)$ plus holomorphic corrections (verified at $s=2,3$, and proved in
  general on $\Re s>0$).
* Euler products and Hecke $L$-functions appear on the multiplicative idele
  class group (Tate's unfolding), not on the additive adelic circle; Hecke
  characters are trivial on $\mathbb Q^\times$ and cannot split the additive
  momenta.

### Open ledger

**Proved.**  Lemma 1.1; Theorem 2.1 and Corollary 2.2; Lemma 3.1 and
Theorem 3.2; Lemma 4.1, Theorem 4.2 (positivity, kernel, explicit
properness bounds), Theorem 4.3 (spectral theorem, heat trace); Theorem 5.1
(explicit finite and asymptotic counting lower bounds); Corollaries 5.2,
5.3 (zeta divergence, super-polynomial heat-trace blowup, Mellin
obstruction); Proposition 5.4 (non-multiplicativity/no Euler product);
Theorem 5.5 (universal obstruction for all positive additive weights);
Proposition 6.1 ($E_{\log}$); Theorems 7.1, 7.2 (prime-sector identity,
meromorphic continuation and natural boundary, conditional on Estermann's
natural boundary for $P$ as recorded in the dossier); Propositions 8.1,
8.2 (Hecke triviality and Tate unfolding).

**Computed/certified.**  Product formula at 80 digits for
$a,b\le100$ (`adelic_kk_checks.py`); exact positivity/kernel of $E_2$ for
$|a|,b\le200$; exact prime-power identity for $p<60$, $n\le5$; exact
low-lying spectrum up to $T=15$; exact counting $N_{E_2}(T)$ for
$T=10,20,30,50,75,100,150,200$ by integer enumeration (`exact_count.c`);
prime-sector identity at $s=2,3$ with analytic tail bounds; certified
heat-trace intervals for $t=2,3,5,10,20$; positivity/kernel checks and
small-$\alpha$ expansion for $E_{\log}$.

**Open.**
1. Theorem 5.5 settles negatively the question whether a positive additive
   weight $w=(w_v)$ (with $E_w(q)=\sum_v w_v(|q|_v^2-1)$ nonnegative and
   proper) can have a convergent spectral zeta.  It leaves open non-additive
   or non-positive weights, and a characterisation of weights with a
   prescribed (e.g. polynomial) counting law if positivity is weakened.
2. A geometric realization of $\Delta_{E_2}$ as a Laplacian on an
   adelic/Berkovich space (rather than a spectrally defined diagonal
   operator) is unknown.
3. The analogue over a general number field $K$: the product formula still
   forces $|q|_{\mathbb A_K}=1$, and finite-level quotients should be
   archimedean tori $K_\infty/\mathcal O_K$ rather than the single circle;
   the counting/zeta obstruction should persist but has not been written out
   here.
4. A renormalised adelic zeta via regularised products/ranked zeta that
   incorporates all composite strata and reduces to $2P(2s)$ on the
   single-prime stratum is not known; Corollary 5.2 shows that ordinary
   Dirichlet summation cannot do it.
5. The relation between the additive renormalised spectrum and the zeros of
   $\zeta$ (an adelic explicit formula) is not addressed; since there is no
   Euler product for $\Theta_{E_2}$, the standard Weil explicit formula does
   not apply directly.

---

## 10. Reproducibility

* `exact_count.c` — exact $128$-bit integer enumeration of $N_{E_2}(T)$;
  compile `gcc -O3 -o exact_count exact_count.c -lm`, run `./exact_count`.
  Output saved in `exact_count.txt`.
* `adelic_kk_checks.py` — high-precision (mpmath) product formula and
  prime-sector checks, exact Fraction positivity/spectrum checks, certified
  heat-trace intervals, and $E_{\log}$ checks.  Output saved in
  `adelic_kk_checks.txt`.
* `report.md` — this report.
