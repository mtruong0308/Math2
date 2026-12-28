# p-adic Kaluza–Klein mass matrices: exact spectral laws for random symmetric matrices over $\mathbb Z_p$

*Swarm `smxveokvc`, member m6, direction d8.  All computations are reproduced by
`scripts/kk_ensemble.py`, `scripts/eigen_table.py`, `scripts/verify_symbolic.py`, with saved
outputs `results/kk_ensemble_output.txt`, `results/eigen_table_output.txt`,
`results/verify_symbolic_output.txt`.*

---

## 0. Executive summary

We formulate a finite-dimensional p-adic Kaluza–Klein (KK) model in which the internal
Laplacian is a self-adjoint operator on a non-degenerate symmetric space over $\mathbb Q_p$;
its KK mass spectrum is the Galois-invariant multiset of $p$-adic eigenvalue valuations (the
Newton polygon of the characteristic polynomial) compared with the Smith/Hodge slopes.  The
ensemble is the normalized Haar measure on $\operatorname{Sym}_n(\mathbb Z_p)$.

Main proved results:

1. **Exact $2\times2$ eigenvalue law** (`Theorem 2.1`, `Corollary 2.3`): for
   $A=\begin{pmatrix}a&b\\ b&c\end{pmatrix}$ with $a,b,c$ iid Haar on $\mathbb Z_p$ ($p$ odd),
   the joint law of $M=v_p(a+c)$ and $D=v_p(ac-b^2)$ is explicit; the marginal law of $D$ is
   the universal formula (valid for all primes $p$, including $p=2$)
   $$
   \mathbb P(D=d)=
   \begin{cases}
   r^d(1-r)(1+r-r^{d/2+1}), & d\ \text{even},\\[2mm]
   r^d(1-r^2)(1-r^{(d+1)/2}), & d\ \text{odd},
   \end{cases}\qquad r=1/p .
   $$
   It is **not geometric** (the naive non-degenerate quadratic-form heuristic fails because the
   determinant cone is singular at $0$).  We have $\mathbb E[D]=\frac1{p-1}+\frac1{p^3-1}$.

2. **Sharp Newton/Hodge theorem in rank 2** (`Theorem 2.5`): Newton polygon of the
   characteristic polynomial equals the Hodge polygon of the Smith normal form for every
   symmetric $2\times2$ matrix over $\mathbb Z_p$ when $p\equiv3\pmod 4$.  For $p\equiv1\pmod4$
   the **non-ordinary locus** (Newton strictly above Hodge) is exactly
   $\{e<D/2\text{ and }v_p(\operatorname{tr}B)>0,\ v_p(\det B)>0\}$ for the primitive matrix
   $B=p^{-e}A$, and has exact probability
   $$
   \mathbb P\bigl(\mathrm{Newton}(A)\ne \mathrm{Hodge}(A)\bigr)=\frac{2(p-1)}{p^3-1}.
   $$
   Explicit counterexample for $p=5$: $A=\begin{pmatrix}1&2\\2&-1\end{pmatrix}$ has Newton
   slopes $(\tfrac12,\tfrac12)$ and Hodge slopes $(0,1)$.

3. **General $n$ determinant theorem** (`Theorem 3.2`): with
   $F_n(z)=\int_{\operatorname{Sym}_n(\mathbb Z_p)} z^{v_p(\det A)}\,dA$, one has
   $$
   F_{2m+1}(z)=\frac{\prod_{j=0}^{m}(p^{2j+1}-1)}
     {(p-z)\prod_{j=1}^{m}(p^{2j+1}-z^2)},\qquad
   F_{2m}(z)=\frac{\prod_{j=0}^{m-1}(p^{2j+1}-1)\,(p^{2m+1}-z)}
     {(p-z)\prod_{j=1}^{m}(p^{2j+1}-z^2)} .
   $$
   Hence $\mathbb P(v_p(\det A)=k)=(1-p^{-n})p^{-k}+O(p^{-3k/2})$ as $k\to\infty$,
   $$
   \mathbb E[v_p(\det A)]=
   \begin{cases}
   \frac1{p-1}+\sum_{j=1}^{m}\frac{2}{p^{2j+1}-1},&n=2m+1,\\[1mm]
   \frac1{p-1}+\sum_{j=1}^{m-1}\frac{2}{p^{2j+1}-1}+\frac{1}{p^{2m+1}-1},&n=2m.
   \end{cases}
   $$

4. **Large-$n$ p-adic spectral collapse** (`Theorem 3.5`, `Corollary 3.6`): as $n\to\infty$,
   $v_p(\det A)\Rightarrow D_\infty$ with finite law given by
   $F_\infty(z)=\frac{p-1}{p-z}\prod_{j\ge1}\frac{1-p^{-(2j+1)}}{1-z^2p^{-(2j+1)}}$; the corank
   of $A\bmod p$ converges to the law
   $\mathbb P(\mathrm{corank}=c)=\rho_\infty/\prod_{j=1}^c(p^j-1)$ with
   $\rho_\infty=\prod_{j\ge0}(1-p^{-(2j+1)})>0$.  In particular, with probability
   $\to\rho_\infty$ **all $n$ eigenvalues are $p$-adic units**, and the number of non-unit
   Smith exponents stays tight as $n\to\infty$ — the exact opposite of the archimedean
   Wigner semicircle, whose support is a fixed interval.

5. **Certified numerics**: exact rational exhaustive enumeration modulo $p^K$ for
   $(n,p,K)=(2,3,4),(2,5,3),(2,7,2),(2,11,2),(2,2,6),(3,3,2),(3,2,2)$ verifies every exact
   formula with zero mismatches, together with symbolic SymPy checks of the determinant
   recursion and product formula for $n\le7$.

The report ends with a proved/computed/open ledger and an explicit distinction between the
p-adic analogue, the genuinely new results, and what fails to have a p-adic counterpart.

---

## 1. The p-adic KK object

### 1.1 Archimedean calibration

On an internal compact space $K$ with Laplace operator $\Delta_K$ of discrete spectrum
$0=\lambda_1\le\lambda_2\le\cdots\to\infty$, KK reduction of a free scalar on
$\mathbb R^{1,d}\times K$ yields the tower of masses $m_i^2=\lambda_i$.  For the circle
$K=S^1(R)$ one has $\lambda_k=(k/R)^2$, $k\in\mathbb Z$, and
$$
\Theta_{S^1(R)}(t)=\sum_{k\in\mathbb Z}e^{-t k^2/R^2},\qquad
\zeta_{S^1(R)}(s)=\sum_{k\ne0}(k/R)^{-2s}=2R^{2s}\zeta(2s),
$$
with a simple pole at $s=\tfrac12$ and Weyl law $\#\{\lambda_i\le x\}\sim \frac{2R}{\pi}\sqrt x$.
For a random real symmetric $n\times n$ matrix (Wigner ensemble, entries with variance $1/n$),
the empirical spectral measure converges to the Wigner semicircle density
$\frac1{2\pi}\sqrt{4-x^2}$ on $[-2,2]$.

### 1.2 p-adic replacement

Over $\mathbb Q_p$ there is no order and no positivity.  A finite-dimensional internal space
of dimension $n$ is modelled by a non-degenerate symmetric bilinear space $(V,\langle\cdot,\cdot\rangle)$
over $\mathbb Q_p$ (char $\ne2$ for the moment), and an internal Laplacian by a
self-adjoint operator $A\in\operatorname{Sym}_n(\mathbb Q_p)$.  Its characteristic polynomial
$\chi_A(T)$ has roots $\lambda_1,\dots,\lambda_n$ in $\overline{\mathbb Q}_p$ (with
multiplicity), a Galois-stable multiset; this multiset is the **p-adic KK mass spectrum**.
The two natural arithmetic invariants are:

* **Newton polygon** $\mathcal N(A)$: lower convex hull of $(k,v_p(\gamma_{n-k}))$ where
  $\chi_A(T)=T^n+\gamma_1T^{n-1}+\cdots+\gamma_n$; its slopes are $-v_p(\lambda_i)$
  (or the valuations $v_p(\lambda_i)$ in ascending order depending on convention).
  We use $v_i:=v_p(\lambda_i)\ge0$ when $A$ is integral.
* **Hodge polygon** $\mathcal H(A)$: the Smith normal form of $A$ as a $\mathbb Z_p$-linear
  map has invariant factors $p^{a_1}\mid p^{a_2}\mid\cdots\mid p^{a_n}$ with
  $0\le a_1\le\cdots\le a_n$; the Hodge slopes are $a_1,\dots,a_n$.  Equivalently
  $a_i=\min$ valuation of the $i\times i$ minors (with the standard determinantal
  convention).

For $A\in\operatorname{Sym}_n(\mathbb Z_p)$, both polygons have the same endpoint
$\sum_i v_i=\sum_i a_i=v_p(\det A)=:D$.  The p-adic analogue of the KK spectral measure is
the empirical measure of the $v_i$'s (or of the Hodge exponents $a_i$); the analogue of a
mode of mass $m$ is the real number $|\lambda_i|_p=p^{-v_i}\in(0,1]$.  The p-adic spectral
zeta of $A$ is the finite sum $\zeta_A(s)=\sum_i |\lambda_i|_p^s=\sum_i p^{-s v_i}$.

### 1.3 The ensemble

We take the normalized Haar measure on the additive profinite group $\operatorname{Sym}_n(\mathbb Z_p)$
(the symmetric matrices with entries in $\mathbb Z_p$).  Equivalently, for every $K\ge1$
the reduction modulo $p^K$ is uniform on $\operatorname{Sym}_n(\mathbb Z/p^K\mathbb Z)$;
each residue class has measure $p^{-K n(n+1)/2}$.  This is the natural scale-invariant
unit-scale ensemble: for any $e\in\mathbb Z$, the law of $p^e A$ is the same as shifting
all valuations by $e$.  It is the p-adic analogue of a Wigner ensemble normalized at the
$\mathbb Z_p$ lattice.

**What is analogue, what is new, what fails.**  The formulation of the p-adic mass matrix,
its Newton polygon and its congruence (Hodge) slopes is the natural p-adic analogue of
archimedean KK spectral data.  The exact laws in Theorems 2.1, 3.2, the non-ordinary
probability in Theorem 2.5 and the collapse phenomenon in Corollary 3.6 are new
concrete theorems for this ensemble (to the best of our knowledge; the determinant
generating function is also the Igusa local zeta function of the determinant on symmetric
matrices, which we re-derive here by a self-contained rank recursion).  What fails is
positivity/order, a continuous radius deformation, real eigenvalue ordering and the Wigner
semicircle; the p-adic measure is atomic and collapses to units (Corollary 3.6).  These
failures are quantified in §5.

---

## 2. Exact theory in rank 2

Let $p$ be an odd prime, $r=1/p$, and
$$
A=\begin{pmatrix}a&b\\ b&c\end{pmatrix},\qquad a,b,c\ \text{iid Haar on }\mathbb Z_p.
$$
Put
$$
s=a+c,\qquad x=a-c,\qquad d=ac-b^2,\qquad Q=x^2+4b^2,
\qquad M=v_p(s),\quad D=v_p(d).
$$
Since $d=(s^2-Q)/4$ and $4$ is a $p$-adic unit, $D=v_p(s^2-Q)$.

### 2.1 Newton polygon of a $2\times2$ characteristic polynomial

The characteristic polynomial is $T^2-sT+d$, with Newton polygon the lower convex hull of
$(0,D),(1,M),(2,0)$.  Therefore:

* if $2M\ge D$ (i.e. $M\ge D/2$), the hull is the single segment from $(0,D)$ to $(2,0)$
  and both eigenvalues have valuation $D/2$;
* if $2M<D$, the hull has two segments and the eigenvalue valuations are $M$ and $D-M$.

So, writing $\alpha\le\beta$ for the two valuations (in ascending order),
$$
\alpha=\min(M,D/2),\qquad \beta=D-\alpha=\max(D/2,\,D-M). \tag{2.1}
$$

### 2.2 The law of $Q$

Because $p$ is odd, $(a,c)\leftrightarrow(s,x)$ is a unit-determinant linear change of
variables, so $s,x,b$ are independent Haar-uniform on $\mathbb Z_p$; in particular $M=v_p(s)$
and $K:=v_p(Q)$ are independent, with
$$
\mathbb P(M=m)=(1-r)r^m,\qquad m\ge0. \tag{2.2}
$$
The law of $K$ depends on the Legendre symbol $\chi(-1)$:

* **Split case $p\equiv1\pmod4$**: choose $i\in\mathbb Z_p$ with $i^2=-1$; then
  $Q=(x+2ib)(x-2ib)=uv$ with $(u,v)$ a unit-determinant linear change of $(x,b)$.
  Hence $u,v$ are independent Haar on $\mathbb Z_p$, $v_p(Q)=v_p(u)+v_p(v)$, and
  $$
  \mathbb P(K=k)=(k+1)(1-r)^2r^k,\qquad k\ge0. \tag{2.3s}
  $$
* **Anisotropic case $p\equiv3\pmod4$**: $\mathbb Q_p(i)$ is the unramified quadratic extension,
  $Q=N(x+2bi)$, and $v_p(Q)=2v_{\mathbb Q_p(i)}(x+2bi)$.  Since the residue field has $p^2$
  elements,
  $$
  \mathbb P(K=k)=
  \begin{cases}
  (1-p^{-2})p^{-k},&k\ \text{even},\\
  0,&k\ \text{odd}.
  \end{cases} \tag{2.3a}
  $$
In both cases, conditional on $K=k$, the unit part $q_0=Q/p^k$ is uniform in $\mathbb Z_p^\times$
and independent of $k$.

### 2.3 Conditional law of $D$

Write $s=p^m s_0$ and $Q=p^kq_0$ with $s_0,q_0\in\mathbb Z_p^\times$ uniform and independent
(conditional on $M=m,K=k$).  Then $s^2-Q=p^{2m}s_0^2-p^kq_0$.

* If $k<2m$: $D=k$.
* If $k>2m$: $D=2m$.
* If $k=2m$: $D=2m+L$, where $L=v_p(s_0^2-q_0)$.  Modulo $p$, $s_0^2$ is a uniform non-zero
  square and $q_0$ is uniform in $\mathbb F_p^\times$, so
  $$
  \mathbb P(L=0)=1-\frac1{p-1}=\frac{p-2}{p-1},\qquad
  \mathbb P(L=\ell)=p^{-\ell}\quad(\ell\ge1). \tag{2.4}
  $$
  Indeed, conditional on $q_0\equiv s_0^2\pmod p$, write $q_0=s_0^2+pt$ with $t$ uniform
  in $\mathbb Z_p$; then $v_p(s_0^2-q_0)=1+v_p(t)$ and
  $\mathbb P(v_p(t)=\ell-1)=(1-r)r^{\ell-1}$; multiplying by $\frac1{p-1}$ gives (2.4).

Combining (2.2), (2.3) and this conditional law yields the following exact joint law:
for $m,d\ge0$,
$$
\mathbb P(M=m,D=d)=
\begin{cases}
(1-r)r^m\,\mathbb P(K=d), & d<2m,\\[1mm]
(1-r)r^m\Big(\mathbb P(K>2m)+\mathbb P(K=2m)\frac{p-2}{p-1}\Big), & d=2m,\\[1mm]
(1-r)r^m\,\mathbb P(K=2m)\,r^{d-2m}, & d>2m.
\end{cases} \tag{2.5}
$$
Here $\mathbb P(K>N)=\sum_{k>N}\mathbb P(K=k)$ is given by the elementary geometric sums
from (2.3s)–(2.3a).

**Theorem 2.1 (exact $2\times2$ joint law; $p$ odd).**  *For $a,b,c$ iid Haar on $\mathbb Z_p$
with $p$ odd, the formulas (2.1)–(2.5) give the exact joint law of the eigenvalue valuations
and of the trace/determinant valuations.  Equivalently, for every $(a_2,b_2)\in\mathbb Z_{\ge0}^2$
with $a_2\le b_2$ and $a_2\equiv b_2\pmod2$ (the doubled valuations),*
$$
\mathbb P(2\alpha=a_2,\ 2\beta=b_2)
=\sum_{\substack{m,d\ge0\\ (d,d)=(a_2,b_2)\text{ if }2m\ge d\\ (2m,2(d-m))=(a_2,b_2)\text{ if }2m<d}}
\mathbb P(M=m,D=d). \tag{2.6}
$$
*Proof.*  Immediate from (2.1), the law of $Q$ in §2.2, the conditional law in §2.3 and the
Newton polygon computation of §2.1.  Exhaustive verification: §4. $\square$

Summing (2.5) over $m$ gives a surprisingly simple marginal, independent of $\chi(-1)$:

**Corollary 2.2 (marginal law of $D=v_p(\det A)$).**  *For every prime $p$ (including $p=2$)
and every $d\ge0$,*
$$
\mathbb P(D=d)=
\begin{cases}
r^d(1-r)(1+r-r^{d/2+1}),& d\ \text{even},\\[1mm]
r^d(1-r^2)(1-r^{(d+1)/2}),& d\ \text{odd},
\end{cases}\qquad r=1/p. \tag{2.7}
$$
*In particular $D$ is not geometric; the formal heuristic "# zeros of a non-degenerate
quadratic form modulo $p^k$ is $p^{2k}$" is false for the singular cone $ac-b^2=0$
(the cone is singular at the origin).  Numerically, for $p=3$:
$\mathbb P(D=0,1,2,3,\ldots)=\frac23,\frac{16}{81},\frac{22}{243},\frac{64}{2187},\ldots$.*

*Proof for odd $p$.*  Sum (2.5) over $m$; the three ranges give geometric series and
simplify to (2.7) in both cases (2.3s) and (2.3a).  For $p=2$ the marginal formula is
verified directly and also follows from the universal product formula of Theorem 3.2
(coefficient extraction for $n=2$). $\square$

**Corollary 2.3 (moments and unit modes in rank 2).**  *For $p$ odd:*
$$
\mathbb E[D]=\frac{1}{p-1}+\frac{1}{p^3-1},\qquad
\mathbb P(\alpha=0)=
\begin{cases}
(1-r)(1+r-r^2),&p\equiv1\pmod4,\\
1-r^3,&p\equiv3\pmod4.
\end{cases} \tag{2.8}
$$
*Moreover $\mathbb P(\alpha=0)=\mathbb P(M=0\text{ or }D=0)$ and the p-adic
spectral zeta $\zeta_A(s)=|\lambda_1|_p^s+|\lambda_2|_p^s$ has exact mean computable from
(2.5)–(2.6).*

*Proof.*  $\mathbb E[D]$ follows by differentiating $F_2$ (Theorem 3.2) at $z=1$:
$F_2(z)=\frac{(p-1)(p^3-z)}{(p-z)(p^3-z^2)}$.  For $\alpha=0$, by (2.1)
$\alpha=0\iff M=0\ \text{or}\ D=0$; compute
$\mathbb P(M=0,D=0)=\mathbb P(M=0)\mathbb P(K=0)\mathbb P(L=0)+\ldots$ via (2.5):
it equals $(1-r)(1-r+r^2)$ in the split case and $1-2r+r^3$ in the anisotropic case.
Then $\mathbb P(\alpha=0)=2(1-r)-\mathbb P(M=0,D=0)$.  $\square$

### 2.4 Newton polygon versus Hodge polygon in rank 2

For $A=\begin{pmatrix}a&b\\b&c\end{pmatrix}\in\operatorname{Sym}_2(\mathbb Z_p)$ put
$$
e:=\min\{v_p(a),v_p(b),v_p(c)\},\qquad D=v_p(\det A).
$$
The Smith normal form of $A$ over $\mathbb Z_p$ has elementary divisors $p^e\mid p^{D-e}$
(for a $2\times2$ matrix over a DVR, the first invariant factor is the gcd of the entries
and the product is $\det$), so the Hodge slopes are $(e,D-e)$.  Write
$A=p^eB$ with $B$ primitive (at least one entry a unit) and put
$$
M'=v_p(\operatorname{tr}B),\qquad D'=v_p(\det B).
$$
Then $M=e+M'$, $D=2e+D'$.  Comparing the Newton formula (2.1) with $(e,e+D')$ gives:

**Theorem 2.5 (rank-2 Newton/Hodge dichotomy).**  *Let $p$ be odd.*
1. *If $p\equiv3\pmod4$, then $\mathcal N(A)=\mathcal H(A)$ for every
   $A\in\operatorname{Sym}_2(\mathbb Z_p)$.*
2. *If $p\equiv1\pmod4$, then $\mathcal N(A)$ is strictly above $\mathcal H(A)$ if and only
   if $D'>0$ and $M'>0$, i.e. if and only if the reduction $B\bmod p$ is primitive with
   $\operatorname{tr}(B)\equiv\det(B)\equiv0\pmod p$.  The exact probability is*
$$
\mathbb P\bigl(\mathcal N(A)\ne\mathcal H(A)\bigr)
=\frac{2(p-1)}{p^3-1}. \tag{2.9}
$$
*For $p\equiv3\pmod4$ this probability is $0$.*

*Proof.*  Write $A=p^eB$ as above.  If $D'=0$ then $D=2e$ and $M=e+M'\ge e=D/2$, so (2.1)
gives Newton slopes $(e,e)=$ Hodge slopes.  If $D'>0$ and $M'=0$, then $2M=2e<2e+D'=D$, so
(2.1) gives Newton slopes $(e,D-e)=$ Hodge.  If $D'>0$ and $M'>0$:
* when $2M'<D'$, Newton slopes are $(e+M',e+D'-M')$, both strictly between $e$ and $e+D'$,
  so Newton is strictly above Hodge;
* when $2M'\ge D'$, Newton slopes are $(e+D'/2,e+D'/2)\ne(e,e+D')$ since $D'>0$, again
  strictly above.
So non-ordinariness is equivalent to $B$ primitive with $p\mid\operatorname{tr}B$ and
$p\mid\det B$.  Now over $\mathbb F_p$,
$$
B=\begin{pmatrix}a_0&b_0\\ b_0&c_0\end{pmatrix},\quad a_0+c_0=0,\quad a_0c_0-b_0^2=0
\iff c_0=-a_0,\quad a_0^2+b_0^2=0 .
$$
If $p\equiv3\pmod4$ then $a_0^2+b_0^2=0$ has only $(0,0)$, no primitive $B$.
If $p\equiv1\pmod4$, choose $i^2=-1$; the non-zero solutions are
$(a_0,b_0)=(a,i a)$ or $(a,-ia)$ with $a\in\mathbb F_p^\times$, giving $2(p-1)$ primitive
matrices among the $p^3-1$ primitive symmetric matrices modulo $p$.  For every fixed
$e\ge0$, conditional on $v_p(A)=e$ the primitive reduction $B\bmod p$ is uniform among the
$p^3-1$ nonzero symmetric matrices over $\mathbb F_p$, so the conditional probability is
$2(p-1)/(p^3-1)$; since the events $v_p(A)=e$ partition the space (with probabilities
$(1-p^{-3})p^{-3e}$ summing to $1$), the total probability is $\frac{2(p-1)}{p^3-1}$.
$\square$

**Explicit non-ordinary example ($p=5$).**  $A=\begin{pmatrix}1&2\\2&-1\end{pmatrix}$ has
$\operatorname{tr}A=0$ ($M=\infty$), $\det A=-5$ ($D=1$), entries not all divisible by $5$
($e=0$).  Hence Hodge slopes are $(0,1)$ while $\chi_A(T)=T^2-5$ has Newton slopes
$(\tfrac12,\tfrac12)$: strictly above Hodge.  This is a genuine p-adic KK phenomenon with no
archimedean analogue: eigenvalues can have half-integral valuation, and the Newton polygon
can be strictly above the congruence polygon.

---

## 3. General $n$

### 3.1 Rank distribution and a recursion

Let $\operatorname{Sym}_n(\mathbb Z_p)$ carry normalized Haar measure.  For
$A\in\operatorname{Sym}_n(\mathbb F_p)$ let $\mathrm{rk}(A)$ be its rank.  The number of
symmetric $n\times n$ matrices over $\mathbb F_q$ of rank $r$ is
$$
N_{n,r}(q)=\binom{n}{r}_q \mathrm{NS}_r(q),
$$
where $\binom{n}{r}_q$ is the Gaussian binomial and $\mathrm{NS}_r(q)$ is the number of
non-singular symmetric $r\times r$ matrices over $\mathbb F_q$.  Indeed, choosing the kernel
$K$ ($\dim K=n-r$) and a non-degenerate symmetric form on $V/K$ determines $A$
uniquely.  For $q=p$ a prime,
$$
\mathrm{NS}_r(p)=p^{r(r+1)/2}\rho_r(p),\qquad
\rho_r(p):=\prod_{\substack{1\le j\le r\\ j\ \text{odd}}}(1-p^{-j}), \tag{3.1}
$$
so the probability that a Haar-random $A\in\operatorname{Sym}_n(\mathbb Z_p)$ has mod-$p$
rank $r$ is
$$
\rho_{n,r}:=\frac{N_{n,r}(p)}{p^{n(n+1)/2}}
=\binom{n}{r}_p p^{-r(2n-r+1)/2}\rho_{n-r}(p). \tag{3.2}
$$
Formula (3.1) is the standard count of non-degenerate symmetric forms over $\mathbb F_p$
(valid for all primes, including $p=2$; for $p=2$ we also verified it by exhaustive
enumeration for $n\le5$, see output).  In particular
$$
\rho_{n,n}=\rho_n(p)=\prod_{\substack{0\le j\le n\\ j\ \text{odd}}}(1-p^{-j}). \tag{3.3}
$$

**Proposition 3.1 (Schur-complement recursion).**  *Let $F_n(z)=\mathbb E[z^{v_p(\det A)}]$,
$F_0=1$.  For every prime $p$ and $n\ge1$,*
$$
F_n(z)=\sum_{r=0}^{n}\rho_{n,r}\,z^{n-r}F_{n-r}(z), \tag{3.4}
$$
*i.e.*
$$
F_n(z)\bigl(1-\rho_{n,0}z^n\bigr)
=\rho_{n,n}+\sum_{m=1}^{n-1}\rho_{n,m}\,z^{n-m}F_m(z)
\qquad(\rho_{n,0}=p^{-n(n+1)/2}). \tag{3.5}
$$

*Proof.*  Let $r=\mathrm{rk}(A\bmod p)$.  A nonzero $r\times r$ minor of $A\bmod p$ lifts to
an invertible $r\times r$ minor of $A$ over $\mathbb Z_p$; after a fixed permutation of
coordinates we may write
$A=\begin{pmatrix}A_{11}&A_{12}\\ A_{12}^T&A_{22}\end{pmatrix}$ with
$A_{11}\in\mathrm{GL}_r(\mathbb Z_p)$ symmetric.  Congruence by the unipotent matrix
$U=\begin{pmatrix}I&-A_{11}^{-1}A_{12}\\0&I\end{pmatrix}\in\mathrm{GL}_n(\mathbb Z_p)$
gives $U^TAU=\operatorname{diag}(A_{11},S)$ with
$S=A_{22}-A_{12}^TA_{11}^{-1}A_{12}$.  The shear is measure-preserving and
$A\mapsto(A_{11},A_{12},S)$ is a bijection on the open set where the chosen minor is
invertible.  The condition $\mathrm{rk}(A\bmod p)=r$ is $S\equiv0\pmod p$; conditional on it,
$B:=S/p$ is Haar-uniform on $\operatorname{Sym}_{n-r}(\mathbb Z_p)$ and independent of
$(A_{11},A_{12})$.  Since $\det A=\det(A_{11})\det(S)$ with $\det(A_{11})\in\mathbb Z_p^\times$,
$$
v_p(\det A)=(n-r)+v_p(\det B).
$$
Averaging over the rank-$r$ stratum (probability $\rho_{n,r}$) gives (3.4). $\square$

### 3.2 The determinant generating function

**Theorem 3.2 (exact determinant law).**  *For every prime $p$ and $n\ge1$,
$$
F_n(z)=
\begin{cases}
\dfrac{\prod_{j=0}^{m}(p^{2j+1}-1)}
{(p-z)\prod_{j=1}^{m}(p^{2j+1}-z^2)},& n=2m+1,\\[5mm]
\dfrac{\prod_{j=0}^{m-1}(p^{2j+1}-1)\,(p^{2m+1}-z)}
{(p-z)\prod_{j=1}^{m}(p^{2j+1}-z^2)},& n=2m.
\end{cases} \tag{3.6}
$$
*Proof.*  For $n=1$, $F_1(z)=\sum_{k\ge0}(1-r)r^kz^k=\frac{p-1}{p-z}$.  For $n=2$, direct
substitution of $\rho_{2,2}=1-r$, $\rho_{2,1}=(p^2-1)/p^3$, $\rho_{2,0}=p^{-3}$ into (3.5)
gives $F_2(z)=\frac{(p-1)(p^3-z)}{(p-z)(p^3-z^2)}$.  In general one checks by induction that
the right-hand side of (3.6) satisfies (3.5): after clearing denominators, the residual is a
polynomial in $p,z$ which is identically zero; equivalently the solution obeys the two-step
recurrences
$$
\frac{F_{2m+1}(z)}{F_{2m-1}(z)}=\frac{p^{2m+1}-1}{p^{2m+1}-z^2},\qquad
\frac{F_{2m}(z)}{F_{2m-1}(z)}=\frac{p^{2m+1}-z}{p^{2m+1}-z^2}, \tag{3.7}
$$
which follow from (3.5) and (3.1)–(3.2) by elementary cancellation.  We verified the
residual is identically zero with SymPy for $n=1,\dots,7$
(`results/verify_symbolic_output.txt`), and the formula is also confirmed by exact
exhaustive enumeration for $n=2$ (all primes below) and $n=3$ ($p=2,3$). $\square$

**Corollary 3.3 (exact coefficients and asymptotics).**  *From (3.6):*
1. *$F_n(1)=1$ and*
   $$
   \mathbb E[v_p(\det A)]=F_n'(1)=
   \begin{cases}
   \frac1{p-1}+\displaystyle\sum_{j=1}^{m}\frac{2}{p^{2j+1}-1},&n=2m+1,\\[2mm]
   \frac1{p-1}+\displaystyle\sum_{j=1}^{m-1}\frac{2}{p^{2j+1}-1}+\frac1{p^{2m+1}-1},&n=2m.
   \end{cases} \tag{3.8}
   $$
2. *The pole of $F_n$ of smallest modulus is $z=p$; the other poles are
   $z=\pm p^{j+1/2}$, $1\le j\le\lfloor n/2\rfloor$.  Hence*
   $$
   \mathbb P(v_p(\det A)=k)=(1-p^{-n})p^{-k}+O\!\left(p^{-3k/2}\right),\qquad k\to\infty, \tag{3.9}
   $$
   *with an explicit constant from the residue at $z=\pm p^{3/2}$.  The leading coefficient
   is proved by computing the residue at $z=p$: $\lim_{z\to p}(z-p)F_n(z)$ equals
   $-(1-p^{-n})p$.*
3. *Exact formulas for small $n$:*
   $$
   \mathbb P_{n=2}(D=2m)=(1-p^{-2})p^{-2m}-(p-1)p^{-3m-2},\qquad
   \mathbb P_{n=2}(D=2m+1)=(1-p^{-2})p^{-2m-1}-(1-p^{-2})p^{-3m-2}, \tag{3.10}
   $$
   $$
   \mathbb P_{n=3}(D=2m)=(1-p^{-3})\bigl(p^{-2m}-p^{-3m-1}\bigr),\qquad
   \mathbb P_{n=3}(D=2m+1)=(1-p^{-3})\bigl(p^{-2m-1}-p^{-3m-2}\bigr). \tag{3.11}
   $$
   In particular for $n=2$, (3.10) is the same as (2.7); for $n=3$ the leading
   $(1-p^{-3})p^{-k}$ is accompanied by an alternating-sign correction of order
   $p^{-3k/2}$.

*Proof.*  (3.8) is logarithmic differentiation of (3.6) at $z=1$.  For (3.9), expand into
partial fractions; the residue at $z=p$ gives the leading coefficient, and the next poles
$z=\pm p^{3/2}$ have modulus $p^{3/2}>p$.  Partial fraction computations for $n=2,3$ yield
(3.10)–(3.11); the symbolic checks are in `verify_symbolic_output.txt`. $\square$

### 3.3 Large-$n$ limit

Taking $m\to\infty$ in (3.6) gives a convergent infinite product for $|z|<p^{3/2}$:
$$
F_\infty(z):=\lim_{n\to\infty}F_n(z)
=\frac{p-1}{p-z}\prod_{j=1}^{\infty}\frac{1-p^{-(2j+1)}}{1-z^2p^{-(2j+1)}}. \tag{3.12}
$$
Since $F_\infty(1)=1$ and $F_\infty$ is analytic in a neighbourhood of the closed unit
disc? (nearest singularity at $z=p>1$), $F_\infty$ is a probability generating function of
a finite integer-valued random variable $D_\infty$.

**Theorem 3.4 (limit law of the determinant valuation).**  *As $n\to\infty$,
$D_n:=v_p(\det A_n)\Rightarrow D_\infty$ with generating function (3.12).  In particular
$$
\mathbb E[D_\infty]=\frac1{p-1}+\sum_{j=1}^{\infty}\frac{2}{p^{2j+1}-1},\qquad
\mathbb P(D_\infty=0)=\rho_\infty:=\prod_{j=0}^{\infty}(1-p^{-(2j+1)})>0, \tag{3.13}
$$
and all moments of $D_\infty$ are finite.*

*Proof.*  $F_n$ are probability generating functions of non-negative integer variables.
For $0\le z<1$ the products (3.6) converge monotonically to (3.12); by continuity of
probability generating functions on $[0,1]$ (or uniform convergence on $|z|\le r<1$) this
gives convergence in distribution.  $F_\infty(1)=1$ shows $D_\infty<\infty$ a.s.;
differentiating at $1$ gives (3.13). $\square$

**Corollary 3.5 (limiting corank law and Smith partition).**  *For fixed $c\ge0$,*
$$
\mathbb P\bigl(\mathrm{corank}(A\bmod p)=c\bigr)=\rho_{n,n-c}
\longrightarrow \frac{\rho_\infty}{\prod_{j=1}^{c}(p^j-1)}. \tag{3.14}
$$
*The probabilities on the right sum to $1$ (Euler's identity
$\sum_{c\ge0}(\prod_{j=1}^c(p^j-1))^{-1}=\rho_\infty^{-1}$).  More generally, the
limiting distribution of the finite Smith partition
$\Lambda=(\lambda_1\ge\lambda_2\ge\cdots)$ is*
$$
\mathbb P(\Lambda=\lambda)=
\frac{\rho_\infty}{\prod_{j=1}^{\lambda_1}(p^j-1)}\,
\mathbb P_{\lambda_1}^{\mathrm{finite}}(\lambda'), \tag{3.15}
$$
*where $\mathbb P_m^{\mathrm{finite}}$ is the rank-$m$ Smith law obtained from (3.4), and
$\lambda'$ is the partition whose conjugate is $(\lambda_2,\lambda_3,\ldots)$ (the
nondecreasing sequence $(b_1,\ldots,b_{\lambda_1})$ with
$\#\{i:b_i\ge k\}=\lambda_{k+1}$).*

*Proof.*  From (3.2),
$\rho_{n,n-c}=\binom{n}{c}_p p^{-c(2n-c+1)/2}\rho_{n-c}$, and as $n\to\infty$ for fixed $c$,
$\binom{n}{c}_p\sim p^{cn-c(c-1)/2}/\prod_{j=1}^c(p^j-1)$ and
$\rho_{n-c}/\rho_n\to1$; multiplying gives (3.14).  The partition formula follows from
iterating the Schur recursion, exactly as in §3.1. $\square$

**Corollary 3.6 (p-adic spectral collapse).**  *Let $A_n$ be Haar-random on
$\operatorname{Sym}_n(\mathbb Z_p)$, and let $N_n^{\mathrm{pos}}$ be the number of positive
Smith exponents (equivalently, the corank of $A_n\bmod p$).  Then
$N_n^{\mathrm{pos}}\Rightarrow N_\infty^{\mathrm{pos}}$ with the law (3.14), a finite
random variable; in particular $N_n^{\mathrm{pos}}/n\to0$ in probability.  Moreover,
$$
\mathbb P(\text{all eigenvalues of }A_n\text{ are }p\text{-adic units})
=\mathbb P(\det A_n\in\mathbb Z_p^\times)=\rho_n\longrightarrow\rho_\infty>0. \tag{3.16}
$$
*So, unlike the archimedean Wigner ensemble, a large random p-adic KK mass matrix is
"asymptotically unimodular": all but $O(1)$ Smith/Hodge mass levels are units, and with
probability $\rho_\infty>0$ the entire spectrum consists of units.*

*Proof.*  (3.14) gives tightness of the corank; $\mathbb E[\mathrm{corank}]\to
\sum_c c\rho_\infty/\prod_{j=1}^c(p^j-1)<\infty$, so Chebyshev gives
$N_n^{\mathrm{pos}}/n\to0$.  If $\det A_n$ is a unit then every eigenvalue of the monic
characteristic polynomial has valuation $0$.  Finally $\mathbb P(\det A_n=0\bmod p)=\rho_{n,n}
=\rho_n\to\rho_\infty$ by (3.3). $\square$

**Remark 3.7 (Newton slopes for $n\ge3$).**  Corollary 3.6 concerns the Smith (Hodge)
spectrum, which is completely controlled.  The distribution of individual Newton slopes
$v_p(\lambda_i)$ for $n\ge3$ is not determined by Theorem 3.2; it is the main open problem
of this direction (see §6).  For $n=2$ it is fully determined by Theorem 2.1.
We do **not** claim a limit theorem for Newton slopes in general.

---

## 4. Certified computations

### 4.1 Method

* **Exact formulas** are evaluated in `fractions.Fraction` (no floating point in any equality).
* **Exhaustive enumeration**: for given $n,p,K$ we enumerate all symmetric matrices modulo
  $p^K$; each residue class has the same Haar measure $p^{-K n(n+1)/2}$, so counting gives
  exact rational probabilities for events determined modulo $p^K$.  A valuation capped at
  $K$ means the event $v\ge K$.
* **Symbolic verification** of rational-function identities (recursion, product formula,
  residues, partial fractions, $q$-series normalization) is performed with SymPy.

### 4.2 Enumeration versus exact laws (from `results/kk_ensemble_output.txt`)

| $n$ | $p$ | $K$ | total matrices | $(m,d)$ pairs checked | mismatches | $D$ marginal mismatches | non-ordinary fully determined |
|---|---|---|---|---|---|---|---|
| 2 | 3 | 4 | 531441 | 16 | 0 | 0 | 0 |
| 2 | 5 | 3 | 1953125 | 9 | 0 | 0 | 128/3125 (at $M=D=1$) |
| 2 | 7 | 2 | 117649 | 4 | 0 | 0 | 0 |
| 2 | 11 | 2 | 1771561 | 4 | 0 | 0 | 0 |
| 2 | 2 | 6 | 262144 | 36 | 0 | 0 | 535/4096 (partial) |
| 3 | 3 | 2 | 531441 | — | — | — | $P(D{=}0)=52/81$, $P(D{=}1)=52/243$, match |
| 3 | 2 | 2 | 4096 | — | — | — | $P(D{=}0)=7/16$, $P(D{=}1)=7/32$, match |

For $n=2$, the joint law (2.5) matches enumeration for all $m,d<K$ (e.g. $p=3,K=4$: 16/16
pairs, $p=5,K=3$: 9/9 pairs).  For $n=3,p=3,K=2$ the exhaustive distribution is
$P(D=0)=52/81$, $P(D=1)=52/243$, $P(D\ge2)=35/243$, in exact agreement with the recursion,
and for $n=3,p=2,K=2$: $7/16,7/32,11/32$, exact agreement with the same universal recursion.
For $n=2,p=2,K=6$, the marginal formula (2.7) matches all $d<K$ and the tail
$P(D\ge6)=23/1024$ exactly.

### 4.3 Tables of exact laws

**Table 4.1. Marginal $P(D=d)$ for $n=2$ (formula (2.7)), $d=0,\dots,6$.**

| $p$ | $P(D=0)$ | $P(D=1)$ | $P(D=2)$ | $P(D=3)$ | $P(D=4)$ | $P(D=5)$ | $P(D=6)$ |
|---|---|---|---|---|---|---|---|
| 2 | 1/2 | 3/16 | 5/32 | 9/128 | 11/256 | 21/1024 | 23/2048 |
| 3 | 2/3 | 16/81 | 22/243 | 64/2187 | 70/6561 | 208/59049 | 214/177147 |
| 5 | 4/5 | 96/625 | 116/3125 | 576/78125 | 596/390625 | 2976/9765625 | 2996/48828125 |
| 7 | 6/7 | 288/2401 | 330/16807 | 2304/823543 | 2346/5764801 | 16416/282475249 | 16458/1977326743 |

**Table 4.2. Rank-2 constants.**

| $p$ | $\mathbb P(\alpha=0)$ | $\mathbb E[D]=\frac1{p-1}+\frac1{p^3-1}$ | $\mathbb P(\mathcal N\ne\mathcal H)$ |
|---|---|---|---|
| 3 | 26/27 = 0.962963 | 7/13 = 0.538462 | 0 |
| 5 | 116/125 = 0.928000 | 8/31 = 0.258065 | 2/31 = 0.064516 |
| 7 | 342/343 = 0.997085 | 29/171 = 0.169591 | 0 |
| 11 | 1330/1331 = 0.999249 | 67/665 = 0.100752 | 0 |
| 13 | 2172/2197 = 0.988621 | 46/549 = 0.083789 | 2/183 = 0.010929 |

**Table 4.3. Rank-2 eigenvalue valuations $P(2\alpha=a_2,2\beta=b_2)$ for $p=5$
(truncated exact sum, truncation bound $<10^{-30}$).**

| $(a_2,b_2)$ | probability | comment |
|---|---|---|
| (0,0) | 0.800000000000 | both eigenvalues units |
| (0,2) | 0.102400000000 | one unit, one valuation $1$ |
| (0,4) | 0.020480000000 | |
| (0,6) | 0.004096000000 | |
| (1,1) | 0.051200000000 | **half-integral** slopes, non-ordinary |
| (2,2) | 0.016640000000 | |
| (2,4) | 0.002457600000 | |
| (3,3) | 0.000819200000 | half-integral, non-ordinary |
| (4,4) | 0.000215040000 | |
| (5,5) | 0.000009830400 | half-integral, non-ordinary |

The pairs with integer slopes include both ordinary matrices and non-ordinary matrices whose
Newton polygon is strictly above Hodge with integer slopes.  The half-integral pairs
$(k,k)$ with $k$ odd form the subset of the non-ordinary locus with $M\ge D/2$; for $p=5$
their total probability is $\sum_{\text{odd }k}P(k,k)=0.052029136\ldots$, while the full
non-ordinary probability of Theorem 2.5 is $2/31=0.064516\ldots$.

**Table 4.4. Mode counting $\mathbb E[N_A(r)]=\mathbb E[\#\{i:v_p(\lambda_i)\le r\}]$
for $n=2$ (truncated sum; tail bound $<10^{-20}$).**

| $p$ | $r=0$ | $r=1$ | $r=2$ | $r=3$ |
|---|---|---|---|---|
| 3 | 1.629630 | 1.887517 | 1.962912 | 1.987652 |
| 5 | 1.728000 | 1.969152 | 1.994199 | 1.998844 |
| 7 | 1.854227 | 1.979583 | 1.997085 | 1.999584 |

**Table 4.5. Large-$n$ constants.**

| $p$ | $\rho_\infty=\prod_{j\ge0}(1-p^{-(2j+1)})$ | $\mathbb E[D_\infty]$ | $\mathbb P(\mathrm{corank}=0,1,2,3)$ |
|---|---|---|---|
| 2 | 0.419422441795 | 1.371194932764 | 0.419422, 0.419422, 0.139807, 0.019972 |
| 3 | 0.639004576637 | 0.586216769886 | 0.639005, 0.319502, 0.039938, 0.001536 |
| 5 | 0.793335470058 | 0.266795904118 | 0.793335, 0.198334, 0.008264, 0.000067 |
| 7 | 0.854591988581 | 0.172636104129 | 0.854592, 0.142432, 0.002967, 0.000009 |
| 11 | 0.908402208133 | 0.101516281389 | 0.908402, 0.090840, 0.000757, 0.000001 |

(Values of $\mathbb E[D_\infty]$ use (3.13); truncated series error $<10^{-15}$ for $p\ge3$
and $<10^{-8}$ for $p=2$ with 80 terms.)

### 4.4 Analytic error bounds

For $n=2,3$, Corollary 3.3 gives exact deviations from the leading geometric law.  For
example $n=3$:
$$
\mathbb P(D=2m)-(1-p^{-3})p^{-2m}=-(1-p^{-3})p^{-3m-1},\qquad
\mathbb P(D=2m+1)-(1-p^{-3})p^{-2m-1}=-(1-p^{-3})p^{-3m-2},
$$
so the error is bounded in absolute value by $(1-p^{-3})p^{-3k/2-1/2}$ for all $k\ge0$.
Symbolic verification for $p=2,3,5$ and $k=0,\dots,7$ is in
`results/kk_ensemble_output.txt` §[7].  For general $n$, (3.9) gives an explicit
$O(p^{-3k/2})$ bound from the residue at $z=\pm p^{3/2}$; the constant is a rational
function of $p$ obtained by partial fractions of (3.6).

---

## 5. Comparison with the archimedean KK circle and the Wigner ensemble

1. **Spectrum.**  Real circle $S^1(R)$: eigenvalues $(k/R)^2$ ($k\in\mathbb Z$), a
   one-dimensional lattice with a quadratic Weyl law
   $\#\{\lambda_i\le x\}\sim\frac{2R}{\pi}\sqrt x$, and spectral zeta
   $2R^{2s}\zeta(2s)$ with a pole at $s=\frac12$.  p-adic rank-$n$ ensemble: the mass
   spectrum is the finite multiset of valuations $v_p(\lambda_i)\in\frac1n\mathbb Z_{\ge0}$;
   the spectral zeta $\zeta_A(s)=\sum_i p^{-s v_i}$ is an entire finite exponential sum, with
   no pole.  Averaging over the ensemble gives the exact finite sums of Tables 4.3–4.4; for
   instance for $n=2$, $p=5$, $\mathbb E[\zeta_A(1)]\approx1.802666858$,
   $\mathbb E[\zeta_A(2)]\approx1.754080946$ (truncation error $<10^{-30}$).

2. **Large-$n$ law.**  Real Wigner matrices have empirical spectral distribution converging
   to the semicircle density on $[-2,2]$; in particular a positive fraction of eigenvalues
   lies in every fixed interval and the spectral radius is $O(1)$.  p-adically, the Smith
   exponents collapse: the number of positive Smith exponents is tight and
   $\mathbb P(\text{all eigenvalues are units})\to\rho_\infty>0$ (Corollary 3.6).  So the
   p-adic analogue of the Wigner semicircle is a Dirac mass at $0$ in the valuation variable
   (unit mass for all but $O(1)$ modes), together with a finite random "gas" of non-unit
   exponents.  There is no continuous semicircle and no universal continuous density.

3. **Non-ordinary phenomenon.**  In rank 2, with probability $2(p-1)/(p^3-1)$ for
   $p\equiv1\pmod4$, the Newton polygon is strictly above the Smith/Hodge polygon and
   eigenvalues have half-integral valuation.  This has no archimedean analogue: real
   symmetric matrices have real eigenvalues and the Newton/Hodge distinction does not exist.
   It is a purely p-adic arithmetic obstruction, controlled by whether $-1$ is a square
   modulo $p$.

4. **What fails.**  There is no positive-definite order on $\mathbb Q_p$; no continuous
   circle radius $R\in\mathbb R_{>0}$ in the p-adic world (only discrete scaling by
   $p^{\mathbb Z}$); no real eigenvalue ordering; no continuous Wigner semicircle; no
   Weyl law of the form $\#\{\lambda_i\le x\}\sim c\sqrt x$ for a fixed finite-dimensional
   p-adic ensemble.  The p-adic theory replaces these by valuation distributions, Newton
   versus Hodge polygons, and profinite Haar measure.

---

## 6. Proved / computed / open ledger

### Proved

* **Theorem 2.1 + Corollary 2.2–2.3** (rank 2): exact joint law (2.5) of
  $(M,D)=(v_p(a+c),v_p(ac-b^2))$, exact marginal (2.7) (all primes, including $p=2$),
  exact eigenvalue law (2.6), $\mathbb E[D]=1/(p-1)+1/(p^3-1)$, $\mathbb P(\alpha=0)$.
* **Theorem 2.5** (rank 2 Newton/Hodge dichotomy): Newton = Hodge for all symmetric
  $2\times2$ matrices over $\mathbb Z_p$ when $p\equiv3\pmod4$; for $p\equiv1\pmod4$
  non-ordinary locus has probability $2(p-1)/(p^3-1)$, with explicit example $p=5$.
* **Proposition 3.1**: Schur-complement recursion (3.4)–(3.5) for all primes $p$.
* **Theorem 3.2 + Corollary 3.3**: product formula (3.6) for $F_n(z)$, exact mean (3.8),
  asymptotic (3.9), exact formulas (3.10)–(3.11).
* **Theorem 3.4 + Corollaries 3.5–3.6**: limit law $D_n\Rightarrow D_\infty$, limiting corank
  law (3.14), limiting Smith partition (3.15), spectral collapse (3.16).

### Computed and certified

* Exhaustive exact enumeration modulo $p^K$ for $(n,p,K)$ listed in §4.2, all zero
  mismatches against (2.5), (2.7), the recursion and (3.6).
* SymPy verification of the recursion residual $=0$ for $n\le7$, $F_n(1)=1$, exact means,
  residues at $z=p$, and the $q$-series normalization.
* Tables 4.1–4.5, including exact rational values for $P(D=d)$ and float values with explicit
  truncation bounds for spectral moments and mode counts.

### Open / not proved here

1. **Newton slopes for general $n\ge3$**: the distribution of individual eigenvalue
   valuations $v_p(\lambda_i)$ and the limiting empirical distribution of Newton slopes.
   We proved only the determinant valuation law and the Smith/Hodge collapse; the rank-2
   Newton/Hodge theorem does not extend by our methods to $n\ge3$.
2. **General $n$ Newton–Hodge comparison**: for $n\ge3$ the exact probability that the
   Newton polygon is strictly above the Hodge polygon is not computed.  (The standard
   Newton-above-Hodge inequality for matrices over a DVR is classical, but its equality
   locus and measure for random symmetric matrices are open here.)
3. **$p=2$ joint law in rank 2**: the marginal (2.7) is verified and follows from the
   universal product formula, but a direct derivation of the joint law $(M,D)$ for $p=2$
   (where the change of variables $(a,c)\mapsto(s,x)$ has determinant $-2$) was not
   carried out; the $p=2$ non-ordinary probability is only partially bracketed by
   enumeration.
4. **Relation to an actual p-adic Laplacian / KK compactification**: this report treats the
   finite-dimensional symmetric-matrix ensemble as the p-adic KK mass matrix.  Connecting
   its limit law to the spectrum of a canonical p-adic Laplacian on a p-adic circle or
   Bruhat–Tits quotient is a separate direction (see other swarm members).
5. **Archimedean comparison**: the real Wigner semicircle is quoted as calibration only;
   no archimedean limit theorem is reproved here.

---

## References / background used

* J.-i. Igusa, *An Introduction to the Theory of Local Zeta Functions* (AMS/IP Studies in
  Advanced Mathematics, 2000): the integral $Z_n(s)=\int_{\operatorname{Sym}_n(\mathbb Z_p)}
  |\det X|_p^s\,dX$ is the Igusa local zeta function of the determinant on symmetric
  matrices; Theorem 3.2 is a self-contained rank-recursion derivation of its explicit form
  (we did not rely on external citation for the computation).
* Standard facts used: Newton polygon of a monic polynomial over a valued field; Smith
  normal form over a DVR; Gauss elimination over $\mathbb F_p$; counting non-degenerate
  symmetric bilinear forms over $\mathbb F_q$ (formula (3.1)); Euler's $q$-series identity
  used in (3.14); Wigner semicircle law (quoted only for comparison).
* All new computations and formulas are reproducible from `scripts/` and `results/` in this
  directory.
