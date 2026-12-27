# Finiteness versus infinitude of the negative index of the reflected spectral fractional Dirichlet covariance on $(0,1)$

**Member:** `m1` — **swarm:** `smy5fptt7` — **direction:** `d1`.

**Status.** Complete, self-contained proof of Theorem 1 below (the conclusion
answers the finiteness/infinitude question left open in Remark 4/§5 of the
archived Krein III `m3` report). The deterministic verification script
`verify.py` (saved output in `verify_output.txt`) checks all symbolic and
high-precision numerical steps and ends in `ALL CHECKS PASSED` (86/86 checks).
Archived inputs, classical tools, and new material are separated in
`sources.md`. No literature-priority claim is made.

---

## 1. Setting and main theorem

Let $A$ be the Dirichlet Laplacian on $(0,1)$, $A=-d^2/dx^2$ with domain
$H^2(0,1)\cap H^1_0(0,1)$, orthonormal eigenbasis
$\phi_n(x)=\sqrt2\,\sin(n\pi x)$, $A\phi_n=(n\pi)^2\phi_n$. For $p>0$ let
$C_p=A^{-p}$ with kernel
$$C_p(x,z)=2\sum_{n=1}^{\infty}(n\pi)^{-2p}\sin(n\pi x)\sin(n\pi z). \tag{1.1}$$
Put $I=(0,\tfrac12)$ and, for $p>\tfrac12$ (so that $C_p$ is continuous on
$[0,1]^2$), let $K_p$ be the compact self-adjoint operator on $L^2(I)$ with
kernel
$$K_p(x,y):=C_p(x,1-y),\qquad x,y\in I. \tag{1.2}$$
Let $n_-(K_p)$ (resp. $n_+(K_p)$) denote the number (possibly $\infty$) of
negative (resp. positive) eigenvalues of $K_p$, counted with multiplicity.
For a real $f\in L^2(I)$ set
$$Q_p(f):=\langle f,K_p f\rangle_{L^2(I)}. \tag{1.3}$$
The archived result (Krein III `m3`) proves that $Q_p\ge0$ for $0<p\le1$
(and is not nonnegative for $p>1$), but explicitly leaves open whether
$n_-(K_p)$ is finite or infinite for $p>1$. We settle this completely.

For integers $r\ge1$ define the closed subspace
$$V_r:=\left\{f\in L^2(I):\ M_1(f)=M_3(f)=\cdots=M_{2r-1}(f)=0\right\},
\qquad M_j(f):=\int_0^{1/2}x^j f(x)\,dx. \tag{1.4}$$
The functionals $f\mapsto M_1(f),\dots,M_{2r-1}(f)$ are linearly independent
(the odd monomials $x,x^3,\dots,x^{2r-1}$ are linearly independent in
$L^2(I)$), hence $\operatorname{codim}V_r=r$ and $V_r$ is infinite
dimensional. Set $V_0:=L^2(I)$.

### Theorem 1 (negative-index dichotomy)

Let $p>1$.

1. **(Integer powers: finite rank and exact inertia.)** If $p=j\in\mathbb N$,
   then $K_j$ has rank $j$, and
   $$n_-(K_j)=\left\lfloor\frac j2\right\rfloor,\qquad
     n_+(K_j)=\left\lceil\frac j2\right\rceil. \tag{1.5}$$
   In particular $K_1(x,y)=xy$ is positive rank one, $n_-(K_1)=0$.
2. **(Non-integer powers.)** Let $m:=\lfloor p\rfloor\ge1$ and
   $r:=\lceil m/2\rceil$. On $V_r$ the reflected form has a strict,
   $p$-independent sign:
   $$(-1)^m Q_p(f)>0\qquad\text{for every } 0\ne f\in V_r. \tag{1.6}$$
   Consequently:
   * if $m$ is odd, then $Q_p$ is negative definite on the
     infinite-dimensional space $V_r$, and
     $$n_-(K_p)=\infty; \tag{1.7}$$
   * if $m$ is even, then $V_r$ is a positive-definite subspace of
     codimension $r$, and
     $$n_-(K_p)\le r=\frac m2. \tag{1.8}$$
3. **(Exact index in two low ranges.)** For $p\in(2,3)$, $n_-(K_p)=1$.
   For every $k\ge1$ and $p\in(2k,2k+1)$,
   $$1\le n_-(K_p)\le k. \tag{1.9}$$
4. **(Complete finiteness criterion for $p>1$.)**
   $$n_-(K_p)=\infty
     \quad\Longleftrightarrow\quad
     p\notin\mathbb Z\ \text{ and }\ \lfloor p\rfloor\ \text{is odd}
     \quad\Longleftrightarrow\quad
     p\in\bigcup_{k=0}^{\infty}(2k+1,2k+2). \tag{1.10}$$
   On every even interval $(2k,2k+1)$ ($k\ge1$) and at every integer $j\ge1$
   the negative index is finite.

Thus, immediately to the right of the archived positivity threshold $p=1$,
the operator $K_p$ has infinitely many negative eigenvalues; the only
parameters $p>1$ with finite negative index are the integers and the
intervals $(2k,2k+1)$, $k\ge1$.

---

## 2. Taylor-remainder representation of $Q_p$

### Lemma 2.1 (reflected resolvent factorization)

Let $t>0$, $k=\sqrt t$, and let $G_k(x,z)$ be the kernel of $(A+t)^{-1}$.
Then for $x,y\in I=(0,\frac12)$,
$$G_k(x,1-y)=\frac{\sinh(kx)\sinh(ky)}{k\sinh k}, \tag{2.1}$$
and for every $f\in L^2(I)$,
$$R_t(f):=\int_I\int_I f(x)f(y)\,G_k(x,1-y)\,dx\,dy
 =\frac{\left(\int_0^{1/2}f(x)\sinh(\sqrt t\,x)\,dx\right)^2}
        {\sqrt t\,\sinh\sqrt t}\ \ge0. \tag{2.2}$$

**Proof.** The Dirichlet Green function of $-\partial_x^2+k^2$ is
$G_k(x,z)=\sinh(k\min(x,z))\sinh(k(1-\max(x,z)))/(k\sinh k)$. For
$x,y\in I$ one has $x<\frac12<1-y$, so $\min(x,1-y)=x$ and
$1-\max(x,1-y)=y$, giving (2.1). Integrating (2.1) against $f(x)f(y)$
gives (2.2). $\square$

### Lemma 2.2 (strict positivity of $R_t$)

Let $0\ne f\in L^2(I)$. Then $R_t(f)\ge0$ for all $t>0$ and $R_t(f)>0$
for all but at most countably many $t>0$; in particular $R_t(f)>0$ for
almost every $t>0$.

**Proof.** By (2.2), $R_t(f)=0$ iff $G(\sqrt t)=0$, where
$G(k):=\int_0^{1/2}f(x)\sinh(kx)\,dx$. For $f\in L^2(I)\subset L^1(I)$,
expanding $\sinh(kx)$ and using uniform convergence on compact
$k$-intervals gives
$G(k)=\sum_{n=0}^{\infty}\frac{k^{2n+1}}{(2n+1)!}M_{2n+1}(f)$,
so $G$ is entire. If $G$ vanished identically, then all derivatives at $0$
would vanish, so all odd moments $M_{2n+1}(f)$ would vanish. Substituting
$y=x^2$,
$$\int_0^{1/2}x^{2n+1}f(x)\,dx
 =\frac12\int_0^{1/4}f(\sqrt y)\,y^n\,dy=0\qquad(n\ge0).$$
The function $y\mapsto f(\sqrt y)$ belongs to $L^1(0,\frac14)$; since
polynomials are dense in $C[0,\frac14]$, these vanishing moments would force
$f(\sqrt y)=0$ a.e., hence $f=0$, contrary to assumption. Thus $G$ is a
nonzero entire function, so its zeros in $(0,\infty)$ are isolated; hence
$R_t(f)>0$ for all but countably many $t>0$. $\square$

### Lemma 2.3 (scalar identity)

Let $m\ge0$ be an integer and $m<p<m+1$. For every $\lambda>0$,
$$\lambda^{-p}
 =\frac{\sin(\pi p)}{\pi}\int_0^\infty t^{-p}
 \left[(\lambda+t)^{-1}-\sum_{j=0}^{m-1}(-t)^j\lambda^{-j-1}\right]dt, \tag{2.3}$$
and the bracket equals $(-t)^m/\!\left((\lambda+t)\lambda^m\right)$.

**Proof.** The finite geometric sum gives
$\sum_{j=0}^{m-1}(-t)^j\lambda^{-j-1}
 =\lambda^{-1}\frac{1-(-t/\lambda)^m}{1+t/\lambda}
 =\frac{1-(-t/\lambda)^m}{\lambda+t}$, so the bracket is
$(-t)^m/((\lambda+t)\lambda^m)$. Substituting $t=\lambda s$,
$$\int_0^\infty t^{-p}\frac{(-t)^m}{(\lambda+t)\lambda^m}\,dt
 =\lambda^{-p}(-1)^m\int_0^\infty\frac{s^{m-p}}{1+s}\,ds.$$
Since $0<m+1-p<1$, the Beta integral gives
$\int_0^\infty s^{m-p}/(1+s)\,ds=\pi/\sin(\pi(m+1-p))
 =(-1)^m\pi/\sin(\pi p)$, and (2.3) follows. $\square$

### Proposition 2.4 (operator and quadratic-form identity)

Let $p>1$, $m=\lfloor p\rfloor$, and $f\in L^2(I)$. For integer $j\ge1$ put
$Q_j(f):=\langle f,A^{-j}\theta f\rangle$, where $(\theta g)(x)=g(1-x)$ and
functions on $I$ are extended by zero to $(0,1)$. Then
$$Q_p(f)=\frac{\sin(\pi p)}{\pi}\int_0^\infty t^{-p}
\left[R_t(f)-\sum_{j=0}^{m-1}(-t)^j Q_{j+1}(f)\right]dt. \tag{2.4}$$

**Proof.** Since $\sigma(A)\subset[\pi^2,\infty)$ and
$(A+t)^{-1}-\sum_{j=0}^{m-1}(-t)^jA^{-j-1}
 =(-t)^m(A+t)^{-1}A^{-m}$ by Lemma 2.3, its operator norm is at most
$C t^m$ for $0<t\le1$ and at most $C t^{m-1}$ for $t\ge1$. Thus
$t^{-p}$ times this norm is integrable on $(0,\infty)$ because
$m<p<m+1$, and the integral in (2.3) converges in operator norm. Applying
the scalar identity in the spectral calculus of $A$, then taking
$\langle f,\cdot\,\theta f\rangle$, gives (2.4), using Lemma 2.1 for the
resolvent term. $\square$

---

## 3. Integer powers: Bernoulli kernels and anti-triangular inertia

For integers $j\ge1$ the kernel $C_j=A^{-j}$ has the closed form
$$C_j(x,z)=(-1)^{j-1}\frac{2^{2j-1}}{(2j)!}
\left[B_{2j}\!\left(\frac{|x-z|}{2}\right)
     -B_{2j}\!\left(\frac{x+z}{2}\right)\right],
\qquad 0\le x,z\le1, \tag{3.1}$$
where $B_{2j}$ is the $2j$-th Bernoulli polynomial.

**Proof of (3.1).** The absolutely and uniformly convergent expansion (1.1)
and $2\sin a\sin b=\cos(a-b)-\cos(a+b)$ give
$C_j(x,z)=\pi^{-2j}\sum_{n\ge1}[\cos(n\pi(x-z))-\cos(n\pi(x+z))]/n^{2j}$.
The classical Bernoulli Fourier series
$\sum_{n\ge1}\cos(2\pi nu)/n^{2j}
 =(-1)^{j-1}\frac{(2\pi)^{2j}}{2(2j)!}B_{2j}(u)$ for $0\le u\le1$,
applied with $u=t/2$ and using evenness in $t$, yields (3.1). $\square$

Let $K_j(x,y)=C_j(x,1-y)$ on $I\times I$, where $x<1-y$. Formula (3.1)
shows that $K_j$ is a polynomial in $(x,y)$ of total degree at most $2j$.
For fixed $y$, the right side is odd in $x$ (it is a difference
$B_{2j}(u-x/2)-B_{2j}(u+x/2)$ with $u=(1-y)/2$). Since $C_j$ is symmetric
and reflection-invariant ($C_j(1-x,1-z)=C_j(x,z)$ from (1.1), hence
$K_j(x,y)=K_j(y,x)$), $K_j$ is also odd in $y$. Therefore
$$K_j(x,y)=\sum_{\substack{a,b\ge0\\ a+b\le j-1}}c^{(j)}_{ab}\,
 x^{2a+1}y^{2b+1}. \tag{3.2}$$

### Lemma 3.1 (anti-diagonal coefficients)

For all $0\le a\le j-1$,
$$c^{(j)}_{a,\,j-1-a}
 =\frac{(-1)^{j-1}}{(2a+1)!\,(2j-2a-1)!}\ne0. \tag{3.3}$$
In particular the $j\times j$ symmetric coefficient matrix
$B_j=(c^{(j)}_{ab})_{0\le a,b\le j-1}$ has rank $j$.

**Proof.** The homogeneous part of $B_{2j}(u)$ of degree $2j$ is $u^{2j}$.
Keeping only the top-degree terms in (3.1) after $z=1-y$ gives
$$(-1)^{j-1}\frac{2^{2j-1}}{(2j)!}\cdot
\frac{(x+y)^{2j}-(x-y)^{2j}}{2^{2j}}.$$
The coefficient of $x^{2a+1}y^{2j-2a-1}$ in $(x+y)^{2j}-(x-y)^{2j}$ is
$2\binom{2j}{2a+1}$, which gives (3.3). A matrix supported on $a+b\le j-1$
with all anti-diagonal entries nonzero has determinant equal (up to sign) to
the product of its anti-diagonal entries, hence is nonsingular. $\square$

For $f\in L^2(I)$ set $v(f)=(M_1(f),\dots,M_{2j-1}(f))^T$. From (3.2),
$$Q_j(f)=\langle f,A^{-j}\theta f\rangle
       =\sum_{a,b=0}^{j-1}B_j(a,b)\,M_{2a+1}(f)M_{2b+1}(f)
       =v(f)^T B_j\,v(f). \tag{3.4}$$

### Lemma 3.2 (inertia of an anti-triangular matrix)

Let $M$ be a real symmetric $n\times n$ matrix with $M_{ab}=0$ whenever
$a+b\ge n$, and $M_{a,n-1-a}\ne0$ for all $0\le a\le n-1$. If $n$ is odd,
assume in addition that the central entry $M_{(n-1)/2,(n-1)/2}>0$. Then the
inertia of $M$ is
$$\big(n_-(M),n_+(M)\big)=\left(\left\lfloor\frac n2\right\rfloor,
                                 \left\lceil\frac n2\right\rceil\right). \tag{3.5}$$

**Proof.** Induction on $n$. For $n=1$, the single entry is positive. For
$n\ge2$, reorder the basis as $P=\{0,n-1\}$ followed by $R=\{1,\dots,n-2\}$.
Then
$M_{PP}=\begin{pmatrix}a&q\\ q&0\end{pmatrix}$ with
$a=M_{00}$, $q=M_{0,n-1}\ne0$, so $M_{PP}$ is invertible with inertia
$(1,1)$ and
$M_{PP}^{-1}=\begin{pmatrix}0&q^{-1}\\ q^{-1}&-aq^{-2}\end{pmatrix}$.
For $i\in R$, $M_{n-1,i}=0$ because $(n-1)+i\ge n$; hence the off-diagonal
block has the form
$M_{PR}=\begin{pmatrix}M_{0,i}\\0\end{pmatrix}_{i\in R}$, and direct
multiplication gives $M_{RP}M_{PP}^{-1}M_{PR}=0$. Therefore the Schur
complement of $M_{PP}$ in $M$ is the middle principal submatrix
$M_{RR}$ (on indices $1,\dots,n-2$). By the Schur-complement inertia formula,
$\operatorname{In}(M)=\operatorname{In}(M_{PP})+\operatorname{In}(M_{RR})
=(1,1)+\operatorname{In}(M_{RR})$. The submatrix $M_{RR}$ again satisfies
the hypotheses (its support is $(a-1)+(b-1)\le n-3$, i.e. $\le(n-2)-1$)
and, when $n$ is odd, retains the positive central entry. The induction
follows. $\square$

### Corollary 3.3 (integer powers)

For every integer $j\ge1$, the operator $K_j$ has rank $j$ and
$$\operatorname{In}(K_j)
 =\left(\left\lfloor\frac j2\right\rfloor,
         \left\lceil\frac j2\right\rceil\right). \tag{3.6}$$

**Proof.** By (3.3), $B_j$ satisfies the hypotheses of Lemma 3.2: it is
supported on $a+b\le j-1$ and its anti-diagonal entries are nonzero; for odd
$j$ the sign in (3.3) is $(-1)^{j-1}=+1$, so the central entry is positive.
Thus $\operatorname{In}(B_j)=(\lfloor j/2\rfloor,\lceil j/2\rceil)$. The map
$f\mapsto v(f)$ is surjective from $L^2(I)$ onto $\mathbb R^j$ (the odd
monomials $x,x^3,\dots,x^{2j-1}$ have a positive-definite Gram matrix on
$I$), and (3.4) shows that the nonzero part of the quadratic form $Q_j$ is
congruent to $B_j$. Hence $K_j$ has rank $j$ and the same inertia. $\square$

This proves Theorem 1(1).

---

## 4. Vanishing on $V_r$ and the sign theorem

### Lemma 4.1 (vanishing lemma)

Let $r\ge1$ and $f\in V_r$. Then
$$Q_j(f)=0\qquad\text{for all } j=1,2,\dots,2r. \tag{4.1}$$

**Proof.** By (3.2) and (3.4), $Q_j(f)$ is a sum of products
$M_{2a+1}(f)M_{2b+1}(f)$ with $a,b\ge0$ and $a+b\le j-1$. If $j\le2r$ and
$a+b\le j-1\le2r-1$, the two indices cannot both be $\ge r$ (otherwise
$a+b\ge2r$). Hence at least one of $a,b$ belongs to $\{0,\dots,r-1\}$, so
the corresponding moment $M_{2a+1}$ or $M_{2b+1}$ vanishes on $V_r$. $\square$

### Theorem 4.2 (sign theorem)

Let $p>1$ be non-integer, $m=\lfloor p\rfloor$, $r=\lceil m/2\rceil$. Then
for every $f\in V_r$,
$$Q_p(f)=\frac{\sin(\pi p)}{\pi}\int_0^\infty t^{-p}R_t(f)\,dt. \tag{4.2}$$
In particular, for every $0\ne f\in V_r$,
$$(-1)^m Q_p(f)>0. \tag{4.3}$$

**Proof.** Since $m\le2r$, Lemma 4.1 gives
$Q_j(f)=0$ for $j=1,\dots,m$; insert this in Proposition 2.4 to get (4.2).
By Lemma 2.2, $R_t(f)\ge0$ and is positive for a.e. $t>0$ whenever $f\ne0$.
The integrand $t^{-p}R_t(f)$ is integrable: near $0$, the Taylor expansion
$R_t(f)=\sum_{j\ge1}(-t)^{j-1}Q_j(f)$ and Lemma 4.1 show that the expansion
begins at $t^m$ or higher, so $t^{-p}R_t(f)=O(t^{m-p})$ with $m-p>-1$; at
$\infty$, $R_t(f)=O(t^{-1})$ and $p>1$. Hence the integral in (4.2) is a
finite integral of a nonnegative function which is positive a.e., so it is
strictly positive. Finally
$\sin(\pi p)=(-1)^m\sin(\pi(p-m))$ has sign $(-1)^m$. $\square$

### Proof of Theorem 1(2)–(4)

Let $m=\lfloor p\rfloor$, $r=\lceil m/2\rceil$, $p\notin\mathbb Z$.

*If $m$ is odd:* By (4.3), $Q_p(f)<0$ for every nonzero $f\in V_r$. Since
$V_r$ is infinite dimensional, $n_-(K_p)=\infty$. Indeed, if
$n_-(K_p)=N<\infty$, the orthogonal complement of the negative eigenspace
of $K_p$ is a subspace $E$ of codimension $N$ on which $Q_p\ge0$; but
$V_r\cap E$ has dimension at least $\dim V_r-N=\infty$, so it contains
$0\ne f$ with both $Q_p(f)<0$ and $Q_p(f)\ge0$, a contradiction. Thus
(1.7) holds.

*If $m$ is even:* By (4.3), $Q_p(f)>0$ for every nonzero $f\in V_r$. Let
$E_-$ be the negative spectral subspace of $K_p$. Then
$E_-\cap V_r=\{0\}$, so $\dim E_-\le\operatorname{codim}V_r=r$; hence
$n_-(K_p)\le r$, proving (1.8).

*Exact index for $p\in(2,3)$ and lower bound (1.9):* For $p\in(2,3)$ one has
$m=2$, $r=1$, so (1.8) gives $n_-(K_p)\le1$. For the reverse inequality,
use the archived witness $g(x)=2\sin(3\pi x)$ on $I$. Its sine coefficients
are $c_3(g)=\tfrac12$, $c_n(g)=0$ for odd $n\ne3$, and
$c_{2k}(g)=\frac{4k(-1)^{k+1}}{\pi(9-4k^2)}$ ($k\ge1$), whence
$$Q_p(g)=\frac{1}{2(3\pi)^{2p}}
 -\frac{32}{\pi^2(2\pi)^{2p}}\sum_{k=1}^{\infty}\frac{k^{2-2p}}{(4k^2-9)^2}
 \le\frac{1}{2(3\pi)^{2p}}-\frac{32}{25\pi^2(2\pi)^{2p}}. \tag{4.4}$$
The right side is strictly negative for every $p\ge2$: it is equivalent
to $\frac{64}{25\pi^2}(3/2)^{2p}>1$, and at $p=2$ this lower bound is
$\frac{64}{25\pi^2}\cdot\frac{81}{16}=\frac{324}{25\pi^2}>\frac{324}{250}>1$
using $\pi^2<10$. Thus
$Q_p(g)<0$ for every $p\ge2$, which gives $n_-(K_p)\ge1$. Together with
$n_-(K_p)\le1$, this proves $n_-(K_p)=1$ for $p\in(2,3)$; and it gives
the lower bound $n_-(K_p)\ge1$ for all $p\in(2k,2k+1)$, $k\ge1$.

Combining integer powers (Corollary 3.3) with the two parity cases for
non-integers yields the equivalence (1.10) and completes the proof of
Theorem 1. $\square$

---

## 5. Sharpness, endpoints, scope and limitations

1. **Sharp threshold structure.** The finiteness/infinitude set is exactly
   the union of the open intervals $(2k+1,2k+2)$, $k\ge0$; the integers
   $j$ have finite rank $j$ and exact index $\lfloor j/2\rfloor$; the
   intervals $(2k,2k+1)$ have finite index between $1$ and $k$ (exactly $1$
   on $(2,3)$). Together with the archived positivity result ($Q_p\ge0$ for
   $0<p\le1$), this gives the complete picture for all $p>1$ and shows that
   $p=1$ is an isolated positivity point immediately followed by infinite
   negative index.
2. **Explicit obstructions and positive subspaces.** On every odd interval
   $(2k+1,2k+2)$ the infinite-dimensional space $V_{k+1}$ consists
   entirely of strict negative directions by (4.3): every nonzero
   $f\in V_{k+1}$ satisfies $Q_p(f)<0$. On every even interval
   $(2k,2k+1)$ the codimension-$k$ space $V_k$ consists entirely of strict
   positive directions. Thus the bounds are witnessed by explicit closed
   subspaces, not just compactness arguments.
3. **What is not claimed.** We do not determine the exact value of
   $n_-(K_p)$ on $(2k,2k+1)$ for $k\ge2$ (only $1\le n_-(K_p)\le k$, with
   equality $k=1$); nor the decay rate of the negative eigenvalues; nor the
   case $p\le0$; nor higher-dimensional, non-Dirichlet, or non-midpoint
   reflection analogues. We do not claim any statement about the negative
   eigenvalues of the full Dirichlet covariance $C_p$ itself, only about the
   reflected compression $K_p=C_p(\cdot,1-\cdot)$ on $I$. No
   literature-priority claim is made.

---

## 6. Deterministic verification

`verify.py` checks deterministically (sympy exact and mpmath 60-digit):

1. the scalar Taylor-remainder Beta identity (Lemma 2.3);
2. the reflected resolvent factorization (Lemma 2.1);
3. the Bernoulli–Fourier closed form (3.1), the monomial support (3.2), and
   the anti-diagonal formula (3.3) for $j\le5$ symbolically and $j\le7$ for
   inertia;
4. the exact inertia $(\lfloor j/2\rfloor,\lceil j/2\rceil)$ of $K_j$ for
   $j=1,\dots,7$;
5. the vanishing lemma on $V_r$ symbolically for $j\le7$ and $r\le4$;
6. the operator identity (4.2) numerically on $V_r$ at $p=1.3,3.3,4.3$;
7. strict definiteness on $V_r$ for $p=1.3,2.3,3.3,4.3,5.3$ using bases of
   $V_r\cap\{\text{polynomials}\}$;
8. the explicit witnesses $f_0=x-\frac13$ and $g=2\sin(3\pi x)$ with
   negative values, and the one-term bound (4.4);
9. endpoint sanity checks at $p=1$ and $p=0.8$.

Its output ends with `86/86 checks passed` and `ALL CHECKS PASSED`.
