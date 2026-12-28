# Number-field additive adelic Laplacians: product-formula obstruction, unit-lattice properness, and super-polynomial KK towers

*Swarm `smxvgr9e1`, member `m1`, direction `d3`. All paths below are relative to
`.ultramath/smxvgr9e1/m1/`.*

## 0. Summary

Let $K$ be a number field of degree $n=[K:\mathbf Q]$, with $r_1$ real places and
$r_2$ complex conjugate pairs; put $s=r_1+r_2$. Normalize the absolute values
$|\cdot|_v$ so that the product formula holds:
\[
  \prod_v |a|_v=1\qquad(a\in K^\times).
\]
For place weights $c=(c_v)$ with $c_v>0$, define the renormalized additive
symbol
\[
  E_c(a):=\sum_v c_v\bigl(|a|_v^2-1\bigr)\quad(a\in K^\times),\qquad
  E_c(0):=0,
\]
the sum being finite because $|a|_v=1$ for almost all finite $v$. In the
canonical case $c_v\equiv1$ we write $E_K:=E_1$. This is the global
Vladimirov-type quadratic symbol on the additive adele class quotient
$C_K^{\rm add}:=\mathbf A_K/K$.

We prove the following strict statements.

1. **Product-formula obstruction (Theorem 1).** Every translation-invariant
   operator on $L^2(\mathbf A_K/K)$ whose symbol depends only on the adelic
   modulus $|a|_{\mathbf A_K}:=\prod_v|a|_v$ is scalar on the infinite-dimensional
   complement of the trivial character. Hence it never has compact resolvent.
2. **Canonical Laplacian (Theorems 2--4).** $E_K(a)\ge0$, with zero set
   $\{0\}\cup\mu(K)$; hence the kernel of $\Delta_{E_K}$ has dimension
   $1+w_K$, where $w_K=\#\mu(K)$. The function $E_K$ is proper on the discrete
   set $K$. Consequently $\Delta_{E_K}$ has compact resolvent, discrete
   spectrum $\{E_K(a):a\in K\}$ with finite multiplicities, and its heat
   operator is trace class for every $t>0$:
   \[
     \Theta_K(t):=\operatorname{Tr}e^{-t\Delta_{E_K}}
       =\sum_{a\in K}e^{-tE_K(a)}<\infty.
   \]
   This includes a unit-lattice estimate and an Euler-product convergence
   proof, so it does not rely on properness alone.
3. **Super-polynomial counting and total zeta divergence (Theorem 5).** For
   every number field $K$ of degree $n$,
   \[
     N_K^+(T):=\#\{a\in K:0<E_K(a)\le T\}
       \ge \exp\!\bigl(c_K\,T^{1/(2n+1)}\bigr)
   \]
   for all sufficiently large $T$, with a finite-$T$ lower bound
   \[
     N_K(T):=\#\{a\in K:E_K(a)\le T\}
       \ge \Bigl\lfloor\Bigl(\frac{T}{2n}\Bigr)^{1/4}\Bigr\rfloor
          \prod_{q\le P_T}q,\qquad
       P_T=\Bigl\lfloor\Bigl(\frac{T}{8n}\Bigr)^{1/(2n+1)}\Bigr\rfloor .
   \]
   Thus
   \[
     \zeta_{E_K}(s):=\sum_{\substack{a\in K\\E_K(a)>0}}E_K(a)^{-s}
   \]
   diverges absolutely for **every** $s\in\mathbf C$, and as $t\to0^+$
   \[
     \Theta_K(t)\ge \exp\!\bigl(c'_K\,t^{-1/(2n)}\bigr)
   \]
   for small $t>0$. In particular the heat trace blows up faster than every
   negative power of $t$, and no Mellin continuation exists.
4. **Weighted symbols (Theorem 6).** If $0<m\le c_{\mathfrak p}\le M<2m$
   for all finite places and $0<\inf_{\infty}c_v\le\sup_{\infty}c_v<\infty$,
   then $E_c$ is bounded below and proper, so $\Delta_c$ has compact
   resolvent. Conversely, if
   \[
     A_c(q):=\sum_{\mathfrak p\mid q}c_{\mathfrak p}
       \bigl(N\mathfrak p^{\,2e_{\mathfrak p}}-1\bigr)
   \]
   fails to tend to $+\infty$ as the rational prime $q\to\infty$, then
   $E_c(1/q)$ stays bounded along an infinite sequence, so $\Delta_c$ has no
   compact resolvent. This gives an explicit sharp necessary condition and
   examples such as $c_p=p^{-2}$ on $\mathbf Q$.
5. **Certified examples (Section 6).** For $K=\mathbf Q(i)$ we enumerate all
   reduced fractional ideals with $E_K\le10$: the spectrum starts
   \[
     E=0\ (\text{multiplicity }5),\quad 9/4\ (8),\quad 729/100\ (8),
   \]
   with no other values $\le10$; and we prove rigorous heat-trace intervals,
   e.g.
   \[
     \Theta_{\mathbf Q(i)}(5)\in
     [5.0001040583812337242,\ 5.0001040592344335928].
   \]
   Exact values in $\mathbf Q(\sqrt2)$ and $\mathbf Q(\sqrt{26})$ illustrate
   the unit-lattice and finite-place terms.

All scripts and saved outputs are `qi_laplacian.py`, `qi_laplacian.out`,
`quadratic_checks.py`, `quadratic_checks.out`.

---

## 1. Additive adelic setting

Let $\mathbf A_K$ be the adele ring. It is a standard theorem that $K$ embeds
discretely and cocompactly in $\mathbf A_K$, so $C_K^{\rm add}:=\mathbf A_K/K$
is compact. Fix a nontrivial additive character $\psi_{\mathbf Q}$ of
$\mathbf A_{\mathbf Q}/\mathbf Q$ and put
\[
  \psi_K(x):=\psi_{\mathbf Q}\bigl(\operatorname{Tr}_{K/\mathbf Q}(x)\bigr).
\]
Then $x\mapsto\psi_K(x)$ is trivial on $K$; by Pontryagin duality the dual
group of $\mathbf A_K/K$ is $K$ with pairing
\[
  \chi_a(x):=\psi_K(ax)\qquad(a\in K).
\]
With Haar measure normalized arbitrarily, Fourier transform identifies
$L^2(\mathbf A_K/K)$ unitarily with $\ell^2(K)$.

A translation-invariant self-adjoint operator diagonal in the character basis
is given by a real symbol $\lambda:K\to\mathbf R$:
\[
  \Delta_\lambda\chi_a=\lambda(a)\chi_a,\qquad
  D(\Delta_\lambda)=\Bigl\{\sum_a c_a\chi_a:
     \sum_a(1+|\lambda(a)|^2)|c_a|^2<\infty\Bigr\}.
\]
For a discrete dual $K$, $\Delta_\lambda$ has compact resolvent exactly when
$\lambda$ is **proper**, i.e. $\{a\in K:|\lambda(a)|\le T\}$ is finite for
every $T$. Equivalently, if $\lambda$ is bounded below, its sublevel sets
$\{a:\lambda(a)\le T\}$ are finite.

The normalized absolute values are:
* if $v$ is real, $|x|_v=|\sigma_v(x)|$;
* if $v$ is complex, $|x|_v=|\sigma_v(x)|^2$;
* if $v$ corresponds to a prime ideal $\mathfrak p$,
  $|x|_{\mathfrak p}=N\mathfrak p^{-v_{\mathfrak p}(x)}$.

Then $\prod_{v\mid\infty}|x|_v=|N_{K/\mathbf Q}(x)|$ and
$\prod_{\mathfrak p<\infty}|x|_{\mathfrak p}=|N_{K/\mathbf Q}(x)|^{-1}$.

---

## 2. Product-formula obstruction

**Theorem 1.** *Suppose $\lambda(a)=F\bigl(\prod_v|a|_v\bigr)$ for a function
$F:[0,\infty)\to\mathbf R$. Then $\lambda(a)=F(1)$ for every $a\in K^\times$,
and $\lambda(0)=F(0)$. Hence on the infinite-dimensional space
$\overline{\operatorname{span}}\{\chi_a:a\ne0\}$, $\Delta_\lambda$ is the
scalar $F(1)$. It has compact resolvent if and only if the space is
finite-dimensional (never for a number field); in particular no function of
the adelic modulus alone gives a proper symbol on $K$.*

*Proof.* The product formula gives $\prod_v|a|_v=1$ for $a\in K^\times$, and
the product is $0$ at $a=0$. The characters $\{\chi_a:a\in K\}$ are
orthonormal, so the subspace $\{\chi_a:a\ne0\}$ is infinite-dimensional.
A scalar multiple of the identity on an infinite-dimensional space is not
compact. $\square$

Notice that $E_c$ is not a function of the product: it uses the *sum* of the
renormalized local squares. The subtraction of $1$ at each place is what
makes the sum finite and permits a nonconstant proper symbol.

---

## 3. The canonical equal-weight Laplacian

### 3.1 Positivity and kernel

**Theorem 2.** *For $a\in K^\times$, let $S(a)=\{v:|a|_v\ne1\}$; this is a
finite nonempty set unless $a$ has all local absolute values $1$. Then*
\[
  E_K(a)=\sum_{v\in S(a)}\bigl(|a|_v^2-1\bigr)\ge0,
\]
*with equality if and only if $a\in\mu(K)$, the group of roots of unity in
$K$. Together with $E_K(0)=0$, the zero set is $\{0\}\cup\mu(K)$, and the
kernel of $\Delta_{E_K}$ has dimension $1+w_K$.*

*Proof.* By the product formula $\prod_{v\in S(a)}|a|_v=1$. AM--GM over the
finite set $S(a)$ gives
\[
  \frac1{|S(a)|}\sum_{v\in S(a)}|a|_v^2
    \ge \Bigl(\prod_{v\in S(a)}|a|_v^2\Bigr)^{1/|S(a)|}=1.
\]
Equality holds iff $|a|_v=1$ for every $v\in S(a)$, i.e. for every place $v$.
At finite places this means $v_{\mathfrak p}(a)=0$ for all
$\mathfrak p$, so $(a)=O_K$ and $a\in O_K^\times$. At all archimedean
places every conjugate has modulus $1$. By Kronecker's theorem $a$ is a root
of unity. The converse is immediate. $\square$

For $K=\mathbf Q(i)$ one has $w_K=4$, so the kernel dimension is $5$; for real
quadratic fields $w_K=2$, so it is $3$ (the nontrivial real units do **not**
belong to the kernel, since their archimedean absolute values are not $1$).

### 3.2 Properness

**Theorem 3 (properness).** *For every $T\in\mathbf R$ the set
$\{a\in K:E_K(a)\le T\}$ is finite.*

*Proof.* Let $a\in K^\times$, and write its principal fractional ideal uniquely
as
\[
  (a)=\mathfrak a\,\mathfrak b^{-1}
\]
with integral ideals $\mathfrak a,\mathfrak b$ coprime. Put
$A=N\mathfrak a$, $B=N\mathfrak b$, and
\[
  x:=|N_{K/\mathbf Q}(a)|=\frac{A}{B}>0.
\]
At a finite prime $\mathfrak p^e\parallel\mathfrak b$ we have
$|a|_{\mathfrak p}=N\mathfrak p^e$, so
\[
  |a|_{\mathfrak p}^2-1=N\mathfrak p^{2e}-1\ge 2\log_2(N\mathfrak p^e).
\]
(The elementary inequality $y^2-1\ge2\log_2 y$ for $y\ge2$ holds by
differentiation; at $y=2$ it is $3\ge2$.) Summing over distinct primes
dividing $\mathfrak b$,
\[
  \sum_{\mathfrak p\mid\mathfrak b}\bigl(|a|_{\mathfrak p}^2-1\bigr)
    \ge 2\log_2 B.
\]
At a prime $\mathfrak p^e\parallel\mathfrak a$ we have
$|a|_{\mathfrak p}^2-1=N\mathfrak p^{-2e}-1\in(-1,0)$, so summing over
distinct primes (there are at most $\omega(\mathfrak a)$ of them)
\[
  \sum_{\mathfrak p\mid\mathfrak a}\bigl(|a|_{\mathfrak p}^2-1\bigr)
    \ge-\omega(\mathfrak a)\ge-\log_2 A,
\]
because $A\ge2^{\omega(\mathfrak a)}$.

At the $s=r_1+r_2$ archimedean places put $x_v=|a|_v>0$. Then
\[
  \prod_{v\mid\infty}x_v=x.
\]
AM--GM gives $\sum_{v\mid\infty}x_v^2\ge s\,x^{2/s}$, so the archimedean
part is at least $s(x^{2/s}-1)$. Combining,
\[
  E_K(a)\ge s\bigl(x^{2/s}-1\bigr)+2\log_2 B-\log_2 A.
\]
Since $A=xB$, this is
\[
  E_K(a)\ge s\bigl(x^{2/s}-1\bigr)+\log_2 B-\log_2 x. \tag{3.1}
\]
Put $y=x^{1/s}>0$. Then
\[
  E_K(a)\ge s\bigl(y^2-1-\log_2 y\bigr).
\]
The function $f(y)=y^2-1-\log_2 y$ tends to $+\infty$ as $y\to0^+$ or
$y\to+\infty$. Hence $E_K(a)\le T$ implies that $y$ lies in a fixed compact
interval $[y_-(T),y_+(T)]\subset(0,\infty)$. From (3.1),
\[
  \log_2 B\le T-s(y^2-1)+s\log_2 y,
\]
so $B$ is bounded as well, and $A=xB$ is bounded. There are only finitely
many integral ideals with bounded norm.

For each of the finitely many possible principal fractional ideals
$(a)=\mathfrak a\mathfrak b^{-1}$, choose one generator $\alpha$. Every other
generator has the form $a=\alpha u$ with $u\in O_K^\times$. The finite-place
contribution is unchanged by $u$. If $E_K(\alpha u)\le T$, then
\[
  \sum_{v\mid\infty}|\alpha|_v^2|u|_v^2\le T+C_\alpha+s=:C'
\]
for a constant $C'$ depending only on $\alpha,T$. Since
$\prod_{v\mid\infty}|u|_v=1$, this bounds both $|u|_v$ above and below:
\[
  |u|_v^2\le\frac{C'}{|\alpha|_v^2},\qquad
  |u|_v^2=\frac{1}{\prod_{w\ne v}|u|_w^2}
   \ge \prod_{w\ne v}\frac{|\alpha|_w^2}{C'}.
\]
Thus the log-vector $(\log|u|_v)_{v\mid\infty}$ lies in a bounded box in the
hyperplane $\sum_v\log|u|_v=0$. By Dirichlet's unit theorem this log-image is
a discrete lattice (of rank $s-1$; trivial kernel except roots of unity), so
only finitely many units lie in the box. This proves finiteness. $\square$

### 3.3 Compact resolvent and heat trace for every $t>0$

Compactness of the resolvent follows from properness of $E_K$; the spectrum is
the discrete set $\{E_K(a):a\in K\}$ with multiplicities
$m_\lambda=\#\{a:E_K(a)=\lambda\}$. The only point requiring care is
trace-class convergence for **all** $t>0$: properness alone (i.e.
$\lambda_j\to\infty$) does not imply $\sum e^{-t\lambda_j}<\infty$. We supply
the missing estimate.

**Lemma 3.1 (unit-lattice sum).** *Let $v$ run over the $s$ archimedean
places. For $\alpha\in K^\times$ put $w_v=|\alpha|_v$ and
$x=\prod_v w_v=|N_{K/\mathbf Q}(\alpha)|$. For every $t>0$ there is
$C_{K,t}>0$ such that*
\[
  \sum_{u\in O_K^\times}
     \exp\Bigl(-t\sum_{v\mid\infty}w_v^2|u|_v^2\Bigr)
   \le C_{K,t}\Bigl(1+\sum_{v\mid\infty}|\log w_v|+|\log x|\Bigr)^{s-1}
      \exp\Bigl(-\frac t2\,s\,x^{2/s}\Bigr).
  \tag{3.2}
\]
*Moreover, multiplying $\alpha$ by a unit changes neither side's left-hand
side, and one may choose the generator so that
$\sum_v|\log w_v|\le C_K+|\log x|$; then (3.2) depends on $x$ only.*

*Proof.* Put $y_v=|u|_v$ and $z_v=w_vy_v$. Then $\prod_v z_v=x$ and
\[
  Q_\alpha(u):=\sum_v w_v^2y_v^2=\sum_v z_v^2\ge s x^{2/s}
\]
by AM--GM. For $B\ge s x^{2/s}$ let $N_\alpha(B)=\#\{u\in O_K^\times:
Q_\alpha(u)\le B\}$ (counted modulo finite roots of unity, which only changes
the constant by $w_K$). If $Q_\alpha(u)\le B$, then $z_v^2\le B$ and, using
$\prod_v z_v^2=x^2$,
\[
  z_v^2=\frac{x^2}{\prod_{w\ne v}z_w^2}\ge\frac{x^2}{B^{s-1}}.
\]
Hence
\[
  |\log y_v|\le |\log w_v|+\frac{s}{2}\log B+|\log x|.
\]
The log-vector $(\log y_v)$ lies in the discrete unit lattice inside the
hyperplane $\sum_v\log y_v=0$. The number of lattice points in a box of side
length $O(\log B+\sum_v|\log w_v|+|\log x|)$ is
\[
  N_\alpha(B)\le C_K\Bigl(1+\log B+\sum_v|\log w_v|+|\log x|\Bigr)^{s-1}.
\]
Using the layer-cake identity for a discrete nonnegative spectrum,
\[
  \sum_{u\in O_K^\times}e^{-tQ_\alpha(u)}
    =t\int_{s x^{2/s}}^\infty e^{-tB}N_\alpha(B)\,dB.
\]
Bounding $e^{-tB}\le e^{-t s x^{2/s}/2}e^{-tB/2}$ and integrating the
resulting polynomial in $\log B$ gives (3.2). Finally, write
$\log w=(\log x/s)(1,\dots,1)+h$ with $h$ in the hyperplane. Modulo the unit
lattice $L$ we may choose $h$ in a fixed bounded fundamental domain, so
$\sum_v|\log w_v|\le C_K+|\log x|$; replacing $\alpha$ by a unit merely
permutes the sum over $O_K^\times$. $\square$

**Theorem 4 (trace class).** *For every number field $K$ and every $t>0$,
$\Theta_K(t)=\sum_{a\in K}e^{-tE_K(a)}<\infty$. The function $\Theta_K$ is
real analytic on $(0,\infty)$, and
$\lim_{t\to+\infty}\Theta_K(t)=1+w_K$.*

*Proof.* The zero element contributes $1$. Let $I=(a)$ run over nonzero
principal fractional ideals; write $I=\mathfrak a\mathfrak b^{-1}$ with
coprime integral ideals, and drop the coprimality condition for an upper bound.
Write $x=N\mathfrak a/N\mathfrak b$. Choose a reduced generator $\alpha$ of
$I$ as in Lemma 3.1. Every element with ideal $I$ is $\alpha u$,
$u\in O_K^\times$. Since
\[
  E_K(\alpha u)=\sum_{v\mid\infty}|\alpha|_v^2|u|_v^2
       -s+A(\mathfrak b)+B(\mathfrak a),
\]
where $A(\mathfrak b)=\sum_{\mathfrak p^e\parallel\mathfrak b}
(N\mathfrak p^{2e}-1)\ge0$ and
$B(\mathfrak a)=\sum_{\mathfrak p^e\parallel\mathfrak a}
(N\mathfrak p^{-2e}-1)\ge-\omega(\mathfrak a)\ge-\log_2N\mathfrak a$,
we have $e^{-tB(\mathfrak a)}\le(N\mathfrak a)^{t/\ln2}$. By (3.2),
\[
  \sum_{a:(a)=I}e^{-tE_K(a)}
  \le C_{K,t}e^{ts}(1+|\log x|)^{s-1}
       \exp\Bigl(-\frac t2s x^{2/s}\Bigr)
       (N\mathfrak a)^{t/\ln2}
       e^{-tA(\mathfrak b)}. \tag{3.3}
\]
Let $\eta_K(m)$ be the number of integral ideals of norm $m$. Minkowski's
bound gives the crude estimate $\eta_K(m)\le C_Km^n$ (more generally
$C_Km^\theta$ for some $\theta$ depending only on $K$). Summing (3.3) over
all integral ideals $\mathfrak a,\mathfrak b$ (which overcounts principal
pairs), put $m=N\mathfrak b$, $N\mathfrak a=my$. Summing over numerator
ideals and replacing the sum in $y$ by an integral gives, for fixed $m$,
\[
  \sum_{\mathfrak a}(\ldots)
   \le C_{K,t}\,
     m^{\,2\theta+t/\ln2+1}
\]
with a different constant; the integral converges because
$\exp(-\frac t2s y^{2/s})$ decays faster than every power as $y\to\infty$ and
$y^{\theta+t/\ln2}$ is integrable at $0$. It remains to bound
\[
  \sum_{\mathfrak b} (N\mathfrak b)^{C(t)}e^{-tA(\mathfrak b)}
  =\prod_{\mathfrak p}\Bigl(1+\sum_{e\ge1}
      N\mathfrak p^{eC(t)}e^{-t(N\mathfrak p^{2e}-1)}\Bigr),
  \tag{3.4}
\]
where $C(t)=2\theta+t/\ln2+1$. The logarithm of the local factor is
$\le\sum_{e\ge1}N\mathfrak p^{eC(t)}e^{-t(N\mathfrak p^{2e}-1)}$. For
$N\mathfrak p$ large the $e=1$ term is $O(N\mathfrak p^{C(t)}e^{-tN\mathfrak p^2})$,
and $e\ge2$ is even smaller; summing over prime ideals (using
$\#\{\mathfrak p:N\mathfrak p\le B\}=O_K(B^\theta)$) gives a convergent
series. Hence the Euler product (3.4) converges for every $t>0$, proving
$\Theta_K(t)<\infty$. Uniform absolute convergence on compact subsets of
$t\in(0,\infty)$ gives real analyticity. As $t\to\infty$, the zero modes
contribute $1+w_K$ and all positive terms tend to $0$ by dominated
convergence. $\square$

---

## 4. Counting lower bound, zeta divergence and heat-trace blow-up

The key point is that the additive renormalization makes the counting
function grow faster than every power, despite properness.

### 4.1 Rational modes

Let $a,b\in\mathbf Z_{\ge1}$, $(a,b)=1$, and let $x=a/b\in\mathbf Q\subset K$.
For a rational prime $q$, write
\[
  qO_K=\prod_{\mathfrak p\mid q}\mathfrak p^{e_{\mathfrak p}},
  \qquad N\mathfrak p=q^{f_{\mathfrak p}},\qquad
  \sum_{\mathfrak p\mid q}e_{\mathfrak p}f_{\mathfrak p}=n.
\]
If $q\mid b$ with $v_q(b)\ge1$ and $q\nmid a$, then
$|a/b|_{\mathfrak p}=q^{v_q(b)e_{\mathfrak p}f_{\mathfrak p}}$, and if
$q\mid a$ then $|a/b|_{\mathfrak p}
=q^{-v_q(a)e_{\mathfrak p}f_{\mathfrak p}}$. At infinities
$|a/b|_v=x$ at real places and $|a/b|_v=x^2$ at complex places. Therefore
\[
  E_K(a/b)=r_1(x^2-1)+r_2(x^4-1)+A_K(b)+B_K(a), \tag{4.1}
\]
where
\[
  A_K(b)=\sum_{q\mid b}\ \sum_{\mathfrak p\mid q}
     \bigl(q^{2v_q(b)e_{\mathfrak p}f_{\mathfrak p}}-1\bigr)\ge0,
\]
\[
  B_K(a)=\sum_{q\mid a}\ \sum_{\mathfrak p\mid q}
     \bigl(q^{-2v_q(a)e_{\mathfrak p}f_{\mathfrak p}}-1\bigr).
\]
For every $q$, the number of $\mathfrak p\mid q$ is at most $n$, so
\[
  B_K(a)\ge -n\,\omega(a)\ge -n\log_2a. \tag{4.2}
\]
If $b$ is squarefree with prime factors $q\le P$, then
$v_q(b)=1$ and $e_{\mathfrak p}f_{\mathfrak p}\le n$, so
\[
  A_K(b)\le n\sum_{q\mid b}q^{2n}
   \le n\sum_{q\le P}q^{2n}
   \le n\,P^{2n+1}. \tag{4.3}
\]

### 4.2 Super-polynomial counting

**Theorem 5 (counting).** *For $T\ge16n$ put*
\[
  P_T:=\Bigl\lfloor\Bigl(\frac{T}{8n}\Bigr)^{1/(2n+1)}\Bigr\rfloor,\qquad
  X_T:=\Bigl(\frac{T}{2n}\Bigr)^{1/4}.
\]
*Then*
\[
  N_K(T):=\#\{a\in K:E_K(a)\le T\}
   \ge \lfloor X_T\rfloor\prod_{q\le P_T}q. \tag{4.4}
\]
*Consequently, for a constant $c_K>0$ depending only on $K$,*
\[
  N_K^+(T)\ge\exp\bigl(c_KT^{1/(2n+1)}\bigr)\qquad(T\gg_K1). \tag{4.5}
\]

*Proof.* Let $\mathcal B_P$ be the set of squarefree positive integers all of
whose prime factors are at most $P=P_T$. For $b\in\mathcal B_P$ and
$a\le bX_T$ with $(a,b)=1$, formula (4.1), $B_K(a)\le0$, (4.3) and
$X_T\ge1$ give
\[
  E_K(a/b)\le r_1X_T^2+r_2X_T^4+A_K(b)
   \le sX_T^4+\frac T8\le n\frac{T}{2n}+\frac T8\le T
\]
for $T\ge16n$ (in fact $s\le n$). For fixed $b$, the interval $(0,b]$ contains
exactly $\varphi(b)$ integers coprime to $b$; repeating $\lfloor X_T\rfloor$
times gives at least $\lfloor X_T\rfloor\varphi(b)$ admissible numerators $a$.
Summing over $b\in\mathcal B_P$,
\[
  \sum_{b\in\mathcal B_P}\varphi(b)
   =\prod_{q\le P}\bigl(1+\varphi(q)\bigr)=\prod_{q\le P}q.
\]
This proves (4.4). Subtracting the finite zero-mode contribution $1+w_K$
(in particular the rational mode $a/b=1$) gives (4.5) once we use the
elementary Chebyshev bound $\theta(P)=\sum_{q\le P}\log q\ge c_0P$ for
$P\ge2$ (with an absolute $c_0>0$). Since $P_T\asymp_K T^{1/(2n+1)}$, (4.4)
implies (4.5). $\square$

*Remark.* The exponent $1/(2n+1)$ is not claimed to be optimal. It comes from
using the crude bound $N\mathfrak p\le q^n$ and summing over all rational
primes. Restricting to completely split primes (Chebotarev) would improve the
exponent to $1/3$ uniformly in $n$, at the cost of importing Chebotarev; the
elementary bound above suffices for the total divergence theorem.

### 4.3 Divergence of the spectral zeta and heat-trace blow-up

**Corollary 4.1.** *For every $s\in\mathbf C$, the series
$\zeta_{E_K}(s)=\sum_{E_K(a)>0}E_K(a)^{-s}$ diverges absolutely.*

*Proof.* Let $\sigma=\Re s$. If $\sigma>0$, then for $T>0$
\[
  \sum_{0<E_K(a)\le T}E_K(a)^{-\sigma}
   \ge N_K^+(T)T^{-\sigma}\ge
   \exp\bigl(c_KT^{1/(2n+1)}\bigr)T^{-\sigma}\longrightarrow\infty.
\]
If $\sigma\le0$, properness gives a positive minimum
$\delta_K:=\min\{E_K(a):E_K(a)>0\}>0$, so
$|E_K(a)^{-s}|=E_K(a)^{-\sigma}\ge\min(1,\delta_K^{|\sigma|})>0$
for all nonzero modes; the terms do not tend to zero. $\square$

**Corollary 4.2.** *As $t\to0^+$, there is $c'_K>0$ such that*
\[
  \Theta_K(t)\ge\exp\bigl(c'_K t^{-1/(2n)}\bigr) \qquad(0<t\ll_K1). \tag{4.6}
\]
*In particular $\Theta_K(t)$ grows faster than every $t^{-M}$, and the Mellin
integral $\int_0^\infty t^{s-1}(\Theta_K(t)-1-w_K)\,dt$ diverges at $0$ for
every $s\in\mathbf C$.*

*Proof.* For any $T>0$,
\[
  \Theta_K(t)\ge e^{-tT}N_K^+(T)
   \ge e^{-tT}\bigl(\exp(c_KT^{1/(2n+1)})-1\bigr).
\]
Let $\alpha=1/(2n+1)$ and take
$T=A\,t^{-1/(1-\alpha)}=A\,t^{-(2n+1)/(2n)}$ with $A>0$ small. Then the
exponent is
\[
  c_KA^\alpha t^{-\alpha/(1-\alpha)}-A t^{-\alpha/(1-\alpha)}
  =\bigl(c_KA^\alpha-A\bigr)t^{-1/(2n)}.
\]
Choose $A$ so that $c_KA^\alpha>A$; this gives (4.6). The Mellin divergence
follows because $\Theta_K(t)-1-w_K\ge0$ and is at least a positive constant
times $\exp(c''t^{-1/(2n)})$ for small $t$, whose integral against
$t^{-\sigma}$ diverges for every real $\sigma$. $\square$

---

## 5. Weighted symbols: compact versus noncompact resolvent

Let $c=(c_v)$ with $c_v>0$ for all places, and recall
\[
  E_c(a)=\sum_v c_v\bigl(|a|_v^2-1\bigr)\quad(a\ne0),\qquad E_c(0)=0.
\]
For $a\in K^\times$ write again $(a)=\mathfrak a\mathfrak b^{-1}$ with
$A=N\mathfrak a$, $B=N\mathfrak b$, $x=A/B$, and put
$m_\infty=\min_{v\mid\infty}c_v$,
$C_\infty=\sum_{v\mid\infty}c_v$. The finite denominator/numerator estimates
become
\[
  \sum_{\mathfrak p\mid\mathfrak b}c_{\mathfrak p}
     (N\mathfrak p^{2e}-1)\ge 2m\log_2B
   \quad\text{if }c_{\mathfrak p}\ge m,
\]
\[
  \sum_{\mathfrak p\mid\mathfrak a}c_{\mathfrak p}
     (N\mathfrak p^{-2e}-1)\ge -M\log_2A
   \quad\text{if }c_{\mathfrak p}\le M.
\]
Together with AM--GM at the archimedean places, if
$0<m\le c_{\mathfrak p}\le M$ and $c_v\ge m_\infty>0$, then
\[
  E_c(a)\ge m_\infty s\,x^{2/s}-C_\infty
      +(2m-M)\log_2B-M\log_2x. \tag{5.1}
\]

**Theorem 6 (weighted criteria).**
*(a) If $0<m\le c_{\mathfrak p}\le M<2m$ for all finite $\mathfrak p$, and
$0<\inf_{v\mid\infty}c_v\le\sup_{v\mid\infty}c_v<\infty$, then $E_c$ is
bounded below and proper; hence $\Delta_c$ has compact resolvent.*
*(b) For arbitrary positive $c_v$, if*
\[
  A_c(q):=\sum_{\mathfrak p\mid q}c_{\mathfrak p}
     \bigl(N\mathfrak p^{2e_{\mathfrak p}}-1\bigr)
\]
*does not tend to $+\infty$ as the rational prime $q\to\infty$, then
$\Delta_c$ has no compact resolvent.*

*Proof.* (a) Put $\delta=2m-M>0$. In (5.1), as $x\to0^+$ the term
$-M\log_2x\to+\infty$; as $x\to+\infty$ the power
$m_\infty s x^{2/s}$ dominates $-M\log_2x$; and if $x$ stays in a compact
subset of $(0,\infty)$ while $B\to\infty$, then $\delta\log_2B\to+\infty$.
Thus $E_c$ is bounded below and its sublevel sets force $x$ and $B$ (hence
$A=xB$) into bounded regions. As in Theorem 3, there are then finitely many
ideals; multiplying a fixed generator by units, the archimedean sum with
positive coefficients is bounded by a box in the log-unit lattice, and the
same discreteness argument gives finitely many units. Properness follows.

(b) For $a=1/q\in\mathbf Q^\times$,
\[
  E_c(1/q)=\sum_{v\text{ real}}c_v(q^{-2}-1)
          +\sum_{v\text{ complex}}c_v(q^{-4}-1)+A_c(q)
   =A_c(q)-C_\infty+O(q^{-2}).
\]
as $q\to\infty$. If $A_c(q)$ has a bounded subsequence, then $E_c(1/q)$ is
bounded along infinitely many distinct $1/q$, contradicting properness. $\square$

*Examples.*
* $c_v\equiv1$ satisfies the hypotheses of (a).
* On $\mathbf Q$, $c_\infty=1$, $c_p=p^{-2}$ gives
  $A_c(q)=q^{-2}(q^2-1)=1-q^{-2}$, bounded, so there is no compact
  resolvent; in fact $E_c(1/q)=0$ for every prime $q$, an infinite-dimensional
  kernel.
* On $\mathbf Q$, $c_\infty=1$, $c_p=1+\varepsilon$ with $0<\varepsilon<1$
  satisfies (a). Weighted coefficients with $M\ge2m$ or growing unboundedly
  require finer conditions; this is left open below.

---

## 6. Explicit certified examples

### 6.1 The Gaussian field $K=\mathbf Q(i)$

Here $n=2$, $r_1=0$, $r_2=1$, $s=1$, $O_K=\mathbf Z[i]$ is a PID, and
$\mu(K)=\{\pm1,\pm i\}$ has order $4$. For a nonzero fractional ideal $I$
write $I=A/B$ with coprime Gaussian ideals, and put $X=N(A)/N(B)>0$. Since
the unique complex place has $|a|_v=|\sigma(a)|^2=X$ and
$|a|_v^2=X^2$, and the finite valuations are as before,
\[
  E_K(a)=X^2-1+
   \sum_{\mathfrak p^e\parallel B}(N\mathfrak p^{2e}-1)
  +\sum_{\mathfrak p^e\parallel A}(N\mathfrak p^{-2e}-1). \tag{6.1}
\]
The four units have $|u|_v=1$, so $E_K$ depends only on the fractional ideal
$(a)$; each nonzero fractional ideal contributes exactly $4$ elements.

**Norm bound for enumeration.** Since the denominator sum is
$\ge2\log_2N(B)$ and the numerator sum is $\ge-\log_2N(A)$, we have
\[
  E_K(a)\ge X^2-1+\log_2N(B)-\log_2X.
\]
Thus $E_K(a)\le T$ implies
\[
  \log_2N(B)\le T+1-X^2+\log_2X,\qquad
  \log_2N(A)\le T+1-X^2+2\log_2X.
\]
The functions $-X^2+\log_2X$ and $-X^2+2\log_2X$ on $(0,\infty)$ have
maxima $<1$ (numerically $\approx0.043$ and $\approx-0.914$ respectively), so
\[
  N(A),\,N(B)<2^{T+1}. \tag{6.2}
\]
For $T=10$ this is $<2048$, making exact enumeration finite and small.

The script `qi_laplacian.py` enumerates canonical Gaussian generators
$a+bi$ with $a\ge1$, $b\ge0$, $a^2+b^2<2048$ (one per ideal), computes each
ideal's prime factorization by Gaussian gcd/division, tests ideal coprimality
by Gaussian Euclidean gcd, and evaluates (6.1) exactly in `Fraction`; floating
point is used only as a preliminary filter before exact verification. Output
(`qi_laplacian.out`):
\[
\begin{array}{c|c|c}
E & \text{multiplicity} & \text{reduced ideals }A/B\\ \hline
0 & 4\ (+1\text{ zero element}) & (1)/(1)\\
9/4 & 8 & 1/(1+i),\ (1+i)/1\\
729/100 & 8 & (1+2i)/(1+i),\ (2+i)/(1+i)
\end{array}
\]
There are no other values $\le10$. Thus the kernel dimension is $1+4=5$,
the first positive eigenvalue is $9/4$ (multiplicity $8$), the second is
$729/100$ (multiplicity $8$), and no positive eigenvalue lies in
$(729/100,10]$.

**Rigorous heat-trace tail.** For $t>0$ and $s_0>3\log2$, put
$\alpha=s_0/\log2>3$. From (6.1) and
$\#\{\text{ideals of norm }n\text{ in }\mathbf Z[i]\}=r_2(n)/4\le\tau(n)
\le2\sqrt n$, summing over all pairs of norms $a,b\ge1$ (not necessarily
coprime) gives
\[
  U(s_0):=\sum_{\text{fractional ideals }I}e^{-s_0E(I)}
  \le 4e^{s_0}\Bigl(C_1\frac{\alpha-2}{\alpha-3}
        +C_2\frac{\alpha-1}{\alpha-2}\Bigr),
\]
where
\[
  p=\alpha+\frac12,\quad
  C_1=\frac12\,s_0^{-(\alpha+3/2)/2}
        \Gamma\!\Bigl(\frac{\alpha+3/2}{2}\Bigr),\quad
  C_2=\Bigl(\frac{p}{2s_0}\Bigr)^{p/2}e^{-p/2}.
\]
(Indeed, writing $X=a/b$, one has
$e^{-s_0E(I)}\le e^{s_0}e^{-s_0X^2}b^{-2\alpha}a^\alpha$; multiply by
$4\sqrt{ab}$ and bound the sum over $a$ by an integral plus the maximum of
$a^{p}e^{-s_0a^2/b^2}$, then sum over $b$.) For $T\ge0$,
\[
  \sum_{E(I)>T}e^{-tE(I)}
   \le e^{-tT/2}U(t/2)\qquad(t>6\log2). \tag{6.3}
\]
Multiplying by $4$ for units gives the tail for $\Theta_{\mathbf Q(i)}(t)$.
Using the exact list above as partial sum, (6.3) yields (60-digit arithmetic,
padding $10^{-50}$):
\[
\begin{array}{c|c|c}
t & \Theta_{\mathbf Q(i)}(t)\text{ certified interval} & \text{tail bound}\\ \hline
4.2 & [5.0006295165225778739,\ 5.0006299072459185492] & 3.91\cdot10^{-7}\\
4.5 & [5.0003205223791889045,\ 5.0003205390125917101] & 1.66\cdot10^{-8}\\
5   & [5.0001040583812337242,\ 5.0001040592344335928] & 8.53\cdot10^{-10}\\
6   & [5.0000109676726910735,\ 5.0000109676769519576] & 4.26\cdot10^{-12}\\
8   & [5.0000001218398379577,\ 5.0000001218398381161] & 1.58\cdot10^{-16}\\
10  & [5.0000000013535183381,\ 5.0000000013535183381] & 6.68\cdot10^{-21}
\end{array}
\]
These values approach the kernel dimension $5$ as predicted.

### 6.2 Real quadratic samples: $\mathbf Q(\sqrt2)$ and $\mathbf Q(\sqrt{26})$

For $K=\mathbf Q(\sqrt d)$ with $d=2$ or $26$ (so $d\equiv2\pmod4$ and
$O_K=\mathbf Z[\sqrt d]$), $n=2$, $r_1=2$, $s=2$. For
$\alpha=a+b\sqrt d$ the archimedean contribution is
\[
  \sigma_+(\alpha)^2+\sigma_-(\alpha)^2-2=2(a^2+db^2)-2.
\]
The finite contribution is $\sum_{\mathfrak p}
(N\mathfrak p^{-2v_{\mathfrak p}(\alpha)}-1)$ (negative). Selected exact
values from `quadratic_checks.out`:
\[
\begin{array}{c|c|c}
K & \alpha & E_K(\alpha)\\ \hline
\mathbf Q(\sqrt2) & \sqrt2 & 5/4\\
\mathbf Q(\sqrt2) & 2 & 81/16\\
\mathbf Q(\sqrt2) & 3\text{ (inert)} & 1216/81\\
\mathbf Q(\sqrt2) & 1+\sqrt2\text{ (unit)} & 4\\
\mathbf Q(\sqrt2) & (1+\sqrt2)^2=3+2\sqrt2 & 32\\
\mathbf Q(\sqrt2) & 1/\sqrt2 & 2\\
\mathbf Q(\sqrt2) & 1/2 & 27/2\\ \hline
\mathbf Q(\sqrt{26}) & \sqrt{26} & 32621/676\\
\mathbf Q(\sqrt{26}) & 5+\sqrt{26}\text{ (unit)} & 100\\
\mathbf Q(\sqrt{26}) & (5+\sqrt{26})^2=51+10\sqrt{26} & 10400\\
\mathbf Q(\sqrt{26}) & 2 & 81/16\\
\mathbf Q(\sqrt{26}) & 3\text{ (inert)} & 1216/81\\
\mathbf Q(\sqrt{26}) & 1/\sqrt{26} & 2198/13
\end{array}
\]
For example, in $\mathbf Q(\sqrt{26})$ the two ramified primes above $2$ and
$13$ give $(\sqrt{26})=\mathfrak p_2\mathfrak p_{13}$ with norms $2,13$,
whence $E(\sqrt{26})=50-3/4-168/169=32621/676$. The table also shows that
real units typically have positive energy: $E(1+\sqrt2)=4$,
$E(5+\sqrt{26})=100$, and energies grow along powers.

---

## 7. Proved / computed / open ledger

### Proved
* Theorem 1: product-formula obstruction for all number fields.
* Theorem 2: nonnegativity and exact kernel of $E_K$.
* Theorem 3: properness of $E_K$ using ideals, norms, AM--GM and Dirichlet's
  unit theorem.
* Lemma 3.1 and Theorem 4: unit-lattice bound and trace-class heat operator
  for every $t>0$, via Euler-product convergence.
* Theorem 5 and Corollaries 4.1--4.2: finite-$T$ and asymptotic
  super-polynomial counting, absolute divergence of $\zeta_{E_K}(s)$ for all
  $s$, and super-polynomial heat-trace blow-up.
* Theorem 6: weighted compact-resolvent sufficient criterion $M<2m$ and sharp
  rational-prime necessary condition.
* Exact evaluation of $\Theta_{\mathbf Q(i)}(t)$ intervals and low spectrum
  for $t\ge4.2$; exact sample computations in $\mathbf Q(\sqrt2)$ and
  $\mathbf Q(\sqrt{26})$.

### Computed or numerically certified
* Q(i) enumeration up to $E\le10$ with complete norm bound proof.
* Certified heat-trace intervals in the table above (analytic tail plus
  60-digit arithmetic).
* Exact values in `quadratic_checks.out`; all are rational because the
  archimedean sum is the trace of a square.

### Open / not claimed
* Sharp asymptotic order of $N_K(T)$ and of $-\log\Theta_K(t)$ as $t\to0$;
  our exponent $1/(2n+1)$ is elementary and not optimal.
* Complete classification of all positive weights $c$ for which $E_c$ is
  proper/bounded below when $M\ge2m$ or coefficients grow/decay. Theorem 6
  gives only a sufficient region and a necessary condition.
* Heat-trace convergence for arbitrary weights in the non-uniform regime.
* Whether a positive-weight linear combination can give an Euler product;
  the additive renormalization is not multiplicative
  ($E_c(a_1a_2)=E_c(a_1)+E_c(a_2)+\sum_v c_v(|a_1|_v^2-1)(|a_2|_v^2-1)$).
* A Poisson summation formula for $\Theta_K$: the symbol $E_K$ is not a
  quadratic form on $K$ under addition, so the usual Gaussian theta identity
  does not apply; our heat trace is an additive character sum with
  non-multiplicative height.

## 8. Failed attempts and corrections

1. **Properness alone is insufficient for trace class.** An early draft
   invoked compactness of the resolvent to conclude summability of
   $e^{-tE_K(a)}$. This is invalid (a compact diagonal operator need not be
   trace class). The error is repaired by Lemma 3.1 and the Euler product
   (3.4), proving finiteness for every $t>0$.
2. **Naive ideal-norm enumeration at large $T$.** The bound
   $N(A),N(B)<2^{T+1}$ is rigorous but grows exponentially; enumerating to
   $T=20$ would require norms up to $2^{21}$. We avoid this by proving an
   analytic tail bound and enumerating only to $T=10$.
3. **Crude pair tail bound.** Using $\eta(n)\le4n$ gave a double sum whose
   convergence required $t>5.5$; using the sharper
   $\eta_{\mathbf Q(i)}(n)=r_2(n)/4\le2\sqrt n$ improved the threshold to
   $t>6\log2\approx4.1589$. We did not attempt certified trace values below
   this threshold.
4. **No Euler product for the additive theta series.** Factoring
   $e^{-tE_c(a)}$ over prime ideals fails because of the cross term in the
   product formula for $E_c$; our Euler product (3.4) is only an auxiliary
   majorant, not an identity.

## 9. Reproducibility

Run from `.ultramath/smxvgr9e1/m1/`:
```bash
python3 qi_laplacian.py > qi_laplacian.out
python3 quadratic_checks.py > quadratic_checks.out
```
The first script uses only `fractions` and `mpmath`; the second only
`fractions`. Saved outputs are exactly those quoted above.
