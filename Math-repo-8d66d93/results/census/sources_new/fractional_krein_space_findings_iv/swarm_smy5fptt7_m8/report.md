# Sharp positivity-preservation threshold for fractional powers of finite graph Laplacians and of finite discrete tori

**Member `m8`, swarm `smy5fptt7`, direction `d7`.**

**Status.** Complete proof of Theorems 1 and 2 below, with explicit
constants, witnesses, endpoint cases and a deterministic verification
script `verify.py` whose output `verify_output.txt` ends in
`ALL CHECKS PASSED` (272 checks).  The separation between archived
inputs, classical tools and the new material is recorded in §6 and in
`sources.md`.  No literature-priority claim is made.

---

## 1. Setting, archived starting point and open point

### 1.1 Finite discrete tori and their fractional Laplacians

Let $d\ge 1$ and $N\ge 2$ be integers, let
\[
   G_N^d:=(\mathbb Z/N\mathbb Z)^d,\qquad |G_N^d|=N^d,
\]
and write $e_j$ for the standard generators.  On functions $f:G_N^d\to\mathbb C$
define the nearest-neighbour graph Laplacian
\[
   (L_1^{(N,d)}f)(x)
   :=2d\,f(x)-\sum_{j=1}^d\bigl[f(x+e_j)+f(x-e_j)\bigr].
   \tag{1.1}
\]
The characters are $\chi_k(x)=e^{2\pi i\,k\cdot x/N}$, $k\in G_N^d$, and
\[
   L_1^{(N,d)}\chi_k=q_d(k)\,\chi_k,\qquad
   q_d(k):=2d-2\sum_{j=1}^d\cos\frac{2\pi k_j}{N}\ge 0.
   \tag{1.2}
\]
Equivalently, with $\theta=(\theta_1,\dots,\theta_d)$,
\[
   q_d(\theta)=2d-\sum_{j=1}^d(e^{i\theta_j}+e^{-i\theta_j})
              =4\sum_{j=1}^d\sin^2\frac{\theta_j}{2}\ge 0,
   \qquad q_d(0)=0,
   \tag{1.3}
\]
and $q_d(k)=q_d(\theta_k)$ for $\theta_k=(2\pi k_1/N,\dots,2\pi k_d/N)$.
Since $G_N^d$ is connected and $N\ge 2$, $q_d(k)=0$ occurs only at
$k=0\pmod N$.

For $s>0$ define the fractional power $L_s^{(N,d)}:=(L_1^{(N,d)})^s$ by
finite-dimensional spectral calculus:
\[
   L_s^{(N,d)}\chi_k=q_d(k)^s\,\chi_k
   \qquad (0^s:=0\text{ for }s>0).
   \tag{1.4}
\]
Its convolution kernel is
\[
   c_s^{(N,d)}(z):=\frac1{N^d}\sum_{k\in G_N^d}
      q_d(\theta_k)^s\,e^{2\pi i\,k\cdot z/N},
   \qquad z\in G_N^d,
   \tag{1.5}
\]
so that $(L_s^{(N,d)})_{x,y}=c_s^{(N,d)}(x-y)$; below we usually write
$c_s(z)$ when $(N,d)$ is fixed.  Note
\[
   c_s(-z)=c_s(z)\in\mathbb R,\qquad
   \sum_{z\in G_N^d}c_s(z)=q_d(0)^s=0,\qquad
   c_s(0)=\frac1{N^d}\sum_{k}q_d(k)^s>0.
   \tag{1.6}
\]
We say that $e^{-tL_s^{(N,d)}}$ is **positivity preserving** if all matrix
entries of $e^{-tL_s^{(N,d)}}$ are nonnegative for every $t\ge 0$; on a
finite set this is equivalent to positivity preservation on the
coordinatewise cone of $\ell^p(G_N^d)$ for any (hence every)
$1\le p\le\infty$.

### 1.2 The archived threshold and the recorded open point

`results/fractional_krein_space_findings_iii/swarm_smy5elw3c_m2/report.md`
(Krein III m2) proves that on the infinite lattice $\mathbb Z^d$,
$d\ge 2$, the semigroup of $L_s=(L_1)^s$ is positivity preserving on
$\ell^p(\mathbb Z^d)$ if and only if $0<s\le 1$ (Theorem 1 there); the
one-dimensional statement was already archived in
`results/fractional_operator_spectral_theory_findings.tex`, Part VI,
Theorem 3.  The scope section of Krein III m2 (§5, "Not treated") states
explicitly that **finite tori (periodic boundary conditions)** are not
treated there.  The present report settles this finite-torus question
completely and, simultaneously, the analogous question for arbitrary
finite connected graphs.

### 1.3 Finite graphs with conductances

It is useful to state the finite-torus result as a special case of a
finite-graph theorem.  Let $\Gamma=(V,E)$ be a finite connected graph with
symmetric conductances $w_{xy}=w_{yx}\ge 0$ for $x\ne y$, zero on
non-edges, and positive on edges.  Put
\[
   d_x:=\sum_{y\ne x}w_{xy}>0,\qquad
   (L_\Gamma f)(x):=\sum_{y\ne x}w_{xy}\bigl(f(x)-f(y)\bigr).
   \tag{1.7}
\]
Thus $(L_\Gamma)_{xx}=d_x$, $(L_\Gamma)_{xy}=-w_{xy}\le 0$ ($x\ne y$),
$L_\Gamma$ is real symmetric and $L_\Gamma\mathbf 1=0$.  Its fractional
power $L_\Gamma^s$ ($s>0$) is defined by the spectral theorem; it is
again real symmetric and $L_\Gamma^s\mathbf 1=0$.

The torus $G_N^d$ is the special case $V=G_N^d$, $w_{x,x\pm e_j}=1$ for
each direction $j$ (if $N=2$, the two directions $+e_j$ and $-e_j$ lead
to the same neighbour and the conductance is $2$).  Its degree is
$d_x=2d$ for every $x$ and its Laplacian is (1.1).  We say that the
support graph is **complete** if $w_{xy}>0$ for all distinct $x,y$.

---

## 2. Main results

### Theorem 1 (finite connected weighted graphs)

Let $\Gamma=(V,E)$ be a finite connected graph with conductances as in
(1.7).

1. **All orders $0<s\le 1$ work.**  For every $0<s\le 1$, $L_\Gamma^s$ is
   a Markov generator, i.e.
   \[
      (L_\Gamma^s)_{xy}\le 0\quad (x\ne y),\qquad
      e^{-tL_\Gamma^s}\ge 0 \text{ entrywise for all }t\ge 0.
      \tag{2.1}
   \]
   In fact, for $0<s<1$ and every $x\ne y$,
   \[
      (L_\Gamma^s)_{xy}
      =-\frac{s}{\Gamma(1-s)}\int_0^\infty
          \bigl(e^{-tL_\Gamma}\bigr)_{xy}\,t^{-1-s}\,dt<0.
      \tag{2.2}
   \]

2. **Every non-complete support graph fails for every $s>1$.**  Suppose
   there exist distinct $x,y\in V$ with $w_{xy}=0$ (a non-edge).  Then
   for every $s>1$, $L_\Gamma^s$ is not a Markov generator and
   $e^{-tL_\Gamma^s}$ is not positivity preserving.  More precisely, for
   every $s\in(1,2)$ and every non-edge $\{x,y\}$,
   \[
      \boxed{\;
      (L_\Gamma^s)_{xy}
      =\frac1{\Gamma(-s)}\int_0^\infty
         \bigl(e^{-tL_\Gamma}\bigr)_{xy}\,t^{-1-s}\,dt>0,
      \;}
      \tag{2.3}
   \]
   where $\Gamma(-s)>0$ for $1<s<2$.  Consequently, for every
   $s\in(1,2)$ and every non-edge $\{x,y\}$, there is $t_0>0$ such
   that $(e^{-tL_\Gamma^s})_{xy}<0$ for all $0<t<t_0$; for general
   $s>1$ some non-edge pair has this property (with the pair allowed
   to depend on $s$).

3. **Two complete exceptions.**  If $|V|=2$ (with any conductance
   $w>0$), then $L_\Gamma^s=(2w)^{s-1}L_\Gamma$ for every $s>0$ and all
   powers are Markov generators.  If $\Gamma=K_m$ is the unit-conductance
   complete graph on $m\ge 2$ vertices, then $L_\Gamma^s=m^{s-1}L_\Gamma$
   for every $s>0$ and all powers are Markov generators.

No assertion is made for complete weighted graphs on $m\ge 3$ vertices
with unequal conductances; see §6.

### Theorem 2 (exact finite-torus classification)

Let $d\ge 1$ and $N\ge 2$, and let $L_s^{(N,d)}$ be as in (1.1)–(1.5).

1. **Exact threshold.**
   \[
      e^{-tL_s^{(N,d)}} \text{ is positivity preserving for all }t\ge0
      \iff
      \begin{cases}
         0<s\le 1,&\text{if }d\ge 2\text{ or }N\ge 4,\\[1mm]
         \text{all }s>0,&\text{if }(d,N)=(1,2)\text{ or }(1,3).
      \end{cases}
      \tag{2.4}
   \]
   In the two exceptional cases the symbols are two-valued:
   \[
      (d,N)=(1,2):\quad q_1(k)\in\{0,4\},\qquad
         L_s^{(1,2)}=4^{s-1}L_1^{(1,2)}
         \quad (s>0);
      \tag{2.5}
   \]
   \[
      (d,N)=(1,3):\quad q_1(k)\in\{0,3,3\},\qquad
         L_s^{(1,3)}=3^{s-1}L_1^{(1,3)}
         \quad (s>0).
      \tag{2.6}
   \]
   In all other cases, at every $s>1$ there is at least one
   $z\in G_N^d\setminus\{0\}$ with $c_s(z)>0$, and the heat kernel is
   negative at $z$ for all sufficiently small $t>0$:
   \[
      c_s(z)>0\quad\Longrightarrow\quad
      \bigl(e^{-tL_s^{(N,d)}}\bigr)_{0,z}
      =-t\,c_s(z)+O(t^2)<0\quad(t\downarrow0).
      \tag{2.7}
   \]

2. **Explicit distance-two witnesses for $1<s<2$.**  Set
   \[
      z_*:=
      \begin{cases}
         2e_1, & d=1,\ N\ge 4,\\
         e_1+e_2, & d\ge 2.
      \end{cases}
      \tag{2.8}
   \]
   Then $z_*\ne 0$ is not a nearest neighbour of $0$, and for every
   $s\in(1,2)$,
   \[
      \boxed{\;
      c_s^{(N,d)}(z_*)
      =\frac1{\Gamma(-s)}\int_0^\infty
          p_t^{(N,d)}(z_*)\,t^{-1-s}\,dt>0,
      \;}
      \tag{2.9}
   \]
   where
   \[
      p_t^{(N,d)}(z)
      :=\bigl(e^{-tL_1^{(N,d)}}\bigr)_{0,z}
      =\frac1{N^d}\sum_{k\in G_N^d}
          e^{-t q_d(k)}\,e^{2\pi i\,k\cdot z/N}
      \tag{2.10}
   \]
   is strictly positive for every $t>0$ and every $z\in G_N^d$.
   For $s\ge 2$ failure holds by Theorem 1(2), with some (not necessarily
   explicit) positive off-diagonal coefficient.

3. **Explicit order-$2$ witnesses and exceptional values.**  On the
   infinite lattice, writing $z_j=e^{i\theta_j}$,
   \[
      q_d^2
      =(4d^2+2d)-4d\sum_{j=1}^d(z_j+z_j^{-1})
        +\sum_{j=1}^d(z_j^2+z_j^{-2})
        +2\sum_{1\le j<k\le d}\ \sum_{\varepsilon,\delta=\pm1}
            z_j^{\varepsilon}z_k^{\delta}.
      \tag{2.11}
   \]
   Periodising modulo $N$ yields the exact values
   \[
      c_2^{(1,N)}(2)=
      \begin{cases}
         2,&N=4,\\
         1,&N\ge 5,
      \end{cases}
      \qquad
      c_2^{(1,2)}(1)=-8,\qquad
      c_2^{(1,3)}(1)=-3,
      \tag{2.12}
   \]
   and, for $d\ge 2$,
   \[
      c_2^{(N,d)}(e_1+e_2)=
      \begin{cases}
         8,&N=2,\\
         2,&N\ge 3.
      \end{cases}
      \tag{2.13}
   \]
   In particular (2.12)–(2.13) give explicit strict inequalities
   $c_2(z)>0$ at the exceptional order $s=2$ for every non-exceptional
   torus.

4. **Endpoints.**
   * $s=1$ belongs to the positive range.  Its kernel is the exact
     integer generator kernel
     \[
        c_1^{(N,d)}(0)=2d,\qquad
        c_1^{(N,d)}(z)=-\#\{(j,\sigma)\in\{1,\dots,d\}\times\{\pm1\}:
             \sigma e_j\equiv z\pmod N\},
        \tag{2.14}
     \]
     so $c_1(z)=-1$ at $\pm e_j$ for $N\ge3$, and $c_1(e_j)=-2$ for
     $N=2$; all other off-diagonal values are $0$.
   * $s=0$ is not in the definition $s>0$.  As $s\downarrow0$,
     $q_d(k)^s\to1$ for $k\ne0$ and $q_d(0)^s=0$, hence for $z\ne0$
     \[
        \lim_{s\downarrow0}c_s^{(N,d)}(z)=-\frac1{N^d},
        \qquad
        \lim_{s\downarrow0}c_s^{(N,d)}(0)=1-\frac1{N^d},
        \tag{2.15}
     \]
     the kernel of the complete-graph generator $I-N^{-d}\mathbf 1\mathbf 1^T$.
   * The two complete-graph exceptions satisfy (2.5)–(2.6) for all
     $s>0$, including $s>1$.

### Corollary (Dirichlet path compressions)

For the path graph $P_m$ on $m\ge3$ vertices (Dirichlet endpoints) the
threshold is exactly $0<s\le1$; for $P_2=K_2$ all $s>0$ work; $P_1$ is
trivial.  This is the $d=1$ non-periodic analogue, and follows from
Theorem 1 because $P_m$ is not complete for $m\ge3$.

---

## 3. Preliminaries and three lemmas

### Lemma 1 (generator criterion)

Let $M$ be a real symmetric $M\times M$ matrix with $M\mathbf 1=0$.
Then the following are equivalent:

(a) $M_{xy}\le 0$ for all $x\ne y$;
(b) $e^{-tM}$ has nonnegative entries for every $t\ge0$.

When these hold we call $M$ a (Markov) generator.

**Proof.**  (a)$\Rightarrow$(b).  If $M=0$ this is trivial.  Otherwise put
$\rho:=\max_x M_{xx}\ge0$.  Since $M_{xy}\le0$ and $\sum_y M_{xy}=0$,
$M_{xx}=-\sum_{y\ne x}M_{xy}\ge0$, and $\rho>0$ unless $M=0$.  Define
$P:=I-M/\rho$.  Then $P_{xy}\ge0$ for all $x,y$ and $\sum_yP_{xy}=1$,
so $P$ is stochastic.  Hence
\[
   e^{-tM}=e^{-t\rho}e^{t\rho P}
   =e^{-t\rho}\sum_{k=0}^\infty\frac{(t\rho)^k}{k!}P^k
\]
has nonnegative entries.

(b)$\Rightarrow$(a).  For $x\ne y$, let $f(t):=(e^{-tM})_{xy}\ge0$.
Then $f(0)=0$ and $f'(0)=-M_{xy}$.  Since $f(t)\ge0$ for $t>0$,
$f'(0)=\lim_{t\downarrow0}f(t)/t\ge0$, so $M_{xy}\le0$. $\square$

### Lemma 2 (fractional powers of a generator)

If $A$ is a Markov generator and $0<\alpha<1$, then $A^\alpha$ is a
Markov generator.  More precisely,
\[
   A^\alpha
   =\frac{\alpha}{\Gamma(1-\alpha)}
      \int_0^\infty (I-e^{-tA})\,t^{-1-\alpha}\,dt,
   \tag{3.1}
\]
so for $x\ne y$
\[
   (A^\alpha)_{xy}
   =-\frac{\alpha}{\Gamma(1-\alpha)}
      \int_0^\infty (e^{-tA})_{xy}\,t^{-1-\alpha}\,dt\le0.
   \tag{3.2}
\]

**Proof.**  Formula (3.1) is the scalar identity
$\lambda^\alpha=\frac{\alpha}{\Gamma(1-\alpha)}
\int_0^\infty(1-e^{-t\lambda})t^{-1-\alpha}dt$
($\lambda\ge0$) applied by finite-dimensional functional calculus.
For $x\ne y$, $I_{xy}=0$, and $(e^{-tA})_{xy}\ge0$ by Lemma 1.
Near $t=0$, $(e^{-tA})_{xy}=O(t)$ because $e^{-tA}=I-tA+O(t^2)$;
together with $t^{-1-\alpha}$ this gives an integrable singularity
since $\alpha<1$.  At $t=\infty$, $t^{-1-\alpha}$ is integrable.
Thus the integral in (3.2) converges and is nonnegative.  Since
$A^\alpha$ is symmetric and $A^\alpha\mathbf1=0$, Lemma 1 gives the
claim. $\square$

### Lemma 3 (strict heat-kernel positivity)

Let $\Gamma$ be a finite connected graph with positive conductances as
in (1.7).  Then for every $t>0$ and every $x,y\in V$,
\[
   \bigl(e^{-tL_\Gamma}\bigr)_{xy}>0.
   \tag{3.3}
\]

**Proof.**  Put $R:=\max_{x\in V}d_x>0$ and $P:=I-L_\Gamma/R$.  Then
$P\ge0$ entrywise and $P\mathbf1=\mathbf1$, i.e. $P$ is stochastic;
moreover $P_{xy}=w_{xy}/R>0$ whenever $w_{xy}>0$.  For any $x,y$ choose
a path $x=x_0,x_1,\dots,x_\ell=y$ in the connected graph; then
$(P^\ell)_{xy}>0$ because the product $P_{x_0x_1}\cdots P_{x_{\ell-1}x_\ell}$
is one strictly positive term in the sum over all paths of length
$\ell$.  Since
\[
   e^{-tL_\Gamma}=e^{-tR}\sum_{k=0}^\infty\frac{(tR)^k}{k!}P^k,
\]
all terms are entrywise nonnegative and the $k=\ell$ term is strictly
positive for $t>0$.  Hence (3.3). $\square$

### Lemma 4 (Taylor remainder for $1<s<2$)

For $1<s<2$ and every finite symmetric matrix $A\ge0$,
\[
   A^s=\frac1{\Gamma(-s)}\int_0^\infty
        \bigl(e^{-tA}-I+tA\bigr)t^{-1-s}\,dt,
   \qquad \Gamma(-s)>0.
   \tag{3.4}
\]
In particular, if $A=L_\Gamma$ and $x\ne y$ is a non-edge ($w_{xy}=0$),
then
\[
   (L_\Gamma^s)_{xy}
   =\frac1{\Gamma(-s)}\int_0^\infty
      \bigl(e^{-tL_\Gamma}\bigr)_{xy}\,t^{-1-s}\,dt>0.
   \tag{3.5}
\]

**Proof.**  For $q\ge0$ and $1<s<2$, integration by parts twice gives
\[
   \int_0^\infty (e^{-tq}-1+tq)t^{-1-s}\,dt
   =q^s\int_0^\infty(e^{-u}-1+u)u^{-1-s}\,du
   =\Gamma(-s)\,q^s.
   \]
Indeed, with $v=u^{-s}/(-s)$ and then $u^{1-s}/(1-s)$,
\[
   \int_0^\infty(e^{-u}-1+u)u^{-1-s}du
   =\frac1s\int_0^\infty(1-e^{-u})u^{-s}du
   =\frac{\Gamma(2-s)}{s(s-1)}
   =\Gamma(-s)>0,
\]
where the boundary terms vanish because $1<s<2$ near $u=0$ and at
$u=\infty$.  Applying the scalar identity via the spectral theorem
gives (3.4) (near $t=0$ the bracket is $O(t^2)$ and $2-s>0$; at
$t=\infty$ the linear term gives $t^{-s}$, integrable since $s>1$).
For $x\ne y$, $I_{xy}=0$ and, if $\{x,y\}$ is a non-edge,
$(L_\Gamma)_{xy}=0$.  Lemma 3 makes the integrand strictly positive,
hence (3.5). $\square$

---

## 4. Proofs of Theorems 1 and 2

### 4.1 Proof of Theorem 1

**(1)**  For $s=1$, $L_\Gamma$ itself has nonpositive off-diagonal
entries by (1.7), hence is a generator by Lemma 1.  For $0<s<1$,
Lemma 2 applied to $A=L_\Gamma$ shows that $L_\Gamma^s$ is a generator.
Formula (2.2) is the off-diagonal part of (3.2) with $\alpha=s$.  The
strict inequality in (2.2) holds because $(e^{-tL_\Gamma})_{xy}>0$ for
all $t>0$ by Lemma 3.

**(2)**  Let $1<s<2$ and let $\{x,y\}$ be a non-edge.  Formula (2.3) is
(3.5); it gives $(L_\Gamma^s)_{xy}>0$, so $L_\Gamma^s$ violates the
generator criterion of Lemma 1.  For the small-time negative heat
kernel, write $A=L_\Gamma^s$; then
\[
   (e^{-tA})_{xy}=\delta_{xy}-tA_{xy}+O(t^2)
   =-t\,(L_\Gamma^s)_{xy}+O(t^2)<0
\]
for all sufficiently small $t>0$, since $x\ne y$ and
$(L_\Gamma^s)_{xy}>0$.  Thus $e^{-tA}$ is not entrywise nonnegative.

Now let $s\ge2$.  Suppose for contradiction that $L_\Gamma^s$ is a
generator.  Take $r=3/2\in(1,2)$ and $\alpha:=r/s\in(0,1)$.  By Lemma 2
applied to the generator $A=L_\Gamma^s$,
\[
   A^\alpha=(L_\Gamma^s)^{r/s}=L_\Gamma^r
\]
would be a generator.  But $r\in(1,2)$ and $\Gamma$ is non-complete,
so the first part of the proof gives $(L_\Gamma^r)_{xy}>0$ for a
non-edge, contradiction.  Therefore $L_\Gamma^s$ is not a generator for
any $s>1$, and by Lemma 1 its semigroup is not positivity preserving.

**(3)**  If $|V|=2$ and the conductance is $w>0$, then
\[
   L_\Gamma=\begin{pmatrix}w&-w\\-w&w\end{pmatrix}
\]
has eigenvalues $0$ and $2w$, so $L_\Gamma^s=(2w)^{s-1}L_\Gamma$ for
every $s>0$.  The scalar $(2w)^{s-1}$ is positive, so $L_\Gamma^s$ is
a generator.  If $\Gamma=K_m$ with unit conductances, then
$L_\Gamma=mI-\mathbf1\mathbf1^T$ has eigenvalues $0$ (simple) and $m$
(multiplicity $m-1$), hence $L_\Gamma^s=m^{s-1}L_\Gamma$ for every
$s>0$, again a generator.  This proves Theorem 1. $\square$

### 4.2 Proof of Theorem 2

The torus $G_N^d$ with Laplacian (1.1) is the conductance graph with
$w_{x,x\pm e_j}=1$ for each direction $j$, summed when the two
neighbours coincide ($N=2$).  It is connected.  By Theorem 1, every
$0<s\le1$ gives a positivity-preserving semigroup.

It remains to decide completeness of the support graph.

* If $(d,N)=(1,2)$, there are only two vertices, so $|V|=2$ and
  Theorem 1(3) gives all $s>0$; here $q_1$ takes values
  $q_1(0)=0$, $q_1(\pi)=4$, so $L_s=4^{s-1}L_1$, proving (2.5).
* If $(d,N)=(1,3)$, each vertex is adjacent to both other vertices
  (the neighbours $+e_1$ and $-e_1$ are distinct modulo $3$), so the
  support graph is $K_3$ with unit conductances; Theorem 1(3) gives
  all $s>0$.  Here $q_1$ takes values $0,3,3$, so
  $L_s=3^{s-1}L_1$, proving (2.6).
* Suppose $d=1$ and $N\ge4$.  The vertices $0$ and $2e_1$ are distinct
  and $2\not\equiv\pm1\pmod N$, so they are not adjacent.
* Suppose $d\ge2$ and $N\ge3$.  The vertices $0$ and $e_1+e_2$ are
  distinct: they differ in two coordinates, while every neighbour of
  $0$ is $\pm e_j$ (one nonzero coordinate), and $e_1+e_2\ne\pm e_j$
  modulo $N$ for $N\ge3$.
* Suppose $d\ge2$ and $N=2$.  The support graph is the hypercube on
  $\{0,1\}^d$ (with conductance $2$ per coordinate edge); $0$ and
  $e_1+e_2$ differ in two coordinates and are not adjacent.

Hence outside the two exceptional cases the support graph is
non-complete, and Theorem 1(2) proves failure for all $s>1$.  This
proves the threshold (2.4) and the existence statement in (2.7).

For the explicit witnesses (2.8)–(2.10), let $z_*$ be as in (2.8).  In
both cases $z_*$ is a non-edge from $0$.  By the convolution formula
$(L_s)_{0,z}=c_s(-z)=c_s(z)$ (because $c_s$ is even and real), and by
(2.3) applied to $L_\Gamma=L_1^{(N,d)}$ (which has
$(L_1)_{0,z_*}=0$), we get
\[
   c_s(z_*)=(L_s)_{0,z_*}
   =\frac1{\Gamma(-s)}\int_0^\infty
      (e^{-tL_1})_{0,z_*} t^{-1-s}\,dt .
\]
The matrix element $(e^{-tL_1})_{0,z_*}$ equals $p_t(z_*)$ (and equals
$p_t(-z_*)=p_t(z_*)$ by evenness), is strictly positive for all $t>0$
by Lemma 3, and $\Gamma(-s)>0$ for $1<s<2$.  Therefore (2.9) holds
and the integrand is strictly positive on, e.g., $t\in[1,2]$, so the
integral is strictly positive.  This proves the distance-two witness
claim and, together with $c_s(0)>0$, gives a positive off-diagonal
entry of $L_s$, hence failure.  The small-time negativity is (2.7).
For $s\ge2$, the existence of some positive off-diagonal coefficient
follows from Theorem 1(2) as above.

The order-$2$ expansion (2.11) is obtained by squaring
$q_d=2d-\sum_j(z_j+z_j^{-1})$.  Its coefficients are
\[
   \begin{array}{c|c}
      \text{displacement} & \text{coefficient in }q_d^2\\ \hline
      0 & 4d^2+2d\\
      \pm e_j & -4d\\
      \pm 2e_j & 1\\
      \pm e_j\pm e_k,\ j<k & 2 .
   \end{array}
   \tag{4.1}
   \]
Periodising modulo $N$ means summing the coefficients of all
displacements congruent to a given residue.  Since only displacements
with coordinates in $\{-2,-1,0,1,2\}$ occur, the sums are exact.  This
gives (2.12) and (2.13):

* For $d=1,N=4$: the two displacements $+2$ and $-2$ are congruent
  modulo $4$, giving $1+1=2$; for $N\ge5$ only $+2$ hits $2$, giving
  $1$.  For $N=3$, residue $1$ receives $\pm1$ (coefficient $-4$ each)
  and $\mp2$ (coefficient $+1$), total $-8+1=-3$.  For $N=2$, the
  displacements $\pm1$ both hit residue $1$ and $\pm2$ both hit $0$,
  giving $-4-4=-8$ at $1$.
* For $d\ge2,N\ge3$, only the single displacement $+e_1+e_2$ hits the
  residue $e_1+e_2$, with coefficient $2$.  For $N=2$, all four
  displacements $\pm e_1\pm e_2$ are congruent modulo $2$ to
  $(1,1,0,\dots,0)$; each has coefficient $2$, giving $8$.

The endpoint formula (2.14) is just (1.1): at $s=1$,
$c_1(z)$ is the coefficient of $f(x-z)$ in $(L_1f)(x)$.  The limit
(2.15) follows from $q_d(k)^s\to 1$ for $k\ne0$, $q_d(0)^s=0$, and the
character orthogonality relation
$\sum_{k\in G_N^d}e^{2\pi i k\cdot z/N}=N^d\delta_{z,0}$.  This proves
Theorem 2. $\square$

---

## 5. Sharpness, explicit counterexamples and finite-size interpretation

1. **Sharpness of the threshold $s=1$.**  For every torus with
   $d\ge2$ or $N\ge4$, the endpoint $s=1$ is admissible ((2.14)) and
   every $s>1$ is inadmissible.  The endpoint is not a mere convention:
   at $s=1$ the generator kernel is exact and finite-range (nearest
   neighbours only), while for every $s>1$ positivity already fails
   among the fractional kernel coefficients.  Explicit order-$2$
   counterexample values are listed in (2.12)–(2.13).  For example,
   on $C_4$ one has $c_2(2)=2>0$ and on $C_N$ ($N\ge5$) one has
   $c_2(2)=1>0$; on $T_N^d$ ($d\ge2,N\ge3$) one has
   $c_2(e_1+e_2)=2>0$, while on $T_2^d$ ($d\ge2$) one has
   $c_2(e_1+e_2)=8>0$.
2. **Explicit distance-two witnesses for all $1<s<2$.**  Formula (2.9)
   is quantitative: it identifies the positive coefficient at
   $z_*=2e_1$ (cycles $N\ge4$) or $z_*=e_1+e_2$ ($d\ge2$) for every
   fractional order in $(1,2)$.  In the opposite range $0<s<1$, the
   same integral representation (2.2) shows every off-diagonal
   coefficient is strictly negative.  Thus the sign of the
   distance-two coefficient changes exactly at $s=1$.
3. **Finite-size vs. infinite-lattice threshold.**  The infinite-lattice
   threshold of Krein III m2 is $0<s\le1$ for every $d\ge2$ and every
   $d=1$.  On finite tori the threshold is the same $0<s\le1$, except
   for the two degenerate complete graphs $C_2$ (two parallel edges)
   and $C_3=K_3$, where fractional powers are scalar multiples of the
   Laplacian for all $s>0$.  These are exactly the tori of diameter $1$;
   for every larger torus there is a distance-two non-edge and the
   obstruction (2.3) applies uniformly in $N$ and $d$.
4. **Dependence on $d$ and $N$.**  No monotonicity or convergence
   statement as $N\to\infty$ is required for the threshold; the
   classification is uniform.  The two exceptional cases are finite-size
   complete-graph coincidences, not a failure of the general mechanism.
5. **General finite graphs.**  Theorem 1 shows that the same dichotomy
   holds for every finite connected weighted graph: fractional powers
   of the graph Laplacian are Markov generators for all $0<s\le1$,
   fail for every $s>1$ as soon as the graph has a single non-edge, and
   the unweighted complete graph and the two-vertex graph are the
   complete exceptions covered by Theorem 1(3).  The proof is uniform
   and does not use translation invariance.

---

## 6. Scope, separation of inputs, and what is not claimed

### 6.1 Scope and what is not claimed

* **Objects treated.**  Finite connected graphs with symmetric positive
  conductances (Theorem 1), and the finite discrete tori $G_N^d$ with
  nearest-neighbour graph Laplacian and its real spectral fractional
  powers $L_s=(L_1)^s$, $s>0$ (Theorem 2).  Positivity preservation is
  understood entrywise / on the coordinatewise positive cone.
* **Not treated / not claimed.**
  - The infinite lattice $\mathbb Z^d$ is not re-proved; the archived
    Krein III m2 and Part VI results are only quoted as motivation and
    comparison.
  - Non-nearest-neighbour (long-range) Laplacians on tori, variable
    conductances on tori, weighted complete graphs with $m\ge3$ and
    unequal conductances, infinite graphs, continuous-time PDE
    fractional Laplacians, complex orders $s$, and negative or complex
    conductances are not claimed.
  - No claim is made about the exact set of all positive coefficients
    for $s>1$ or about their number; the theorem proves existence (and
    gives explicit distance-two witnesses for $1<s<2$ and explicit
    order-$2$ values).  For $s\ge2$ the existence proof is
    non-constructive (via the fractional-power generator lemma).
  - No claim is made about $s$-monotonicity of individual coefficients,
    about precise small-time negativity intervals, or about convergence
    rates as $N\to\infty$.
  - No reflection-positivity, Krein-space, QFT or physical ghost
    interpretation is claimed here.
  - No literature-priority claim is made.

### 6.2 Archived inputs (quoted, not re-proved)

* `results/fractional_krein_space_findings_iii/swarm_smy5elw3c_m2/report.md`
  (Krein III m2): the $\mathbb Z^d$ ($d\ge2$) statement that the
  positivity-preserving threshold is $0<s\le1$, its kernel
  characterization and its scope section §5 explicitly listing
  "Finite tori (periodic boundary conditions)" as not treated.
* `results/fractional_operator_spectral_theory_findings.tex`, Part VI,
  Theorem 3 (and §6 item 4): the $d=1$ infinite-lattice threshold and
  the higher-dimensional open point.
* The general definition of spectral fractional powers and the
  convolution/Fourier convention for $L_s$ follow the archived
  Krein III m2 report; no archived theorem about finite tori is used.

### 6.3 Classical tools

* Fourier transform on the finite abelian group $G_N^d$ and character
  orthogonality.
* Finite-dimensional spectral calculus for real symmetric matrices;
  scalar Gamma/Taylor remainder identity and integration by parts.
* Markov generator criterion on a finite state space (Lemma 1) and
  positivity of the continuous-time heat kernel of a connected graph
  (Lemma 3), both proved here from scratch.
* Convolution and elementary graph connectivity.

### 6.4 New content of this report

1. Lemma 4 and formula (2.3): for any finite connected non-complete
   weighted graph and every $1<s<2$, every non-edge entry of
   $L_\Gamma^s$ is strictly positive, with the explicit integral
   representation involving the heat kernel and $\Gamma(-s)$.
2. Theorem 1: the complete determination for finite connected weighted
   graphs: fractional powers are Markov generators for all
   $0<s\le1$, fail for every $s>1$ whenever the support is not
   complete, with the two-vertex and complete-graph exception formulas.
3. Theorem 2: the exact finite-torus classification, the explicit
   distance-two witnesses $z_*=2e_1$ or $e_1+e_2$ for $1<s<2$, the
   exact order-$2$ table (2.12)–(2.13), the endpoint kernels (2.14)
   and the $s\downarrow0$ limit (2.15).
4. The interpretation of the two exceptional tori $C_2$ and $C_3$ as
   the unique diameter-one tori, and the uniform finite-size threshold
   statement.

---

## 7. Verification summary

`verify.py` is deterministic (no randomness, no external data) and
ends in `ALL CHECKS PASSED` (saved in `verify_output.txt`).  It checks:

1. **Complete-graph exceptions.**  For $C_2$ and $C_3$: the two-valued
   symbols $\{0,4\}$ and $\{0,3,3\}$, the identity
   $L_s=\Lambda^{s-1}L_1$ at sample orders, and strict negativity of
   off-diagonal coefficients.  For $K_m$, $m=2,3,4,5$: $L^s=m^{s-1}L$.
2. **Sufficiency $0<s\le1$.**  Exact finite-torus FFT coefficients for
   $d\in\{1,2,3\}$, $N\in\{2,\dots,7\}$ at sample orders
   $0.25,0.5,0.75,0.9,1$: all off-diagonal coefficients are
   nonpositive.
3. **Failure $s>1$ and witnesses.**  At $s=1.05,1.2,1.5,1.75$ the
   distance-two witness coefficient $c_s(z_*)$ is strictly positive;
   at $s=2,3,5$ some off-diagonal coefficient is positive.  Explicit
   order-$2$ values from (2.12)–(2.13) are checked on small tori.
4. **Exact symbolic expansion.**  SymPy Laurent-polynomial expansion of
   $q_d^2$ for $d=1,2,3$ matches all coefficients of (2.11)/(4.1), and
   exact periodisation modulo $N$ reproduces the table in (2.12)–(2.13).
5. **Taylor-remainder identity.**  High-precision `mpmath` quadrature
   verifies the scalar identity for $s=1.25,1.5,1.75$ and $q=1,2,4$,
   and verifies the matrix identities (2.3) on $C_4$ (at $z=2$) and on
   the non-complete path $P_3$ (endpoints), with relative errors below
   $10^{-8}$ and $10^{-25}$ respectively; positivity of the resulting
   entries is confirmed.
6. **General graphs.**  On $P_3,P_4$ and the 3-star, $L^s$ is a
   generator for $s\le1$, has a positive non-edge entry for
   $s=1.2,1.5,1.8$, and a positive off-diagonal entry at $s=2,3$;
   strict positivity of the heat kernel is checked at sample times.
7. **Endpoints.**  Exact integer generator kernels at $s=1$, and the
   limit $c_s(z)\to-1/N^d$ as $s\downarrow0$.
