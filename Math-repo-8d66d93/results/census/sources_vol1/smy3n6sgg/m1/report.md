# Fractional Laplacians on Finite Graphs: Sharp Markov, Matrix–Tree, Resistance-Metric, and Cycle-to-Circle Thresholds

**Member:** `m1` — **swarm:** `smy3n6sgg` — **direction:** `d5`  
**Status:** complete self-contained report; all numbered statements are proved below and numerically checked in `verify.py` (output in `verification_output.txt`). No claim of priority is made; see `references.md` for the separation between classical ingredients and results derived here.

## 0. Scope, setting and main message

This report works in **discrete Riemannian geometry**: a finite undirected simple graph $G=(V,E)$ is regarded as a finite discrete geometry whose Laplace operator is the combinatorial graph Laplacian $L$. For real orders $s>0$ we study the spectral fractional Laplacian

$$L^s:=\sum_{j=1}^{n-1}\lambda_j^s\,\phi_j\phi_j^{\mathsf T},$$

where $0=\lambda_0<\lambda_1\le\cdots\le\lambda_{n-1}$ and $\phi_0,\dots,\phi_{n-1}$ are an orthonormal eigenbasis of $L$, with the convention $0^s=0$. No boundary conditions are imposed: the finite-dimensional Hilbert space is $\mathbb R^V$ with the standard inner product, and $L\mathbf 1=0$ expresses the natural no-flux (Kirchhoff/Neumann) condition at all vertices. In the cycle-to-circle comparison we also use the periodic circle $\mathbb T=\mathbb R/\mathbb Z$ and the spectral fractional periodic Laplacian on $L^2(\mathbb T)$. All inner products in this report are positive definite (Euclidean/discrete Riemannian, with no Lorentzian signature); no bundle structure occurs in this direction.

The central conclusions are:

1. **Exact Markov regime $0<s\le 1$.** For every connected graph and every $0<s<1$, $L^s$ is a *complete weighted graph Laplacian* with strictly positive conductances between every pair of distinct vertices (Theorem 3.1). At $s=1$ it reduces to the ordinary nearest-neighbour Laplacian.
2. **Sharp failure above order $1$, with a unique connected exception.** For every connected non-complete graph, the off-diagonal entry of $L^s$ at a pair of vertices at graph distance $2$ is strictly positive for $s>1$ sufficiently close to $1$ and also at $s=2$; hence the maximum principle and positivity of the semigroup $e^{-tL^s}$ fail (Theorem 3.3). For complete graphs $K_n$, $L^s=n^{s-1}L$ for all $s>0$, so $K_n$ is the only connected graph whose spectral fractional Laplacian is a Markov generator for every $s>0$.
3. **Fractional matrix–tree and zeta formulas.** Any cofactor of $L^s$ equals $n^{s-1}\tau(G)^s$, where $\tau(G)$ is the number of spanning trees, and the graph spectral zeta function satisfies $\zeta_{G,s}'(0)=-s\log(n\tau(G))$ (Theorem 3.6). For $0<s\le 1$ this cofactor is the total conductance of spanning trees in the weighted complete graph defined by $L^s$; off $s=1$ it is generally not an integer.
4. **A fractional resistance metric for every order $s>0$.** Even when $L^s$ is not a Markov generator ($s>1$), the quantity
   $R_s(u,v)=\langle e_u-e_v,(L^s)^+(e_u-e_v)\rangle$
   is the square of a Euclidean metric on $V$ (Theorem 3.8).
5. **A new order threshold at $s=\frac32$ on long cycles.** For the cycle $C_N$ and adjacent vertices,
   $$
   R_s^{C_N}(1)=\frac{4^{1-s}}{N}\sum_{j=1}^{N-1}\sin^{2-2s}\!\left(\frac{\pi j}{N}\right).
   $$
   As $N\to\infty$ it has a finite limit for $0<s<\frac32$, grows like $\pi^{-1}\log N$ at $s=\frac32$, and grows like $N^{2s-3}$ for $s>\frac32$ with an explicit constant (Theorem 3.9).
6. **Cycle-to-circle spectral discrepancy.** Under the scaling $N^2L_{C_N}$ that converges to the periodic second derivative, low Fourier modes of the scaled fractional operator converge to the continuum fractional Laplacian with exact relative error $\bigl(\frac{\sin(\pi k/N)}{\pi k/N}\bigr)^{2s}=1-O(N^{-2})$, while at grid frequency $k\sim N/4$ the relative ratio tends to $(8/\pi^2)^s\ne1$ for every $s>0$ (Theorem 3.10).

All proofs are elementary finite-dimensional spectral theory together with the classical matrix–tree theorem, resolvent positivity of irreducible $M$-matrices, and Riemann-sum analysis.

---

## 1. Definitions and conventions

### 1.1 Graph Laplacian and fractional powers

Let $G=(V,E)$ be a finite simple graph with $n=|V|\ge2$, degrees $d_v$, adjacency matrix $A$, degree matrix $D=\operatorname{diag}(d_v)$, and combinatorial Laplacian
$$L:=D-A.$$
Thus $L_{vv}=d_v$, $L_{uv}=-1$ if $\{u,v\}\in E$, and $L_{uv}=0$ otherwise. We always assume $G$ is connected unless explicitly stated. Then $L$ is real symmetric positive semidefinite, $\ker L=\operatorname{span}\{\mathbf1\}$, and its eigenvalues satisfy
$$0=\lambda_0<\lambda_1\le\cdots\le\lambda_{n-1}.$$
Let $\phi_0=\mathbf1/\sqrt n,\phi_1,\dots,\phi_{n-1}$ be an orthonormal eigenbasis.

For $s>0$ define the **spectral fractional graph Laplacian**
$$L^s:=\sum_{j=1}^{n-1}\lambda_j^s\,\phi_j\phi_j^{\mathsf T}. \tag{1.1}$$
Equivalently, $L^s=p_s(L)$ for the continuous function $p_s(0)=0$, $p_s(\lambda)=\lambda^s$ ($\lambda>0$). For later use we also set
$$L^0:=P:=I-\frac1n\mathbf1\mathbf1^{\mathsf T}, \tag{1.2}$$
the orthogonal projection onto $\mathbf1^\perp$; this is the continuous limit $L^s\to P$ as $s\downarrow0$.

We write $L\log L$ for the matrix obtained by applying $x\mapsto x\log x$ (with $0\log0:=0$) to the spectrum of $L$; similarly $(L^s)^+$ denotes the Moore–Penrose pseudoinverse of $L^s$.

### 1.2 Weighted graph Laplacians, Markov generators and the maximum principle

A real symmetric $n\times n$ matrix $M$ is a **weighted graph Laplacian** (equivalently, the negative of a Markov generator) if
$$M\mathbf1=0 \qquad\text{and}\qquad M_{uv}\le0\quad(u\ne v). \tag{1.3}$$
Then $c(u,v):=-M_{uv}\ge0$ are conductances, $M_{uu}=\sum_{v\ne u}c(u,v)$, and $M$ is the Laplacian of a weighted graph on $V$ (allowing zero conductances). If $M_{uv}<0$ for all $u\ne v$, we say that $M$ is a **complete strictly positive weighted graph Laplacian**.

We shall use the following precise versions of the maximum principle and positivity:

* **(MP)** For every $f\in\mathbb R^V$ and every vertex $v$ at which $f$ attains its global maximum, $(Mf)(v)\ge0$.
* **(SP)** The semigroup $e^{-tM}$ has nonnegative entries for all $t\ge0$.

### 1.3 Fractional resistance, spanning trees and zeta

For connected $G$ and $s>0$, define
$$R_s(u,v):=(e_u-e_v)^{\mathsf T}(L^s)^+(e_u-e_v),\qquad d_s(u,v):=\sqrt{R_s(u,v)}. \tag{1.4}$$
Here $e_u$ is the standard basis vector at $u$. For $s=1$, $R_1$ is the classical effective resistance (Klein–Randič); for general $s>0$ we call it the **fractional resistance** of order $s$.

Let $\tau(G)$ be the number of spanning trees of $G$. We use the standard normalized spectral zeta function
$$\zeta_{G,s}(z):=\sum_{j=1}^{n-1}(\lambda_j^s)^{-z}=\sum_{j=1}^{n-1}\lambda_j^{-sz},\qquad z\in\mathbb C. \tag{1.5}$$
It is an entire function of $z$ because the sum is finite.

### 1.4 Cycles and their continuum comparison

For $N\ge3$, let $C_N$ be the cycle graph with vertices $j\in\mathbb Z/N\mathbb Z$ and edges $\{j,j+1\}$. Its eigenvalues and orthonormal eigenvectors are
$$\lambda_{N,j}=4\sin^2\!\left(\frac{\pi j}{N}\right),\qquad
\phi_{N,j}(m)=\frac1{\sqrt N}e^{2\pi i jm/N},\qquad j=0,\dots,N-1. \tag{1.6}$$
To compare with the unit circle $\mathbb T=\mathbb R/\mathbb Z$, place vertex $j$ at $x_j=j/N$, and let
$$\mathcal L_N:=N^2L_{C_N} \tag{1.7}$$
be the rescaled finite-difference Laplacian. Its $s$-th power is $\mathcal L_N^s=N^{2s}L_{C_N}^s$. On $L^2(\mathbb T)$ the periodic fractional Laplacian $(-\Delta_{\mathbb T})^s$ is defined by the Fourier multiplier $(2\pi k)^{2s}$ on $e^{2\pi ikx}$, $k\in\mathbb Z$. The discrete eigenvector $\phi_{N,k}$ corresponds to the trigonometric mode $e^{2\pi ikx}$ under trigonometric interpolation at the grid.

---

## 2. Basic lemmas

### Lemma 2.1 (Resolvent positivity and three equivalent formulations)

Let $G$ be connected and $t>0$. Then every entry of $(L+tI)^{-1}$ is strictly positive.

For a real symmetric matrix $M$ with $M\mathbf1=0$, the following are equivalent:
$$\text{(i) }M_{uv}\le0\ \ (u\ne v);\qquad
\text{(ii) (MP) holds for }M;\qquad
\text{(iii) (SP) holds for }M.$$

**Proof.** Put $A_t=L+tI$. To prove inverse positivity, fix $u\in V$ and let $x=A_t^{-1}e_u$. Let $v$ be a vertex where $x_v$ is minimal. Since
$$(A_tx)(v)=t x_v+(Lx)(v)=t x_v+\sum_{w\sim v}(x_v-x_w),$$
and $x_v-x_w\le0$ for all neighbours $w$ of $v$, one has $t x_v\le e_u(v)$.

If $v=u$, then $(Lx)(u)\le0$, hence $1=t x_u+(Lx)(u)\le t x_u$, so $x_u\ge1/t>0$; by minimality, $x_w\ge x_u>0$ for all $w$.

If $v\ne u$, then $0=t x_v+(Lx)(v)\le t x_v$, so $x_v\ge0$. If $x_v=0$, then $0=t x_v+(Lx)(v)=(Lx)(v)\le0$ forces $(Lx)(v)=0$; because every summand $x_v-x_w\le0$ and their sum is $0$, all neighbours of $v$ satisfy $x_w=x_v=0$. Repeating this along the connected graph gives $x\equiv0$, contradicting $(A_tx)(u)=1$. Hence $x_v>0$, and by minimality $x_w\ge x_v>0$ for all $w$.

Thus $A_t^{-1}e_u>0$ entrywise. By symmetry of $A_t^{-1}$, all entries are positive.

For the equivalence: (i) implies (ii), because if $f$ has a maximum at $v$, then
$$(Mf)(v)=\sum_{u\ne v}M_{vu}(f_u-f_v)\ge0.$$
Conversely, assume (ii). Fix distinct $u,v$ and choose $f$ with $f_v=1$, $f_u=0$, and $f_w=1$ for $w\notin\{u,v\}$. Then $v$ is a maximum point and $(Mf)(v)=M_{vu}(0-1)=-M_{vu}\ge0$, so $M_{vu}\le0$, proving (i).
To link (iii), if (i) holds choose $\varepsilon>0$ so small that $I-\varepsilon M$ has nonnegative entries (its off-diagonals are $-\varepsilon M_{uv}\ge0$, and its diagonal entries $1-\varepsilon M_{vv}\ge0$ for $\varepsilon$ small). Since $I-\varepsilon M$ has nonnegative entries, $(I-\varepsilon M)^k\ge0$ for every $k\ge0$, and hence
$$e^{-tM}=\lim_{k\to\infty}\left(I-\frac tk M\right)^k\ge0$$
for every $t\ge0$. Conversely, if (iii) holds, then for $u\ne v$ the function $t\mapsto(e^{-tM})_{uv}$ is nonnegative on $[0,\infty)$ and vanishes at $0$; its right derivative at $0$ is $-M_{uv}\ge0$. Hence $M_{uv}\le0$. $\square$

### Lemma 2.2 (Subordination representation)

For every $0<s<1$,
$$L^s=\frac{\sin(\pi s)}{\pi}\int_0^\infty t^{s-1}L(L+tI)^{-1}\,dt. \tag{2.1}$$
Moreover, if $u\ne v$ and $h_{uv}(t):=(L+tI)^{-1}_{uv}$, then
$$(L^s)_{uv}=-\frac{\sin(\pi s)}{\pi}\int_0^\infty t^s h_{uv}(t)\,dt. \tag{2.2}$$

**Proof.** For $x\ge0$ and $0<s<1$, the Beta integral gives
$$x^s=\frac{\sin(\pi s)}{\pi}\int_0^\infty \frac{x}{x+t}\,t^{s-1}\,dt.$$
For bounded self-adjoint matrices this yields (2.1) by the functional calculus; the integral converges in norm near $0$ because $\|L(L+tI)^{-1}\|\le1$ and $t^{s-1}$ is integrable, and near $\infty$ because $\|L(L+tI)^{-1}\|\le C/t$ while $t^{s-2}$ is integrable for $s<1$. For $u\ne v$, the identity $L(L+tI)^{-1}=I-t(L+tI)^{-1}$ gives $L(L+tI)^{-1}_{uv}=-t h_{uv}(t)$, which proves (2.2). $\square$

---

## 3. Main results and proofs

### Theorem 3.1 (Order $0<s<1$: complete positive conductances and Markov property)

Let $G$ be connected with $n\ge2$.

1. For every $0<s<1$, $L^s$ is a complete strictly positive weighted graph Laplacian: for all $u\ne v$,
   $$(L^s)_{uv}<0, \qquad c_s(u,v):=-(L^s)_{uv}=\frac{\sin(\pi s)}{\pi}\int_0^\infty t^s (L+tI)^{-1}_{uv}\,dt>0. \tag{3.1}$$
2. Consequently $e^{-tL^s}$ is a positivity-preserving Markov semigroup for all $t\ge0$, and (MP) holds:
   $$f(v)=\max_{w\in V}f(w)\quad\Longrightarrow\quad (L^s f)(v)\ge0. \tag{3.2}$$
3. For $s=1$, $L^1=L$ is the ordinary nearest-neighbour Laplacian: off-diagonal entries are $-1$ on edges and $0$ on non-edges; (MP) and (SP) hold; if $G$ is not complete, the support of $L$ is not complete.

**Proof.** By Lemma 2.1, $h_{uv}(t)=(L+tI)^{-1}_{uv}>0$ for all $t>0$ when $u\ne v$. Formula (2.2) therefore gives $(L^s)_{uv}<0$. Row sums vanish because $L^s\mathbf1=0$; hence $L^s$ is a weighted graph Laplacian with all conductances $c_s(u,v)>0$. The maximum principle follows from Lemma 2.1, and positivity of $e^{-tL^s}$ likewise. The statement at $s=1$ is the definition of $L$. $\square$

### Lemma 3.2 (Derivative at order $1$ for non-adjacent pairs)

Let $u\ne v$ be non-adjacent vertices ($L_{uv}=0$). Then
$$(L\log L)_{uv}=\int_0^\infty t\,(L+tI)^{-1}_{uv}\,dt>0. \tag{3.3}$$

**Proof.** Let $h(t)=h_{uv}(t)=(L+tI)^{-1}_{uv}$.
As $t\to0^+$, the spectral decomposition of $L$ gives
$$h(t)=\frac1{nt}+L^+_{uv}+O(t), \tag{3.4}$$
because the constant eigenvector contributes $(1/t)\phi_0(u)\phi_0(v)=1/(nt)$, while the complement resolvent is analytic at $0$.
As $t\to\infty$,
$$(L+tI)^{-1}=t^{-1}I-t^{-2}L+t^{-3}L^2+O(t^{-4}). \tag{3.5}$$
Since $u\ne v$, the $t^{-1}I$ and $t^{-2}L$ terms contribute $0$ to the $(u,v)$-entry; thus
$$h(t)=L^2_{uv}\,t^{-3}+O(t^{-4})\qquad(t\to\infty). \tag{3.6}$$

Let $c(s):=\sin(\pi s)/\pi$ and
$$I(s):=\int_0^\infty t^s h(t)\,dt.$$
By (3.4) and (3.6), $I(s)$ converges absolutely and is differentiable for $0<s<2$, with $I(1)=\int_0^\infty t h(t)\,dt$ and $I'(1)=\int_0^\infty t\log t\,h(t)\,dt$ finite. For $0<s<1$, (2.2) gives $(L^s)_{uv}=-c(s)I(s)$. Both sides extend differentiably to $s=1$. Since $c(1)=0$ and $c'(1)=\cos\pi=-1$, differentiating at $s=1$ yields
$$\left.\frac{d}{ds}\right|_{s=1}(L^s)_{uv}
=-c'(1)I(1)-c(1)I'(1)=I(1).$$
On the other hand, by the spectral functional calculus (with $0\log0:=0$),
$\left.\frac{d}{ds}\right|_{s=1}L^s=L\log L$.
Thus $(L\log L)_{uv}=I(1)>0$ by Lemma 2.1. $\square$

### Theorem 3.3 (Sharp breakdown above order $1$; classification of complete graphs)

Let $G$ be connected with $n\ge2$.

1. Assume $G$ is not complete. Then there exist non-adjacent vertices $u,v$ at graph distance $2$, and:
   - $(L\log L)_{uv}>0$;
   - there exists $\delta>0$ such that $(L^s)_{uv}>0$ for every $s\in(1,1+\delta)$;
   - at $s=2$, $(L^2)_{uv}=c_{uv}$, the number of common neighbours of $u$ and $v$, which is at least $1$.
   In particular, for $s\in(1,1+\delta)$ and for $s=2$, $L^s$ is not a weighted graph Laplacian: (MP) fails, and $e^{-tL^s}$ has negative entries for small $t>0$.
2. If $G=K_n$ is complete, then for every $s>0$
   $$L^s=n^{s-1}L, \tag{3.7}$$
   whose off-diagonal entries are $-n^{s-1}<0$ and diagonal entries $n^{s-1}(n-1)>0$. Hence $L^s$ is a complete weighted graph Laplacian, (MP) holds, and
   $$(e^{-tL^s})_{uv}=
   \begin{cases}
   \dfrac1n+e^{-tn^s}\left(1-\dfrac1n\right),&u=v,\\[1.2ex]
   \dfrac1n\left(1-e^{-tn^s}\right),&u\ne v,
   \end{cases}
   \qquad t\ge0. \tag{3.8}$$
3. Consequently, a connected graph $G$ has the property that $L^s$ is a weighted graph Laplacian for all $s>0$ if and only if $G$ is complete.

**Proof.** (1) Since $G$ is connected and not complete, it has diameter at least $2$. Choose a shortest path $v_0,v_1,\dots,v_\ell$ of length $\ell\ge2$ between two vertices; then $u=v_0$ and $v=v_2$ are non-adjacent (otherwise a shorter path exists) and have the common neighbour $v_1$. Thus $u\ne v$ are non-adjacent and $L_{uv}=0$.

By Lemma 3.2, $(L\log L)_{uv}>0$. On the finite spectrum, the function $s\mapsto L^s$ is differentiable at $s=1$ (for the zero eigenvalue the derivative is $0$ because $x\log x\to0$ as $x\downarrow0$). Hence
$$L^s=L+(s-1)L\log L+O((s-1)^2)\qquad(s\to1).$$
Taking the $(u,v)$ entry and using $L_{uv}=0$ gives
$$(L^s)_{uv}=(s-1)(L\log L)_{uv}+O((s-1)^2),$$
which is positive for all sufficiently small $s-1>0$.

At $s=2$,
$$(L^2)_{uv}=\sum_{w\in V}L_{uw}L_{wv}.$$
Because $u,v$ are non-adjacent, the terms $w=u$ and $w=v$ vanish; for $w\notin\{u,v\}$ the product equals $1$ if $w$ is adjacent to both $u$ and $v$, and $0$ otherwise. Hence $(L^2)_{uv}=c_{uv}\ge1$.

If $M=L^s$ has a positive off-diagonal entry $M_{uv}>0$, then (i) of Lemma 2.1 fails, hence (MP) and (SP) fail. Explicitly, for $e^{-tM}$: its $(u,v)$-entry equals $-tM_{uv}+O(t^2)<0$ for small $t>0$. For (MP), see the explicit counterexample in Example 3.4 below.

(2) For $K_n$, $A=J-I$ and $D=(n-1)I$, so
$L=(n-1)I-(J-I)=nI-J=n(I-\frac1nJ)$.
The matrix $I-\frac1nJ$ has eigenvalues $1$ on $\mathbf1^\perp$ and $0$ on $\mathbf1$. Therefore every eigenvalue of $L$ on $\mathbf1^\perp$ is $n$, and
$L^s=n^s(I-\frac1nJ)=n^{s-1}L$. Formula (3.8) follows by exponentiating: $L^s$ has eigenvalue $0$ on constants and $n^s$ on $\mathbf1^\perp$, so $e^{-tL^s}=\frac1nJ+e^{-tn^s}(I-\frac1nJ)$.

(3) Combine (1) and (2). $\square$

### Example 3.4 (Exact threshold on the path $P_3$, and an explicit failure of the maximum principle)

Let $G=P_3$ with vertices $1-2-3$. Its Laplacian has eigenvalues $0,1,3$ with orthonormal eigenvectors $(1,1,1)/\sqrt3$, $(1,0,-1)/\sqrt2$, $(1,-2,1)/\sqrt6$. Hence, for every $s>0$,
$$L^s=
\begin{pmatrix}
\frac12+\frac{3^{s-1}}2 & -3^{s-1} & \frac{3^{s-1}-1}{2}\\[1ex]
-3^{s-1} & 2\cdot3^{s-1} & -3^{s-1}\\[1ex]
\frac{3^{s-1}-1}{2} & -3^{s-1} & \frac12+\frac{3^{s-1}}2
\end{pmatrix}. \tag{3.9}$$
The only possibly positive off-diagonal entry is $(1,3)$ and
$$(L^s)_{13}=\frac{3^{s-1}-1}{2}\begin{cases}<0,&0<s<1,\\=0,&s=1,\\>0,&s>1.\end{cases}$$
Thus $L^s$ is a weighted graph Laplacian on $P_3$ **iff** $0<s\le1$.

For $s>1$ an explicit maximum-principle counterexample is
$f=(1,1,0)^{\mathsf T}$, whose maximum is $1$ at vertices $1$ and $2$, while
$$(L^s f)_1=(L^s)_{11}+(L^s)_{12}
=\left(\frac12+\frac{3^{s-1}}2\right)-3^{s-1}
=\frac{1-3^{s-1}}2<0. \tag{3.10}$$
At $s=2$ this equals $-1$, agreeing with $(L^2)_{13}=1$.

### Proposition 3.5 (Locality/bandwidth dichotomy)

Let $G$ be connected.

1. If $0<s<1$, then $(L^s)_{uv}<0$ for every pair $u\ne v$; the fractional Laplacian is **dense (complete)**, i.e. has infinite propagation range.
2. For $s=1$, off-diagonal support is exactly the edge set (nearest-neighbour propagation).
3. For every integer $k\ge1$,
   $$(L^k)_{uv}=0\qquad\text{whenever }\operatorname{dist}_G(u,v)>k. \tag{3.11}$$
   Thus integer-order graph fractional Laplacians are banded with finite propagation radius at most $k$.

**Proof.** (1) is Theorem 3.1(1), and (2) is the definition of $L$. For (3), each factor $L$ in the product $L^k$ has nonzero entries only at pairs at distance $0$ or $1$. Expanding the matrix product as a sum over sequences $u=w_0,w_1,\dots,w_k=v$ with each consecutive pair equal or adjacent, every nonzero product requires $\operatorname{dist}_G(u,v)\le k$ (each step moves along at most one edge; stays are allowed because of the diagonal). Hence the entry vanishes outside the closed $k$-ball. $\square$

### Theorem 3.6 (Fractional matrix–tree theorem and fractional zeta function)

Let $G$ be connected with $n$ vertices and $\tau(G)$ spanning trees, and let $s>0$.

1. Every principal cofactor of $L^s$ equals
   $$\det\bigl((L^s)_{\hat i\,\hat i}\bigr)=n^{s-1}\tau(G)^s \qquad(i\text{ arbitrary}); \tag{3.12}$$
   here $(M)_{\hat i\,\hat i}$ denotes the matrix obtained by deleting row $i$ and column $i$ (all cofactors agree by symmetry).
2. If $0<s\le1$, then $n^{s-1}\tau(G)^s$ is the total conductance of spanning trees in the weighted complete graph with conductances $c_s(u,v)=-(L^s)_{uv}$ of (3.1):
   $$n^{s-1}\tau(G)^s=\sum_{T\text{ spanning tree}}\prod_{\{u,v\}\in T}c_s(u,v). \tag{3.13}$$
3. For the zeta function (1.5),
   $$\zeta_{G,s}'(0)=-s\log\bigl(n\tau(G)\bigr),\qquad
   \det{}' L^s:=e^{-\zeta_{G,s}'(0)}=(n\tau(G))^s. \tag{3.14}$$

**Proof.** By the matrix–tree theorem for $L$ (Kirchhoff), the product of the nonzero eigenvalues is
$$\prod_{j=1}^{n-1}\lambda_j=n\,\tau(G). \tag{3.15}$$
The nonzero eigenvalues of $L^s$ are $\lambda_1^s,\dots,\lambda_{n-1}^s$, so their product is $(\prod_j\lambda_j)^s=(n\tau(G))^s$.

For any symmetric matrix $M$ with $M\mathbf1=0$ and rank $n-1$, all principal cofactors are equal and their common value is $\frac1n$ times the product of the nonzero eigenvalues. Indeed, $\operatorname{adj}(M)$ has columns and rows in $\ker M=\operatorname{span}\{\mathbf1\}$, so $\operatorname{adj}(M)=c\,\mathbf1\mathbf1^{\mathsf T}$; comparing the coefficient of $t$ in $\det(tI+M)=t\prod_{j=1}^{n-1}(t+\lambda_j)$ gives $n c=\prod_{j=1}^{n-1}\lambda_j$. Applying this to $M=L^s$ gives (3.12).

For $0<s\le1$, $L^s$ is a weighted graph Laplacian with nonnegative conductances by Theorem 3.1 and $s=1$. The weighted matrix–tree theorem identifies its cofactor with the sum over spanning trees of the products of conductances, which is (3.13). Finally, from (1.5),
$$\zeta_{G,s}'(0)=\sum_{j=1}^{n-1}\frac{d}{dz}\Big|_{z=0}\lambda_j^{-sz}
=-s\sum_{j=1}^{n-1}\log\lambda_j
=-s\log\prod_{j=1}^{n-1}\lambda_j
=-s\log(n\tau(G)),$$
proving (3.14). $\square$

### Remark 3.7 (Exact examples of fractional tree weights)

* For $K_n$, $\tau(K_n)=n^{n-2}$, so $n^{s-1}\tau(K_n)^s=n^{(n-1)s-1}$.
* For $C_N$, $\tau(C_N)=N$, so $n^{s-1}\tau(C_N)^s=N^{2s-1}$. For $N=4$, $\tau(C_4)=4$ and the fractional cofactor at $s=2$ is $64$, while at $s=1/2$ it is $4^{0}=1$; at $s=1$ both give $4$.
* For $P_3$ ($n=3$, $\tau=1$), the formula gives $3^{s-1}$. At $s=1$ it is $1$, at $s=1/2$ it is $1/\sqrt3\notin\mathbb Z$, and at $s=2$ it is $3$ (an accidental integer).

### Theorem 3.8 (Fractional resistance is a metric for every $s>0$)

Let $G$ be connected and $s>0$. Define $R_s$ by (1.4). Then:

1. $R_s(u,v)>0$ for $u\ne v$, $R_s(u,u)=0$, and $d_s=\sqrt{R_s}$ is a metric on $V$.
2. In fact $d_s$ is Euclidean: the vectors
   $$\Psi_s(u):=\bigl(\lambda_1^{-s/2}\phi_1(u),\dots,\lambda_{n-1}^{-s/2}\phi_{n-1}(u)\bigr)\in\mathbb R^{n-1} \tag{3.16}$$
   satisfy $R_s(u,v)=\|\Psi_s(u)-\Psi_s(v)\|_2^2$. Thus
   $$R_s(u,v)=\sum_{j=1}^{n-1}\lambda_j^{-s}\bigl(\phi_j(u)-\phi_j(v)\bigr)^2. \tag{3.17}$$
3. If $0<s\le1$, $R_s$ is the effective resistance of the weighted complete graph with conductances (3.1). This interpretation as an electrical resistance requires positivity of conductances and is lost for $s>1$, but the metric property survives.
4. For all $u\ne v$, $\lim_{s\downarrow0}R_s(u,v)=2$.
5. On the complete graph $K_n$,
   $$R_s(u,v)=\frac{2}{n^s}\quad(u\ne v),\qquad d_s(u,v)=\sqrt2\,n^{-s/2}. \tag{3.18}$$
6. On the cycle $C_N$, with $d=\operatorname{dist}_{C_N}(u,v)$ (taking $1\le d\le N/2$),
   $$R_s^{C_N}(d)=\frac1N\sum_{j=1}^{N-1}
   \frac{4\sin^2(\pi jd/N)}{\bigl(4\sin^2(\pi j/N)\bigr)^s}. \tag{3.19}$$
   In particular $R_1^{C_N}(d)=d(N-d)/N$ (the classical cycle effective resistance).

**Proof.** Since $L^s\mathbf1=0$ and $\lambda_j>0$ for $j\ge1$, the pseudoinverse is
$$(L^s)^+=\sum_{j=1}^{n-1}\lambda_j^{-s}\phi_j\phi_j^{\mathsf T}.$$
For $e_u-e_v$, which is orthogonal to $\mathbf1$, formula (3.17) follows. Hence $R_s(u,v)=\|\Psi_s(u)-\Psi_s(v)\|^2$. If $R_s(u,v)=0$, then $\phi_j(u)=\phi_j(v)$ for all $j\ge1$; since also $e_u-e_v$ is orthogonal to $\phi_0=\mathbf1/\sqrt n$, expansion in the orthonormal basis gives $e_u-e_v=0$, i.e. $u=v$. Symmetry, positivity and the triangle inequality are therefore immediate from the Euclidean norm. Part (3) follows from Theorem 3.1 and the definition of effective resistance of a weighted graph. For (4), as $s\downarrow0$, $\lambda_j^{-s}\to1$, so $(L^s)^+\to\sum_{j=1}^{n-1}\phi_j\phi_j^{\mathsf T}=I-\frac1nJ$; then $(e_u-e_v)^{\mathsf T}(I-\frac1nJ)(e_u-e_v)=2$. Part (5) follows because on $K_n$, $L^s=n^{s-1}L=n^s(I-J/n)$, so $(L^s)^+=n^{-s}(I-J/n)$ and $R_s(u,v)=n^{-s}\|e_u-e_v\|^2=2n^{-s}$. Part (6) is the spectral sum (3.17) using (1.6); the $s=1$ formula is the standard effective resistance of the unit cycle. $\square$

### Theorem 3.9 (Sharp continuum-size threshold at order $s=\frac32$ for cycles)

For $N\ge3$ and adjacent vertices of $C_N$, formula (3.19) with $d=1$ simplifies to
$$R_s^N(1)=\frac{4^{1-s}}{N}\sum_{j=1}^{N-1}\sin^{2-2s}\!\left(\frac{\pi j}{N}\right). \tag{3.20}$$
Let $R_s^\infty(d):=\lim_{N\to\infty}R_s^{C_N}(d)$ for fixed integer $d\ge1$ whenever the limit exists. Then:

1. If $0<s<\frac32$, the limit exists and
   $$R_s^\infty(d)=\frac{4^{1-s}}{\pi}\int_0^\pi\frac{\sin^2(dx)}{\sin^{2s}x}\,dx. \tag{3.21}$$
   For $d=1$ this evaluates to
   $$R_s^\infty(1)=\frac{4^{1-s}\sqrt\pi\,\Gamma\!\left(\frac{3-2s}{2}\right)}{\pi\,\Gamma(2-s)}. \tag{3.22}$$
   At $s=1$ it equals $1$ (and $R_1^\infty(d)=d$), and as $s\downarrow0$ it tends to $2$ for every $d\ge1$.
2. At the critical order $s=\frac32$,
   $$R_{3/2}^N(1)=\frac{\log N+\gamma+\log(2/\pi)}{\pi}+o(1), \tag{3.23}$$
   where $\gamma$ is the Euler–Mascheroni constant.
3. If $s>\frac32$,
   $$R_s^N(1)\sim
   2\,4^{1-s}\pi^{2-2s}\,\zeta(2s-2)\,N^{2s-3}
   \qquad(N\to\infty), \tag{3.24}$$
   where $\zeta$ is the Riemann zeta function.
4. At $s=2$ this is exact:
   $$R_2^N(1)=\frac{N^2-1}{12N}. \tag{3.25}$$

**Proof.** For $d=1$, the numerator in (3.19) is $4\sin^2(\pi j/N)=\lambda_{N,j}$, so (3.20) follows.

1. Let $p=2-2s>-1$ when $s<\frac32$. The function $x\mapsto\sin^p x$ is integrable on $(0,\pi)$ (near $0$ and $\pi$ it behaves like $x^p$ and $(\pi-x)^p$). The standard convergence of Riemann sums for an integrable function on a bounded interval gives
   $$\frac1N\sum_{j=1}^{N-1}\sin^p\!\left(\frac{\pi j}{N}\right)\longrightarrow\frac1\pi\int_0^\pi\sin^p x\,dx.$$
   Multiplying by $4^{1-s}$ proves (3.21) (the same argument applies to general fixed integer $d$, since $\sin^2(dx)$ vanishes quadratically at $0$ and at $\pi$ for integer $d$). The Beta integral
   $$\int_0^\pi\sin^{2-2s}x\,dx=\sqrt\pi\,\frac{\Gamma\!\left(\frac{3-2s}{2}\right)}{\Gamma(2-s)}$$
   gives (3.22). The values at $s=1$ and $s\downarrow0$ follow directly from (3.21); alternatively $R_1^\infty(d)=d$ is the limit of $d(N-d)/N$, and at $s\downarrow0$ the integrand is $\sin^2(dx)$ whose integral is $\pi/2$, times $4/\pi$ gives $2$.

2. At $s=\frac32$, (3.20) gives
   $$R_{3/2}^N(1)=\frac{1}{2N}\sum_{j=1}^{N-1}\csc\!\left(\frac{\pi j}{N}\right).$$
   By symmetry $j\leftrightarrow N-j$, putting $m=\lfloor (N-1)/2\rfloor$ gives
   $$\frac1N\sum_{j=1}^{N-1}\csc\!\left(\frac{\pi j}{N}\right)
   =\frac{2}{N}\sum_{j=1}^{m}\csc\!\left(\frac{\pi j}{N}\right)+O(1/N);$$
   for $N$ even the unpaired middle term is $\csc(\pi/2)=1$.
   Using $\csc x=\frac1x+r(x)$ with $r$ bounded on $(0,\pi/2]$,
   $$\frac{2}{N}\sum_{j=1}^{m}\csc\!\left(\frac{\pi j}{N}\right)
   =\frac{2}{\pi}H_m+\frac{2}{N}\sum_{j=1}^{m}r\!\left(\frac{\pi j}{N}\right)
   =\frac{2}{\pi}\bigl(\log N-\log2+\gamma\bigr)
   +\frac{2}{\pi}\int_0^{\pi/2}r(x)\,dx+o(1).$$
   Here $r(x)=\csc x-1/x$ and
   $$\int_0^{\pi/2}r(x)\,dx
   =\lim_{\varepsilon\downarrow0}\left[\log\tan\frac x2-\log x\right]_\varepsilon^{\pi/2}
   =\log\frac4\pi.$$
   Therefore
   $$R_{3/2}^N(1)=\frac12\left[\frac{2}{\pi}\log N+\frac{2}{\pi}(\gamma-\log2)+\frac{2}{\pi}\log\frac4\pi+o(1)\right]
   =\frac{\log N+\gamma+\log(2/\pi)}{\pi}+o(1).$$
3. Let $p=2-2s<-1$. With $M=\lfloor (N-1)/2\rfloor$ and symmetry,
   $$R_s^N(1)=\frac{2\,4^{1-s}}{N}\sum_{j=1}^{M}\sin^p\!\left(\frac{\pi j}{N}\right)+O(N^{-1}).$$
   For $0<x\le\pi/2$ we have $\sin x\ge 2x/\pi$, so
   $$[N\sin(\pi j/N)]^p\le (2j)^p,$$
   and $\sum_{j\ge1}j^p<\infty$ because $p<-1$. Moreover, for fixed $j$, $N\sin(\pi j/N)\to\pi j$ as $N\to\infty$. Since $3-2s=1+p$, we may write
   $$N^{3-2s}R_s^N(1)
   =2\,4^{1-s}\sum_{j=1}^{M}\bigl[N\sin(\pi j/N)\bigr]^p+o(1).$$
   Dominated convergence gives
   $$\lim_{N\to\infty}N^{3-2s}R_s^N(1)
   =2\,4^{1-s}\sum_{j=1}^\infty(\pi j)^p
   =2\,4^{1-s}\pi^p\zeta(-p)
   =2\,4^{1-s}\pi^{2-2s}\zeta(2s-2),$$
   which is (3.24).
4. At $s=2$, (3.20) yields
   $$R_2^N(1)=\frac{1}{4N}\sum_{j=1}^{N-1}\csc^2\!\left(\frac{\pi j}{N}\right).$$
   The classical identity $\sum_{j=1}^{N-1}\csc^2(\pi j/N)=(N^2-1)/3$ gives (3.25); alternatively (3.24) gives the leading $N/12$, and the exact identity sharpens it. $\square$

### Theorem 3.10 (Cycle-to-circle spectral consistency and its high-frequency obstruction)

Let $1\le k<N/2$ and identify vertex $j$ with $x_j=j/N\in\mathbb T$. The scaled operator $\mathcal L_N=N^2L_{C_N}$ has eigenvalues $N^2\lambda_{N,k}$, so its fractional power has eigenvalues
$$\mu_{N,s}(k):=\bigl[N^2\lambda_{N,k}\bigr]^s
=\left[4N^2\sin^2\!\left(\frac{\pi k}{N}\right)\right]^s. \tag{3.26}$$
For fixed $k$ and $N\to\infty$,
$$\frac{\mu_{N,s}(k)}{(2\pi k)^{2s}}
=\left(\frac{\sin(\pi k/N)}{\pi k/N}\right)^{2s}
=1-\frac{s}{3}\left(\frac{\pi k}{N}\right)^2+O(N^{-4}), \tag{3.27}$$
while the continuum periodic fractional Laplacian has eigenvalue $(2\pi k)^{2s}$ on $e^{2\pi ikx}$.

At high grid frequency $k_N=\lfloor N/4\rfloor$ (for $N$ divisible by $4$, $k_N=N/4$),
$$\lim_{N\to\infty}\frac{\mu_{N,s}(N/4)}{(2\pi (N/4))^{2s}}
=\left(\frac{8}{\pi^2}\right)^s\ne1\qquad\text{for every }s>0. \tag{3.28}$$
At the Nyquist frequency $k=N/2$ ($N$ even), the analogous limit is $(4/\pi^2)^s\ne1$.

**Proof.** Formula (1.6) gives $\lambda_{N,k}=4\sin^2(\pi k/N)$. Hence
$$\mu_{N,s}(k)=N^{2s}4^s\sin^{2s}(\pi k/N).$$
Dividing by $(2\pi k)^{2s}=4^s\pi^{2s}k^{2s}$ yields $(\sin(\pi k/N)/(\pi k/N))^{2s}$, proving (3.27) via the Taylor expansion $\sin x/x=1-x^2/6+O(x^4)$.

For $k=N/4$, $\sin(\pi/4)=\sqrt2/2$, so
$$\mu_{N,s}(N/4)=\left[4N^2\cdot\frac12\right]^s=(2N^2)^s,$$
while $(2\pi N/4)^{2s}=(\pi N/2)^{2s}$. Their ratio is
$$\frac{2^s N^{2s}}{(\pi/2)^{2s}N^{2s}}
=\left(\frac{2}{(\pi/2)^2}\right)^s
=\left(\frac{8}{\pi^2}\right)^s.$$
Since $8/\pi^2<1$, this is never $1$ for $s>0$. At $k=N/2$, $\sin(\pi/2)=1$ and the ratio is $(4/\pi^2)^s$. $\square$

### Corollary 3.11 (Exact fractional kernels on the two basic models)

1. For $K_n$ and all $s,t>0$ the heat kernel is (3.8).
2. For $C_N$ and all $s,t>0$,
   $$(e^{-tL_{C_N}^s})_{uv}
   =\frac1N\sum_{k=0}^{N-1}e^{-t(4\sin^2(\pi k/N))^s}e^{2\pi i k(u-v)/N}. \tag{3.29}$$
   In particular all row sums are $1$. For $N\ge4$ and $s>1$ sufficiently close to $1$, (3.29) has negative off-diagonal entries for small $t$ (Theorem 3.3 applied to the distance-$2$ pair). For $N=3$, the cycle $C_3=K_3$ is complete, so $L^s=3^{s-1}L$ remains a Markov generator for every $s>0$; no negative entry occurs.

Formula (3.29) follows directly from the spectral decomposition (1.6) and the definition of $L^s$.

---

## 4. Summary of sharp thresholds and graph-versus-continuum distinctions

| Order $s$ | Behaviour on a connected graph $G$ | Complete-graph exception |
|---|---|---|
| $s=0$ (limit) | $L^0=P=I-\frac1nJ$, off-diagonal $-1/n$, a complete weighted Laplacian; $R_0(u,v)=2$ | same |
| $0<s<1$ | Complete weighted Laplacian with strictly positive conductances (3.1); Markov semigroup; (MP) | same |
| $s=1$ | Ordinary nearest-neighbour graph Laplacian; local propagation | same |
| $s>1$ near $1$ | If $G$ not complete, positive off-diagonal entry at a distance-$2$ pair; (MP) and semigroup positivity fail | $K_n$: $L^s=n^{s-1}L$ remains Markov for all $s>0$ |
| $s=2$ | $L^2$ is a weighted Laplacian iff every connected component is complete | $K_n$ works |
| all $s>0$ | $R_s$ is a Euclidean metric on $V$; matrix-tree cofactor $n^{s-1}\tau(G)^s$ | constant resistance $2n^{-s}$ |

The cycle calculation adds a genuine **dimension/order threshold at $s=\frac32$** which has no counterpart at $s\le1$: on cycles of length $N$, the fractional resistance at adjacent vertices stays bounded as $N\to\infty$ for $s<\frac32$, diverges logarithmically at $s=\frac32$, and grows as $N^{2s-3}$ for $s>\frac32$. This is a discrete-geometric shadow of the passage from order $2s<3$ to order $2s\ge3$ in one dimension. The spectral comparison adds a second, finite-size discrepancy: low Fourier modes are consistent with the circle to relative order $N^{-2}$, but grid-frequency modes retain the factor $(8/\pi^2)^s\ne1$. Consequently, under the natural piecewise-constant grid embedding in $L^2$, no uniform operator-norm convergence on all grid data holds for any $s>0$; the spectral multipliers themselves converge pointwise on fixed modes but not uniformly.

---

## 5. Computational verification

The script `verify.py` uses NumPy/SciPy/mpmath and checks:

1. the exact formula (3.9) for $P_3$ and the maximum-principle counterexample (3.10);
2. strict negativity of all off-diagonal entries of $L^s$ for random connected graphs at $s\in\{0.2,0.5,0.8\}$;
3. the derivative identity (3.3) by comparing matrix logarithmic calculus with numerical quadrature for $P_3,C_4,C_5,C_7$;
4. positivity of $(L\log L)_{uv}$ at distance-$2$ pairs and positivity of $(L^{1+10^{-3}})_{uv}$ for random non-complete graphs;
5. the complete-graph identity (3.7) and semigroup formula (3.8);
6. the matrix-tree formula (3.12) and the zeta derivative identity (3.14);
7. the metric property of $d_s$ for orders up to $s=3$, including the non-Markov range $s>1$;
8. formulas (3.18), (3.19), the limit $R_s\to2$, the Beta limit (3.22), the critical asymptotics (3.23), the power law (3.24), and the exact formula (3.25);
9. the exact spectral ratio (3.27) and the high-frequency limits (3.28), together with row sums of the cycle heat kernel (3.29).

The saved output is `verification_output.txt`; every assertion passed.

---

## 6. Open points

1. **Full order classification above $1$.** We proved that every connected non-complete graph fails the weighted-Laplacian property in a right-neighbourhood of $s=1$ and at $s=2$, while complete graphs work for all $s>0$. The earlier suggestion that $(L^s)_{uv}>0$ at distance $2$ might hold for *every* $s>1$ is **false**. On the six-vertex graph with edges
   $$\{(0,3),(0,4),(1,4),(2,4),(3,4),(3,5)\},$$
   the distance-$2$ entry between $0$ and $5$ satisfies $(L^2)_{0,5}=1$, $(L^5)_{0,5}=63$, but $(L^{10})_{0,5}=-82301$. The correct open question is to determine, for each fixed non-complete graph, the exact set of orders $s>1$ at which distance-$2$ entries are positive; only the local result near $s=1$ and the value at $s=2$ are established here.
2. **Non-integer orders between $1$ and $2$.** For $0<s<1$, $L^s$ is dense complete; for integer $k$, $L^k$ is banded of radius $k$. We did not settle whether $L^s$ is entrywise nonzero for every non-integer $s>1$.
3. **Higher-dimensional discrete tori and spectral dimension.** The $s=\frac32$ threshold for cycles is a one-dimensional phenomenon; the corresponding continuum-size threshold for fractional resistance on $\mathbb Z^d$ or discrete tori, as a function of $d$ and $s$, is not treated here.
4. **Continuous metric graphs.** We compared discrete cycles with the continuum circle spectrally, but did not define or analyze the continuous metric-graph fractional Laplacian with vertex Kirchhoff conditions; this may exhibit different short-scale constants while sharing the order thresholds.
5. **Fractional curvature notions.** The fractional conductance $c_s(u,v)$ of Theorem 3.1 is a natural candidate for a discrete fractional curvature measure; its relation to Ollivier–Ricci curvature or to the classical graph curvature is not investigated here.
6. **Normalized Laplacians and directed graphs.** We worked with the unnormalized combinatorial Laplacian and undirected graphs. The Markov threshold and the matrix-tree formula for the normalized Laplacian or for directed graphs are separate problems.

---

## References

See `references.md` for the separation between classical ingredients and results derived in this report.
