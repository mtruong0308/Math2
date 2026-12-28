# Fractional graph Laplacians have full-support pair flux: exact kernels and sharp stencil thresholds

**Member:** m4, swarm `smy57rz97` (direction `d2`).
**Target:** candidate 7 (nonlocal continuity equation and flux kernels beyond the cycle), continuing archived `results/fractional_quantum_mechanics_findings_iv/swarm_smy56e487_m1/report.md` (swarm `smy56e487`, member m1), whose stated scope explicitly leaves out “general finite graphs or the finite path”. We treat arbitrary finite weighted graphs, their spectral fractional Laplacians, exact kernels on complete and complete bipartite graphs, and exact distance-stencil thresholds for integer orders on bipartite graphs.
**Status:** complete, self-contained proofs of all new statements below; deterministic numerical and symbolic verification in `verify.py`, saved output in `verify_output.txt` (ends in `ALL CHECKS PASSED`). Archived inputs and new material are separated in `sources.md`. No literature-priority claim is made.

---

## 0. Result in one page

Let $G=(V,E,w)$ be a finite undirected weighted graph with vertex set $V$, $|V|=n\ge 2$, symmetric positive edge weights $w_{uv}=w_{vu}\ge 0$ (zero means no edge), and weighted graph Laplacian
$$
L_{uu}:=\sum_{v\in V\setminus\{u\}} w_{uv},\qquad
L_{uv}:=-w_{uv}\quad(u\ne v).
\tag{0.1}
$$
Thus $L$ is real symmetric, positive semidefinite, and $L\mathbf 1=0$. For $0<\alpha<2$ put $s:=\alpha/2\in(0,1)$ and let
$$
L^{(\alpha)}:=L^s=L^{\alpha/2}
\tag{0.2}
$$
be the spectral fractional graph Laplacian, defined by functional calculus. This is the natural graph analogue of the cycle operator $L_N^{(\alpha)}=L_N^{\alpha/2}$ studied in archived `smy56e487/m1`.

We use the archived classification of a source-free $U(1)$-covariant pair-local flux (Archived input Q below): for every real symmetric $N\times N$ matrix $H=(h_{uv})$, there is exactly one family $\{J_{u\to v}\}_{u\ne v}$ of real homogeneous quadratic functions, each depending only on $(\psi_u,\psi_v)$ and invariant under simultaneous phase rotation, satisfying
$$
\partial_t|\psi_u|^2+\sum_{v\ne u}J_{u\to v}(\psi)=0
\quad\text{along } i\dot\psi=H\psi,
\tag{0.3}
$$
and it is
$$
J_{u\to v}(\psi)=-2h_{uv}\operatorname{Im}\!\bigl(\overline{\psi_u}\psi_v\bigr),
\qquad
\operatorname{supp}J=\{u\ne v:h_{uv}\ne 0\}.
\tag{0.4}
$$

### Main Theorem A (strict off-diagonal negativity; full support for $0<\alpha<2$)

Let $G$ be connected with $w_{uv}>0$ on every edge and let $0<\alpha<2$, $s=\alpha/2$. Then
$$
\boxed{\;(L^s)_{uv}<0\qquad\text{for every }u\ne v.\;}
\tag{0.5}
$$
Moreover, for every $u\ne v$,
$$
(L^s)_{uv}
=-\frac{\sin(\pi s)}{\pi}\int_0^\infty t^s\bigl((L+tI)^{-1}\bigr)_{uv}\,dt.
\tag{0.6}
$$
Consequently the unique source-free $U(1)$-covariant pair flux for $L^s$ is
$$
J^\alpha_{u\to v}(\psi)=-2(L^s)_{uv}\operatorname{Im}\!\bigl(\overline{\psi_u}\psi_v\bigr),
\qquad u\ne v,
\tag{0.7}
$$
and it is nonzero as a quadratic form on **every** unordered pair $\{u,v\}\subset V$. Thus, within the pair-local $U(1)$-covariant class, the minimal support is the complete graph and contains exactly $\binom n2$ unordered pairs.

For a possibly disconnected graph with positive-weight connected components $C_1,\dots,C_c$:
$$
(L^s)_{uv}
\begin{cases}
<0,& u\ne v\text{ in the same }C_k,\\
=0,& u,v\text{ in different components}.
\end{cases}
\tag{0.8}
$$
Hence the support of the unique pair flux is the disjoint union of complete graphs on the components, and the minimal number of unordered coupled pairs is
$$
\sum_{k=1}^{c}\binom{|C_k|}{2}.
\tag{0.9}
$$

**Corollary A1 (small-order limit).** On a component $C$ of size $m$, for $u\ne v$ in $C$,
$$
\lim_{s\to0^+}(L^s)_{uv}=-\frac1m.
\tag{0.10}
$$
In particular, on a connected graph the limit is $-1/n$ for every pair.

**Corollary A2 (Markov generator / imaginary-time positivity on every finite weighted graph).** Let $0<\alpha<2$ and $s=\alpha/2$. On every connected weighted graph with $n\ge2$, the matrix $Q:=-L^s$ satisfies $Q_{uu}<0$, $Q_{uv}>0$ for $u\ne v$, and $\sum_v Q_{uv}=0$; hence it is the generator of a continuous-time Markov chain. Consequently
$$
\bigl(e^{-tL^s}\bigr)_{uv}>0\qquad(u,v\in V,\ t>0).
\tag{0.11}
$$
On a disconnected graph the same holds blockwise on each component, with zero entries between distinct components. This extends the positive-order cycle result of archived `smy530777/m3` to all finite weighted graphs (and gives an independent proof even on cycles).

### Main Theorem B (exact kernels and the sharp transition at $\alpha=2$)

1. **Complete graph $K_n$ with uniform edge weight $w>0$.** For every $s>0$ and $u\ne v$,
   $$
   (L^s)_{uv}=-w^s n^{s-1}<0,\qquad
   (L^s)_{uu}=w^s(n-1)n^{s-1}.
   \tag{0.12}
   $$
   Thus its pair-flux support is complete for every order $\alpha=2s>0$; at $s=1$ ($\alpha=2$) it is the standard complete-graph current.

2. **Complete bipartite graph $K_{p,q}$ ($p,q\ge1$, $p+q\ge3$, unit weights).** Partition the vertices into parts $A$ ($|A|=p$) and $B$ ($|B|=q$), put $n:=p+q$. For every $s>0$:
   $$
   \begin{aligned}
   (L^s)_{uv}&=\frac{q\bigl(n^{s-1}-q^{s-1}\bigr)}{p},
     && u,v\in A,\ u\ne v,\\
   (L^s)_{uv}&=\frac{p\bigl(n^{s-1}-p^{s-1}\bigr)}{q},
     && u,v\in B,\ u\ne v,\\
   (L^s)_{uv}&=-n^{s-1},
     && u\in A,\ v\in B,
   \end{aligned}
   \tag{0.13}
   $$
   with diagonal entries
   $$
   (L^s)_{uu}=q^s\!\left(1-\frac1p\right)+\frac{q\,n^{s-1}}{p}\quad(u\in A),
   \qquad
   (L^s)_{uu}=p^s\!\left(1-\frac1q\right)+\frac{p\,n^{s-1}}{q}\quad(u\in B).
   \tag{0.14}
   $$
   Therefore:
   - for $0<s<1$ all off-diagonal entries are $<0$, in agreement with Theorem A;
   - for $s=1$ ($\alpha=2$), entries within the same part vanish and cross entries equal $-1$, so the support is exactly the bipartite edge set;
   - for every $s>1$ ($\alpha>2$), entries within a part become **strictly positive** (whenever such pairs exist), while cross entries remain negative. Thus the nonedge pair $\{u,v\}$ missing at $\alpha=2$ reappears immediately for every $\alpha>2$.

3. **The path $P_3=K_{1,2}$.** Ordering the vertices as $1-2-3$,
   $$
   L_{P_3}^{s}=
   \begin{pmatrix}
   \frac12+\frac{3^s}{6} & -3^{s-1} & \frac{3^s-3}{6}\\[1mm]
   -3^{s-1} & 2\cdot3^{s-1} & -3^{s-1}\\[1mm]
   \frac{3^s-3}{6} & -3^{s-1} & \frac12+\frac{3^s}{6}
   \end{pmatrix},
   \qquad s>0.
   \tag{0.15}
   $$
   In particular the endpoint coefficient $(L_{P_3}^{s})_{13}=(3^s-3)/6$ is $<0$ for $0<s<1$, $=0$ at $s=1$, and $>0$ for $s>1$. This is the smallest example of the sharp sign transition at $\alpha=2$.

### Main Theorem C (exact graph-distance stencil for integer orders on bipartite graphs)

Let $G$ be a connected bipartite weighted graph with positive edge weights, and let $m\ge1$ be an integer ($\alpha=2m$, $s=m$). Let $d_G(u,v)$ be the graph distance. Then for all $u\ne v$,
$$
\boxed{\;
(L^m)_{uv}=0\quad\text{if }d_G(u,v)>m,
\qquad
(-1)^{d_G(u,v)}(L^m)_{uv}>0\quad\text{if }d_G(u,v)\le m.
\;}
\tag{0.16}
$$
Thus the support of the exact pair-flux kernel $(L^m)_{uv}$ is precisely the set of pairs at graph distance at most $m$, and the sign is $(-1)^{\text{distance}}$. At $m=1$ this is exactly the edge set with the ordinary negative graph-Laplacian off-diagonals. For a disconnected bipartite graph the same formula holds componentwise (and entries between components vanish).

### Corollary C1 (higher-dimensional discrete tori)

Let $N\ge3$, $d\ge1$, and let $G=(\mathbb Z/N\mathbb Z)^d$ be the $d$-dimensional discrete torus with nearest-neighbour edges. Its Laplacian has Fourier symbol
$$
E(j)=\sum_{r=1}^d\bigl(2-2\cos(2\pi j_r/N)\bigr)
    =4\sum_{r=1}^d\sin^2\frac{\pi j_r}{N},
\qquad j\in\mathbb Z_N^d.
\tag{0.17}
$$
For $0<s<1$ and $x\ne y$ in $\mathbb Z_N^d$, the Fourier-kernel entries
$$
(L^s)_{x,y}
=\frac1{N^d}\sum_{j\in\mathbb Z_N^d} E(j)^s e^{2\pi i\,j\cdot(x-y)/N}
\tag{0.18}
$$
are strictly negative. In particular every nonconstant Fourier coefficient of the $d$-dimensional fractional symbol $E(j)^s$ is strictly negative for $0<s<1$. If $N$ is even, the torus is bipartite and Theorem C applies to integer orders $\alpha=2m$. For $d=1$ this recovers (by an independent resolvent proof) the negativity of the cycle coefficients archived in `smy56e487/m1` and `smy530777/m2`, without using the gamma-function formula.

The proofs occupy §§1–5, verification is summarized in §6, and scope/limitations and relation to archived work are in §§7–8.

---

## 1. The pair-flux class and archived classification input

We work on $\mathbb C^V$, and write $\rho_u(\psi)=|\psi_u|^2$. A **source-free $U(1)$-covariant pair flux** for a real symmetric $n\times n$ matrix $H$ is a family $\{J_{u\to v}\}_{u\ne v}$ of real-valued functions on $\mathbb C^V$ satisfying:

- **(P1)** $J_{u\to v}$ is a homogeneous quadratic form in the two variables $(\psi_u,\psi_v)$ only, and is invariant under simultaneous phase rotation $(\psi_u,\psi_v)\mapsto(e^{i\theta}\psi_u,e^{i\theta}\psi_v)$ for every $\theta\in\mathbb R$;
- **(P2)** $J_{v\to u}(\psi)=-J_{u\to v}(\psi)$ for all $\psi$ and $u\ne v$;
- **(P3)** along every solution of $i\dot\psi=H\psi$ and for every $u$,
  $$
  \partial_t|\psi_u(t)|^2+\sum_{v\ne u}J_{u\to v}(\psi(t))=0.
  \tag{1.1}
  $$

**Archived input Q (Theorem 3.1 of `smy56e487/m1`).** For every real symmetric $n\times n$ matrix $H=(h_{uv})$ there exists exactly one family satisfying (P1)–(P3), namely
$$
J_{u\to v}(\psi)=-2h_{uv}\operatorname{Im}\!\bigl(\overline{\psi_u}\psi_v\bigr),
\qquad u\ne v.
\tag{1.2}
$$
Its quadratic-form support is exactly $\{u\ne v:h_{uv}\ne0\}$.

We quote this result rather than reproving it; it is valid for **every** real symmetric matrix, hence in particular for every spectral fractional graph Laplacian $H=L^s$. (The archived cycle report used it together with Fourier signs on the cycle.) Thus for general graphs the mathematical task is exactly to determine the off-diagonal entries of $L^s$.

---

## 2. Weighted graph Laplacians, resolvent positivity, and proof of Theorem A

### 2.1 Basic properties

Let $L$ be as in (0.1). For $x\in\mathbb R^n$,
$$
x^T L x=\sum_{\{u,v\}\in E}w_{uv}(x_u-x_v)^2\ge0,
\tag{2.1}
$$
where the sum runs over unordered pairs with $w_{uv}>0$. Hence $L$ is positive semidefinite and $L\mathbf 1=0$; its kernel is spanned by the indicator vectors of the connected components of the positive-weight graph. For $t>0$, $A_t:=L+tI$ is symmetric positive definite, thus invertible.

### 2.2 Lemma (inverse positivity of the shifted Laplacian)

Let $t>0$ and $u,v\in V$. Then
$$
\bigl((L+tI)^{-1}\bigr)_{uv}\ge0,
\tag{2.2}
$$
with strict inequality $>0$ if and only if $u$ and $v$ lie in the same connected component of the positive-weight graph.

**Proof.** Fix $v$ and let $x:=(L+tI)^{-1}e_v$. For each $u$,
$$
(d_u+t)x_u-\sum_{w\in V}w_{uw}x_w=\delta_{uv},
\qquad d_u:=\sum_{w}w_{uw}.
\tag{2.3}
$$
Let $m:=\min_u x_u$ and suppose $m<0$, attained at $u_0$. Since $x_w\ge m$ and $w_{u_0w}\ge0$,
$$
(d_{u_0}+t)x_{u_0}-\sum_w w_{u_0w}x_w
\le (d_{u_0}+t)m-\sum_w w_{u_0w}m=tm<0.
$$
If $u_0\ne v$ this contradicts (2.3), whose left side is $0$; if $u_0=v$, it contradicts (2.3), whose left side is $1>0$. Hence $x_u\ge0$ for all $u$.

Next $x_v>0$: if $x_v=0$, then by (2.3) at $u=v$,
$-\sum_w w_{vw}x_w=1$, impossible since all terms are $\ge0$. If $x_w>0$ and $u\sim w$ is an edge with $w_{uw}>0$, then $x_u>0$: otherwise $x_u=0$ gives
$$
0=\delta_{uv}=\bigl((L+tI)x\bigr)_u
=(d_u+t)\cdot0-\sum_z w_{uz}x_z
\le -w_{uw}x_w<0,
\tag{2.4}
$$
a contradiction (the case $u=v$ already has $x_v>0$). Propagating along paths shows $x_u>0$ on the whole component of $v$. Finally, if $D$ is a different component, the restriction $x_D$ satisfies $(L_D+tI)x_D=0$, and $L_D+tI$ is positive definite, so $x_D=0$. Since $(L+tI)^{-1}$ is symmetric, its entries are positive precisely within components. $\square$

### 2.3 Lemma (resolvent integral representation)

For every $0<s<1$ and every real symmetric positive semidefinite matrix $L$,
$$
L^s=\frac{\sin(\pi s)}{\pi}\int_0^\infty t^{s-1}\,L(L+tI)^{-1}\,dt
\quad\text{and}\quad
(L^s)_{uv}=-\frac{\sin(\pi s)}{\pi}\int_0^\infty t^s\bigl((L+tI)^{-1}\bigr)_{uv}\,dt
\quad(u\ne v).
\tag{2.5}
$$
The integrals converge absolutely (entrywise and in matrix norm).

**Proof.** For a scalar $\lambda\ge0$ and $0<s<1$, both sides vanish at $\lambda=0$; for $\lambda>0$, the substitution $t=\lambda u$ gives
$$
\int_0^\infty t^{s-1}\frac{\lambda}{\lambda+t}\,dt
=\lambda^s\int_0^\infty\frac{u^{s-1}}{1+u}\,du
=\lambda^s\,B(s,1-s)
=\lambda^s\frac{\pi}{\sin(\pi s)}.
\tag{2.6}
$$
Applying this to each eigenvalue of $L$ proves the first identity. For the second, use
$L(L+tI)^{-1}=I-t(L+tI)^{-1}$. Since $u\ne v$, the identity matrix contributes zero, so the $(u,v)$-entry of the first formula becomes the second formula. Convergence of the first integral follows from
$\|L(L+tI)^{-1}\|\le\min(1,\|L\|/t)$ and $0<s<1$. For the second formula, spectral decomposition gives for $u\ne v$
$$
\bigl((L+tI)^{-1}\bigr)_{uv}
=\sum_{\lambda_k=0}\frac{P_k(u,v)}{t}
 +\sum_{\lambda_k>0}\frac{P_k(u,v)}{\lambda_k+t}.
\tag{2.7}
$$
As $t\to0^+$ the integrand $t^s((L+tI)^{-1})_{uv}$ is $O(t^{s-1})$ near zero (integrable because $s>0$), and as $t\to\infty$ the $1/t$ term cancels because $\sum_kP_k(u,v)=\delta_{uv}=0$, so it is $O(t^{s-2})$ (integrable because $s<1$). $\square$

### 2.4 Proof of Theorem A

Let $G$ be connected with positive edge weights and $0<s<1$. By Lemma 2.2, for every $t>0$ and every $u\ne v$,
$\bigl((L+tI)^{-1}\bigr)_{uv}>0$.
By Lemma 2.3, the integrand $t^s((L+tI)^{-1})_{uv}$ is strictly positive for all $t>0$, and the integral is finite. Therefore
$$
(L^s)_{uv}=-\frac{\sin(\pi s)}{\pi}\int_0^\infty
t^s\bigl((L+tI)^{-1}\bigr)_{uv}\,dt<0.
\tag{2.8}
$$
This proves (0.5)–(0.6). Applying Archived input Q with $H=L^s$ gives formula (0.7) and says its support is exactly the set of nonzero off-diagonal entries of $L^s$, which is all unordered pairs; hence minimal support count $\binom n2$.

For a disconnected graph, $L$ and $L^s$ are block diagonal with respect to the positive-weight connected components, so cross-component entries vanish. Within each component the preceding argument yields strict negativity. Formula (0.9) follows by counting pairs within components. $\square$

### 2.5 Proof of Corollary A1 and Corollary A2

For Corollary A1, write the spectral decomposition of $L$ on a component $C$ of size $m$: $L=\sum_{k}\lambda_kP_k$ with $\lambda_1=0$ and projection $P_1=\frac1m\mathbf1_C\mathbf1_C^T$, and $\lambda_k>0$ for $k\ge2$. For $u\ne v$ in $C$,
$$
(L^s)_{uv}=\sum_{k\ge2}\lambda_k^s P_k(u,v)\xrightarrow[s\to0^+]{}\sum_{k\ge2}P_k(u,v)
=\delta_{uv}-P_1(u,v)=0-\frac1m=-\frac1m.
\tag{2.9}
$$
For Corollary A2, for connected $G$ we have $L^s\mathbf1=0$, so the rows of $L^s$ sum to $0$. By Theorem A, $(L^s)_{uv}<0$ for $u\ne v$, hence
$(L^s)_{uu}=-\sum_{v\ne u}(L^s)_{uv}>0$. Therefore $Q=-L^s$ has off-diagonal entries $>0$, diagonal entries $<0$, and row sums $0$. On a finite state space, such a matrix is a Markov generator and $e^{tQ}$ has nonnegative entries; strict positivity for $t>0$ follows, for example, by choosing $c>0$ so large that $A=Q+cI$ has all entries strictly positive; then every power $A^k$ ($k\ge1$) is entrywise positive, so $e^{tA}=I+\sum_{k\ge1}t^kA^k/k!$ is entrywise positive, and $e^{tQ}=e^{-ct}e^{tA}$. For disconnected graphs apply the argument to each component. $\square$

---

## 3. Exact kernels on complete and complete bipartite graphs

### 3.1 Complete graph $K_n$

For unweighted $K_n$ (the weighted case is just multiplication by $w$: $(wL)^s=w^sL^s$), $L=nI-J$ where $J$ is the all-ones matrix. Since $J^2=nJ$, the eigenvalues are $0$ (on $\mathbf1$) and $n$ (multiplicity $n-1$). For every $s>0$,
$$
L^s=n^s\Bigl(I-\frac1nJ\Bigr)=n^sI-n^{s-1}J.
\tag{3.1}
$$
Thus for $u\ne v$, $(L^s)_{uv}=-n^{s-1}<0$, and the diagonal is $n^{s-1}(n-1)$. With uniform weight $w>0$, multiply by $w^s$, giving (0.12). This proves Theorem B1.

### 3.2 Complete bipartite graph $K_{p,q}$

Partition $V=A\sqcup B$ with $|A|=p$, $|B|=q$, $n=p+q$, and put all edge weights equal to $1$. Let $J_p,J_q,J_{p\times q}$ denote all-ones matrices. In the ordering $A$-vertices first, then $B$-vertices,
$$
L=\begin{pmatrix}qI_p&-J_{p\times q}\\-J_{q\times p}&pI_q\end{pmatrix}.
\tag{3.2}
$$
Define the four matrices
$$
P_A=\begin{pmatrix}I_p-\frac1pJ_p&0\\0&0\end{pmatrix},\qquad
P_B=\begin{pmatrix}0&0\\0&I_q-\frac1qJ_q\end{pmatrix},
\tag{3.3}
$$
$$
P_1=\frac{1}{pq(p+q)}
\begin{pmatrix}q^2J_p&-pqJ_{p\times q}\\-pqJ_{q\times p}&p^2J_q\end{pmatrix},
\qquad
P_0=\frac1{p+q}
\begin{pmatrix}J_p&J_{p\times q}\\J_{q\times p}&J_q\end{pmatrix}.
\tag{3.4}
$$
Direct multiplication (using $J_r^2=rJ_r$ and the zero-sum identities for $P_A,P_B$) shows
$$
P_A^2=P_A,\quad P_B^2=P_B,\quad P_1^2=P_1,\quad P_0^2=P_0,
\tag{3.5}
$$
$P_iP_j=0$ for $i\ne j$, $P_A+P_B+P_1+P_0=I_n$, and
$$
L\,P_A=qP_A,\qquad L\,P_B=pP_B,\qquad
L\,P_1=(p+q)P_1,\qquad L\,P_0=0.
\tag{3.6}
$$
(Equivalently: $P_A$ projects onto the $p-1$ dimensional zero-sum subspace of $A$, $P_B$ onto the zero-sum subspace of $B$, $P_1$ onto the vector $(q\mathbf1_A,-p\mathbf1_B)$ of squared norm $pq(p+q)$, and $P_0$ onto the constants.) Therefore, for every $s>0$,
$$
L^s=q^sP_A+p^sP_B+(p+q)^sP_1.
\tag{3.7}
$$
Reading off entries gives (0.13)–(0.14). For example, for distinct $u,v\in A$,
$$
(L^s)_{uv}=q^s\!\left(-\frac1p\right)
 +(p+q)^s\frac{q^2}{pq(p+q)}
 =\frac{q\bigl((p+q)^{s-1}-q^{s-1}\bigr)}{p},
\tag{3.8}
$$
and for $u\in A,v\in B$,
$$
(L^s)_{uv}=(p+q)^s\left(-\frac1{p+q}\right)=-(p+q)^{s-1}.
\tag{3.9}
$$
The diagonal entries follow similarly. This proves Theorem B2.

**Sign analysis.** Let $0<s<1$. Then $s-1<0$, so $n^{s-1}<q^{s-1}$ and $n^{s-1}<p^{s-1}$; hence the same-part off-diagonal entries in (0.13) are negative, and the cross entries are negative. At $s=1$, both formulas within a part give zero, while cross entries are $-1$. For $s>1$, $s-1>0$, so $n^{s-1}>q^{s-1}$ and $n^{s-1}>p^{s-1}$; the same-part entries are strictly positive, and the cross entries remain strictly negative. This is the sharp threshold advertised in Theorem B2.

### 3.3 The path $P_3$

Take $p=1,q=2$ in (3.2)–(3.7) (so the single $A$-vertex is the center $2$ and the two $B$-vertices are endpoints $1,3$), or directly use eigenvalues $0,1,3$ with orthonormal eigenvectors
$$
v_0=\frac1{\sqrt3}(1,1,1),\quad
v_1=\frac1{\sqrt2}(1,0,-1),\quad
v_2=\frac1{\sqrt6}(1,-2,1).
\tag{3.10}
$$
Then for $s>0$, $L^s=1^s v_1v_1^T+3^s v_2v_2^T$. Computing the three entries gives
$$
(L^s)_{11}=(L^s)_{33}=\frac12+\frac{3^s}{6},\quad
(L^s)_{22}=\frac{3^s\cdot4}{6}=2\cdot3^{s-1},
$$
$$
(L^s)_{12}=(L^s)_{23}=-\frac{3^s\cdot2}{6}=-3^{s-1},\quad
(L^s)_{13}=-\frac12+\frac{3^s}{6}=\frac{3^s-3}{6}.
\tag{3.11}
$$
This is (0.15). The sign of $(L^s)_{13}$ is immediate: negative for $s<1$, zero at $s=1$, positive for $s>1$. $\square$

---

## 4. Proof of the distance-stencil theorem on bipartite graphs

Let $G$ be connected bipartite with bipartition $V=X\sqcup Y$, positive edge weights, Laplacian $L$, and let $m\ge1$. For $u,v\in V$, expand the matrix power:
$$
(L^m)_{uv}
=\sum_{\substack{i_0=u,i_1,\dots,i_m=v\\ i_r\in V}}
\prod_{r=1}^m L_{i_{r-1}i_r}.
\tag{4.1}
$$
A summand is nonzero only if, for each $r$, either $i_r=i_{r-1}$ (a **stay**, factor $L_{i i}=d_i>0$ when $i$ is not isolated) or $\{i_{r-1},i_r\}$ is an edge (factor $-w_{i_{r-1}i_r}<0$). For a nonzero summand let $\ell$ be the number of edge steps; the stay steps contribute positive factors, and the edge steps contribute sign $(-1)^\ell$. Because $G$ is bipartite, every edge step switches between $X$ and $Y$, so every walk from $u$ to $v$ has
$$
\ell\equiv d_G(u,v)\pmod 2
\tag{4.2}
$$
(indeed both sides describe whether $u,v$ lie in the same or different parts). Hence every nonzero summand in (4.1) has the same sign $(-1)^{d_G(u,v)}$.

If $d_G(u,v)>m$, any walk with $m$ steps has at most $m$ edge steps, so cannot reach distance $>m$; thus every summand is zero and $(L^m)_{uv}=0$.

If $d_G(u,v)\le m$ and $u\ne v$, take a shortest path of $d:=d_G(u,v)$ edges from $u$ to $v$, and insert $m-d$ stay steps at $u$ (possible since $u$ has a positive-weight incident edge, so $d_u>0$). This yields a nonzero summand with sign $(-1)^d$. Since all nonzero summands have the same sign, no cancellation occurs and
$$
(-1)^{d_G(u,v)}(L^m)_{uv}>0.
\tag{4.3}
$$
This proves (0.16). For a disconnected bipartite graph, apply the argument on each component; entries between components vanish because $L$ is block diagonal. $\square$

**Remark 4.1 (relation to the cycle case).** On the cycle $C_N$ with even $N$, graph distance is cyclic distance; Theorem C gives for even orders $\alpha=2m$ that the pair kernel is supported exactly on displacements at cyclic distance $\le m$ with sign $(-1)^{\text{distance}}$. This is consistent with and extends the finite-displacement support formula of `smy56e487/m1` (Corollary 4.2), now recast as graph distance and valid on every bipartite weighted graph. On a non-bipartite graph, walks of a given length need not have a fixed sign (odd cycles allow both parities), so (0.16) is specific to the bipartite case; the complete bipartite analysis in Theorem B2 shows what happens for continuous orders $s>1$ there.

---

## 5. Higher-dimensional discrete tori

Let $G=(\mathbb Z/N\mathbb Z)^d$ with nearest-neighbour edges along the $d$ coordinate axes ($N\ge3$). The Fourier vectors $e_j(x)=N^{-d/2}e^{2\pi i j\cdot x/N}$, $j\in\mathbb Z_N^d$, diagonalize the Laplacian with eigenvalue
$$
E(j)=\sum_{r=1}^d(2-e^{2\pi i j_r/N}-e^{-2\pi i j_r/N})
=4\sum_{r=1}^d\sin^2\frac{\pi j_r}{N}\ge0,
\tag{5.1}
$$
zero only at $j=0$ because the torus is connected. Hence
$$
(L^s)_{x,y}
=\frac1{N^d}\sum_{j\in\mathbb Z_N^d}E(j)^s e^{2\pi i j\cdot(x-y)/N},
\qquad s>0.
\tag{5.2}
$$
The torus is a connected finite weighted graph with all edge weights $1$, so Theorem A applies for $0<s<1$: for every $x\ne y$, $(L^s)_{x,y}<0$. Since $E(j)$ is even under $j\mapsto -j$, the sum is real. Equivalently all nonconstant discrete Fourier coefficients of $E(\cdot)^s$ are strictly negative. For even $N$ the torus is bipartite (color $x$ by $\sum_r x_r \bmod 2$), so Theorem C applies to integer orders. For $d=1$ the graph is the cycle $C_N$ and (5.2) is the formula from archived `smy56e487/m1`; the present resolvent proof establishes its strict negativity without evaluating gamma functions. $\square$

---

## 6. Numerical and symbolic verification (`verify.py`, `verify_output.txt`)

The script `verify.py` is deterministic (fixed graphs, rational weights and states; no random numbers) and ends in `ALL CHECKS PASSED`. It performs 20 checks:

1. **Shifted inverse positivity and resolvent integral.** On 8 fixed weighted graphs (paths, weighted paths, weighted triangle, $C_5$, $K_{2,3}$, $K_4$, and a disconnected graph), verifies symmetry and zero row sums, $(L+tI)^{-1}_{uv}>0$ within components and $=0$ across for several $t>0$, and compares the resolvent integral (0.6) with the spectral matrix power on $P_3$ at $s=0.4$ (max entry error $3.7\times10^{-11}$ with adaptive quadrature).
2. **Sign, support, endpoint, limits and Corollary A2.** For all graphs and $s\in\{0.15,0.25,0.4,0.5,0.6,0.75,0.9\}$, verifies strict negativity within components and zero across components; verifies the $s\to0^+$ limit $-1/n$; verifies the $s=1$ endpoint equals $L$; verifies the Markov-generator properties and positivity of $e^{-tL^s}$ entries.
3. **Pair-flux continuity.** On deterministic states and orders $s\in\{0.3,0.5,0.8,1.0\}$ checks antisymmetry of $J_{u\to v}$, continuity residual $<10^{-15}$, and the support count $\sum_k\binom{|C_k|}{2}$.
4. **Exact $K_n$ and $K_{p,q}$ formulas.** Symbolic `sympy` certificates verify the spectral projectors (3.3)–(3.6) exactly for $(p,q)\in\{(1,1),(1,2),(2,2),(2,3),(3,4)\}$; symbolic simplification verifies (0.13)–(0.14) against $q^sP_A+p^sP_B+(p+q)^sP_1$ with $s$ symbolic; numerical comparisons give max error $<5\times10^{-14}$ over 5 graphs and 7 orders; sign law ($<0$ for $s<1$, edge-only at $s=1$, mixed signs for $s>1$) is checked. The $K_n$ formula is checked for $n=2,\dots,6$ and weights $1,1.5$. Exact algebraic `sympy` checks verify $H(1/2)^2=L$ and $H(3/2)^2=L^3$ for the closed-form $P_3$ matrix (0.15).
5. **Integer-order distance theorem.** Using exact rational/sympy matrix powers for unweighted $P_4$, weighted $P_4$, $C_6$, $K_{2,3}$ and the cube $Q_3$, verifies $(L^m)_{uv}=0$ exactly when $d>m$ and $(-1)^d(L^m)_{uv}>0$ when $d\le m$.
6. **Higher-dimensional tori.** For $(d,N)=(2,3),(2,4),(2,5),(3,3)$ and $s\in\{0.25,0.5,0.75\}$, verifies all nonconstant Fourier coefficients of $E(j)^s$ are strictly negative; checks the DFT formula against the explicit graph matrix power for $d=2,N=3,s=1/2$ (error $4.3\times10^{-16}$).

The numerical checks corroborate the analytic proofs above; they are not inputs to them.

---

## 7. Scope and limitations

- **Finite weighted graphs and spectral fractional powers only.** Theorem A concerns finite undirected weighted graphs and $L^{( \alpha)}=L^{\alpha/2}$, $0<\alpha<2$. It does not address infinite graphs, continuum limits, or Grünwald–Letnikov/non-self-adjoint finite-difference fractional operators.
- **Pair-local $U(1)$-covariant fluxes.** The uniqueness and minimal-support statement is within the class (P1)–(P3), as in archived `smy56e487/m1`. It does not classify fluxes depending on additional site variables or multi-site bond currents; the archived cycle bond-current threshold of `smy530777/m2` is complementary, not contradicted. On a connected graph with $n\ge3$, the pair-local flux cannot be supported on a proper subset for $0<\alpha<2$.
- **Order ranges.** Global strict negativity is proved for $0<\alpha<2$ (including all weighted graphs). At $\alpha=2$, the kernel is $L$ and its support is the edge set. For $\alpha>2$, signs need not remain negative; complete graph $K_n$ keeps negative off-diagonals for all $s>0$, while $K_{p,q}$ and $P_3$ show positive nonedge entries for every $s>1$. The exact distance-stencil theorem is proved for integer orders on bipartite weighted graphs; no general support classification for non-bipartite graphs at arbitrary orders is claimed.
- **Weighted/degenerate cases.** Zero edge weights are treated by deleting those edges (components are defined by $w_{uv}>0$). Vertices of degree zero give a $1\times1$ zero block; the statements on pairs are void there. Isolated vertices are harmless.
- **No literature-priority claim.** The proofs use elementary finite-dimensional linear algebra, spectral calculus, and the resolvent integral; no assertion about novelty in the literature is made.

---

## 8. Relation to archived work and provenance

- **Archived input Q:** `results/fractional_quantum_mechanics_findings_iv/swarm_smy56e487_m1/report.md`, Definition 1.1 and Theorem 3.1: classification and support formula for pair-local $U(1)$-covariant fluxes for any real symmetric $H$. Its §6 explicitly states that it “does not address … general finite graphs or the finite path”. The present report fills that scope gap.
- **Archived cycle sign result:** `smy56e487/m1` Theorem 4.1 (using Lemma 4.1 of `smy530777/m2`) proved strict negativity of all aliased Fourier coefficients on the cycle via an exact gamma-function formula. Our Theorem A gives an independent resolvent/M-matrix proof valid on every finite weighted graph; the cycle is the special case $d=1$ of Corollary C1. We do not reprove the archived gamma formula.
- **Archived even-order cycle formula:** `smy56e487/m1` Corollary 4.2 gave finite displacement support on cycles for $\alpha=2m$. Theorem C recasts and extends this to graph distance on all bipartite weighted graphs, with exact alternating sign.
- **Archived imaginary-time positivity on cycles:** `smy530777/m3` proved entrywise positivity of $e^{-tL_N^{\alpha/2}}$ on cycles for $0<\alpha\le2$ (and failure for $\alpha>2$ when $N\ge4$) using subordination. Corollary A2 extends the positive-order statement to all finite weighted graphs by a different (off-diagonal $M$-matrix) route; it does not address the $\alpha>2$ failure threshold on general graphs and does not reprove the cycle theorem.
- **Archived local bond-current no-go:** `smy530777/m2` concerns translation-invariant finite-range bond currents on cycles. It is only used as contrast: our pair-local kernel on a connected graph has full support for $0<\alpha<2$, while local bond currents are a different class of functions (depending on many sites) and the no-go does not conflict with this.

All new statements proved here are Theorem A, Corollaries A1–A2, Theorem B (all parts), Theorem C and Corollary C1, together with the explicit formulas and the deterministic verification.
