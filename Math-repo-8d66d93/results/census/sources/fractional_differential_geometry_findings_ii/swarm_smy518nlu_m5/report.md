# Exact positivity set of distance-2 entries of a fractional graph Laplacian on an explicit six-vertex graph

**Member:** `m5` — **swarm:** `smy518nlu` — **direction:** `d2` (Target D5, Part V)  
**Status:** complete, self-contained theorem and proof, with deterministic verification in `verify.py` (output `verify_output.txt`, 304 checks, ending in `ALL CHECKS PASSED`). No claim of literature priority; see `sources.md` for the separation between classical, archived and new material.

---

## 0. Result

Let \(G^*=(V,E)\) be the connected six-vertex graph
\[
V=\{0,1,2,3,4,5\},\qquad E=\{03,04,14,15,24,25,35\}.
\]
Let \(L\) be its combinatorial Laplacian and, for \(s>0\), let
\[
L^s=\sum_{j\ge 1}\lambda_j^s\,\phi_j\phi_j^{\mathsf T}
\]
be the spectral fractional graph Laplacian, where \(0=\lambda_0<\lambda_1\le\dots\le\lambda_5\) and \(\phi_0,\dots,\phi_5\) are an orthonormal eigenbasis of \(L\).

The non-adjacent pairs of \(G^*\) are the eight pairs
\[
(0,1),\ (0,2),\ (0,5),\ (1,2),\ (1,3),\ (2,3),\ (3,4),\ (4,5),
\]
and every one of them is at graph distance \(2\) (they have respectively \(1,1,1,2,1,1,1,2\) common neighbours).

Define
\[
F(s):=3\cdot 4^s-3\cdot 2^s-(3+\sqrt3)^s-(3-\sqrt3)^s\qquad(s\in\mathbb R).
\]

**Theorem 0.1 (exact positivity set).** *The function \(F\) has exactly one zero \(s^*\) in \((1,\infty)\); it is simple, satisfies*
\[
6<s^*<7,\qquad 6.46807391614758<s^*<6.46807391614759,
\]
*and \(s^*=6.4680739161475887831135810341\ldots\). For every \(s>1\):*

1. *for the six pairs \((0,1),(0,2),(1,3),(2,3),(1,2),(4,5)\), the entry \((L^s)_{uv}\) is strictly positive for all \(s>1\);*
2. *for the two pairs \((0,5)\) and \((3,4)\),*
   \[
   (L^s)_{05}=(L^s)_{34}=\frac{F(s)}{12},
   \]
   *so this entry is \(>0\) for \(1<s<s^*\), \(=0\) for \(s=s^*\), and \(<0\) for \(s>s^*\).*

*Consequently*
\[
\{s>1:\ (L^s)_{uv}>0\ \text{for all distance-2 pairs }(u,v)\}=(1,s^*).
\]
*Moreover, for every \(s>1\) at least six of the eight distance-2 entries are strictly positive.*

**Corollary 0.2.**

1. **All-order failure of the weighted-Laplacian property on \(G^*\).** For every \(s>1\), \(L^s\) has a strictly positive off-diagonal entry, hence is not a weighted graph Laplacian; the maximum principle and positivity of the semigroup \(e^{-tL^s}\) fail at every order \(s>1\).
2. **Entrywise nonvanishing at non-integer orders is false.** The order \(s^*\) is not an integer (as \(6<s^*<7\)), and
   \[
   (L^{s^*})_{05}=(L^{s^*})_{34}=0.
   \]
   Thus \(L^s\) is not entrywise nonzero for every non-integer \(s>1\).

This determines the exact positivity range for the fixed graph \(G^*\) and gives a counterexample to the entrywise-nonvanishing suggestion, both listed as open points in Part V of the archive.

---

## 1. The graph, its Laplacian and its distance-2 pairs

We use the conventions of the archive: \(L=D-A\) with \(A\) the adjacency matrix and \(D\) the degree matrix; \(L_{uv}=-1\) on edges, \(L_{uv}=0\) on non-edges, \(L_{vv}=\deg(v)\). For \(G^*\),
\[
L=\begin{pmatrix}
2&0&0&-1&-1&0\\
0&2&0&0&-1&-1\\
0&0&2&0&-1&-1\\
-1&0&0&2&0&-1\\
-1&-1&-1&0&3&0\\
0&-1&-1&-1&0&3
\end{pmatrix}.
\]
The graph is connected and non-complete. Its characteristic polynomial is
\[
\chi_L(x)=x(x-4)(x-2)^2(x^2-6x+6),
\]
so its eigenvalues are \(0,\,2,\,2,\,4,\,3-\sqrt3,\,3+\sqrt3\). The eight non-edges of \(G^*\) are precisely the pairs \((0,1),(0,2),(0,5),(1,2),(1,3),(2,3),(3,4),(4,5)\); each has a common neighbour, so all are at distance \(2\). There are no other distance-2 pairs.

---

## 2. Explicit spectral decomposition and the exact table

The following six vectors form an orthogonal eigenbasis of \(L\), as is checked by direct matrix multiplication:
\[
\begin{array}{c|c|c}
\text{eigenvalue} & \text{eigenvector} & \text{squared norm}\\ \hline
0 & v_0=(1,1,1,1,1,1) & 6\\
2 & v_1=(0,-1,1,0,0,0) & 2\\
2 & v_2=(-1,0,0,1,-1,1) & 4\\
4 & v_3=(1,0,0,-1,-1,1) & 4\\
3-\sqrt3 & v_4=(-2-\sqrt3,\,1+\sqrt3,\,1+\sqrt3,\,-2-\sqrt3,\,1,\,1) & 24+12\sqrt3\\
3+\sqrt3 & v_5=(-2+\sqrt3,\,1-\sqrt3,\,1-\sqrt3,\,-2+\sqrt3,\,1,\,1) & 24-12\sqrt3
\end{array}
\]
All entries lie in \(\mathbb Q(\sqrt3)\), all pairwise scalar products are zero, and all squared norms are positive; hence the spectral projectors are
\[
P_\lambda=\sum_{j:\,\lambda_j=\lambda}\frac{v_jv_j^{\mathsf T}}{v_j\cdot v_j},
\qquad
L^s=\sum_{\lambda\in\{3-\sqrt3,\,2,\,4,\,3+\sqrt3\}}\lambda^s P_\lambda\quad(s>0),
\]
with \(0^s\) interpreted as \(0\). Explicitly,
\[
P_0=\frac16\mathbf 1\mathbf 1^{\mathsf T},\qquad
P_2=\begin{pmatrix}
\frac14&0&0&-\frac14&\frac14&-\frac14\\
0&\frac12&-\frac12&0&0&0\\
0&-\frac12&\frac12&0&0&0\\
-\frac14&0&0&\frac14&-\frac14&\frac14\\
\frac14&0&0&-\frac14&\frac14&-\frac14\\
-\frac14&0&0&\frac14&-\frac14&\frac14
\end{pmatrix},
\]
\[
P_4=\begin{pmatrix}
\frac14&0&0&-\frac14&-\frac14&\frac14\\
0&0&0&0&0&0\\
0&0&0&0&0&0\\
-\frac14&0&0&\frac14&\frac14&-\frac14\\
-\frac14&0&0&\frac14&\frac14&-\frac14\\
\frac14&0&0&-\frac14&-\frac14&\frac14
\end{pmatrix},
\qquad
P_{3-\sqrt3}=\frac{v_4v_4^{\mathsf T}}{24+12\sqrt3},\qquad
P_{3+\sqrt3}=\frac{v_5v_5^{\mathsf T}}{24-12\sqrt3}.
\]

Computing the entries of \(P_\lambda\) at the eight distance-2 pairs gives the following exact table. For each pair \((u,v)\), the entry is \(\sum_\lambda c_\lambda(u,v)\lambda^s\) with the coefficients listed in the order \(\lambda=3-\sqrt3,\,2,\,4,\,3+\sqrt3\):
\[
\begin{array}{c|c|c}
\text{type} & \text{pairs} & (c_{3-\sqrt3},\,c_2,\,c_4,\,c_{3+\sqrt3})\\ \hline
A &(0,1),(0,2),(1,3),(2,3)
 & \bigl(-\frac{1+\sqrt3}{12},\ 0,\ 0,\ \frac{\sqrt3-1}{12}\bigr)\\[2mm]
B &(1,2)
 & \bigl(\frac16,\ -\frac12,\ 0,\ \frac16\bigr)\\[2mm]
C &(0,5),(3,4)
 & \bigl(-\frac1{12},\ -\frac14,\ \frac14,\ -\frac1{12}\bigr)\\[2mm]
D &(4,5)
 & \bigl(\frac{2-\sqrt3}{12},\ -\frac14,\ -\frac14,\ \frac{2+\sqrt3}{12}\bigr)
\end{array}
\]
Equivalently, writing \(a=3+\sqrt3\), \(b=3-\sqrt3\),
\[
\begin{aligned}
f_A(s)&=\frac{(\sqrt3-1)a^s-(1+\sqrt3)b^s}{12},\\
f_B(s)&=\frac{a^s+b^s}{6}-2^{s-1},\\
f_C(s)&=\frac{3\cdot4^s-3\cdot2^s-a^s-b^s}{12}=\frac{F(s)}{12},\\
f_D(s)&=\frac{(2+\sqrt3)a^s+(2-\sqrt3)b^s}{12}-2^{s-2}-4^{s-1}.
\end{aligned}
\]
For illustration, for the pair \((0,5)\):
\[
(P_{3-\sqrt3})_{05}=\frac{v_4(0)v_4(5)}{v_4\cdot v_4}
=\frac{-2-\sqrt3}{24+12\sqrt3}=-\frac1{12},\qquad
(P_2)_{05}=0+\frac{(-1)\cdot1}{4}=-\frac14,\qquad
(P_4)_{05}=\frac{1\cdot1}{4}=\frac14,
\]
and similarly \((P_{3+\sqrt3})_{05}=-1/12\). The rest of the table is obtained identically. Since \(L_{uv}=0\) for non-adjacent \(u,v\), every one of these functions vanishes at \(s=1\); since \((L^2)_{uv}\) equals the number of common neighbours, the functions take the values \(1,1,1,2,1,1,1,2\) at \(s=2\) for the eight pairs in the order listed above, which the displayed formulas also reproduce.

---

## 3. A classical lemma: Descartes' rule for real exponential sums

We need only the following variation-diminishing lemma; a complete proof is included for self-containment.

**Lemma 3.1.** *Let \(m\ge1\), let \(\mu_1<\dots<\mu_m\) be real numbers and let \(c_1,\dots,c_m\) be nonzero real numbers. Let \(V(c_1,\dots,c_m)\) be the number of indices \(j\in\{1,\dots,m-1\}\) with \(c_jc_{j+1}<0\). Then*
\[
f(x)=\sum_{j=1}^m c_j e^{\mu_j x}
\]
*has at most \(V(c_1,\dots,c_m)\) real zeros, counted with multiplicity.*

Here a zero \(x_0\) of a smooth function has multiplicity \(k\ge1\) if \(f(x_0)=\dots=f^{(k-1)}(x_0)=0\) and \(f^{(k)}(x_0)\ne0\); exponential sums with distinct exponents are not identically zero (their functions are linearly independent), so every zero has finite multiplicity.

*Proof.* We use induction on \(m\). For \(m=1\) we have \(V=0\) and \(f=c_1e^{\mu_1x}\) has no zeros. Suppose \(m\ge2\) and the result is known for \(m-1\) terms.

Set \(g(x):=e^{-\mu_1 x}f(x)=c_1+\sum_{j=2}^m c_je^{\nu_jx}\), where \(\nu_j=\mu_j-\mu_1>0\). Then \(g\) has the same zeros with multiplicities as \(f\), and
\[
g'(x)=\sum_{j=2}^m c_j\nu_j e^{\nu_j x}.
\]
The coefficients \(c_j\nu_j\) (\(j\ge2\)) have the same signs as \(c_2,\dots,c_m\), so by induction
\[
N(g')\le V(c_2,\dots,c_m)=:V',
\]
where \(N(h)\) denotes the number of real zeros of \(h\) counted with multiplicity.

We use the elementary fact that \(N(g)\le N(g')+1\) for every \(C^1\) function with finitely many zeros: if the distinct zeros are \(x_1<\dots<x_r\) with multiplicities \(k_1,\dots,k_r\), then \(g'\) vanishes at \(x_i\) with multiplicity \(k_i-1\) and has at least one zero in each interval \((x_i,x_{i+1})\) by Rolle's theorem, so \(N(g')\ge\sum_i(k_i-1)+(r-1)=N(g)-1\).

If \(c_1c_2<0\), then \(V=V'+1\), and the preceding inequality gives \(N(g)\le N(g')+1\le V'+1=V\).

Suppose now that \(c_1c_2>0\), so that \(V=V'\). Assume for contradiction that \(N(g)\ge V+1\). Since \(N(g)\le N(g')+1\le V'+1=V+1\), we must have \(N(g)=V+1\) and \(N(g')=V\). Replacing \(g\) by \(-g\) if necessary, assume \(c_1>0\), so also \(c_2>0\). Since \(g(x)\to c_1>0\) as \(x\to-\infty\), the set of zeros of \(g\) is nonempty and has a smallest element \(x_1\); moreover \(g(x)>0\) for all \(x<x_1\). Consequently \(g'\) takes negative values arbitrarily close to the left of \(x_1\): otherwise \(g'\ge0\) on some interval \((x_1-\delta,x_1)\), making \(g\) nondecreasing there and yielding \(g(x)\le g(x_1)=0\) for \(x\in(x_1-\delta,x_1)\), a contradiction. On the other hand,
\[
g'(x)=c_2\nu_2e^{\nu_2x}\bigl(1+o(1)\bigr)\qquad(x\to-\infty)
\]
with \(c_2\nu_2>0\), so \(g'(x)>0\) for all sufficiently negative \(x\). By the intermediate value theorem, \(g'\) has a zero strictly smaller than \(x_1\).

Now let \(x_1<\dots<x_r\) be all distinct zeros of \(g\), with multiplicities \(k_1,\dots,k_r\), so \(\sum_i k_i=N(g)=V+1\). As above, on \([x_1,x_r]\) the derivative \(g'\) has at least \(\sum_i(k_i-1)+(r-1)=N(g)-1=V\) zeros counted with multiplicity. The zero of \(g'\) strictly below \(x_1\) is an additional, distinct zero, so \(N(g')\ge V+1\), contradicting \(N(g')\le V\). This contradiction completes the induction. \(\square\)

---

## 4. Proof of Theorem 0.1

Each of the functions \(f_A,f_B,f_C,f_D\) is of the form \(\sum_\lambda c_\lambda \lambda^s=\sum_\lambda c_\lambda e^{s\log\lambda}\) with distinct positive \(\lambda\)'s ordered as
\[
3-\sqrt3<2<4<3+\sqrt3
\]
(the inequalities \(3-\sqrt3>0\), \(3-\sqrt3<2\), \(2<4\), \(4<3+\sqrt3\) are immediate from \(\sqrt3>1\)). So Lemma 3.1 applies with \(s\) as variable. We also use:
\[
f_A(1)=f_B(1)=f_C(1)=f_D(1)=0
\]
because \(L_{uv}=0\) for non-edges, and
\[
f_A(2)=1,\qquad f_B(2)=2,\qquad f_C(2)=1,\qquad f_D(2)=2,
\]
because \((L^2)_{uv}\) is the number of common neighbours.

### Type A
The nonzero coefficients are \(-(1+\sqrt3)/12<0\) at \(\lambda=3-\sqrt3\) and \((\sqrt3-1)/12>0\) at \(\lambda=3+\sqrt3\); the sign sequence is \((-,+)\), with \(V=1\). By Lemma 3.1, \(f_A\) has at most one real zero; since \(f_A(1)=0\), it has no other zero. As \(f_A(2)=1>0\) and \(f_A\) is continuous, \(f_A(s)>0\) for all \(s>1\).

### Type B
The coefficient sign sequence at \(3-\sqrt3,\,2,\,4,\,3+\sqrt3\) (ignoring the zero coefficient at \(4\)) is \((+,-,+)\), so \(V=2\); \(f_B\) has at most two real zeros counted with multiplicity. We claim \(f_B\) has no zero in \((1,\infty)\). Suppose \(z>1\) were such a zero. Since \(1<z\), the zeros \(1\) and \(z\) already have total multiplicity at least \(2\); hence both are simple, there are no other zeros, \(f_B\) has constant sign on \((1,z)\) and on \((z,\infty)\), and these signs are opposite. Now
\[
f_B(s)=\frac{(3-\sqrt3)^s+(3+\sqrt3)^s}{6}-2^{s-1}
\]
is analytic, with
\[
f_B'(1)=\frac{(3-\sqrt3)\log(3-\sqrt3)+(3+\sqrt3)\log(3+\sqrt3)}{6}-\log2.
\]
Using \(3-\sqrt3>1\) (so \(\log(3-\sqrt3)>0\)) and \(3+\sqrt3>4\) (so \(\log(3+\sqrt3)>2\log2\)),
\[
f_B'(1)>\frac{(3+\sqrt3)\cdot2\log2}{6}-\log2
=\frac{\sqrt3}{3}\log2>0.
\]
Thus \(f_B(s)>0\) for all \(s>1\) sufficiently close to \(1\). If \(z>2\), then \(f_B>0\) on \((z,\infty)\) because \(f_B(s)\to+\infty\) as \(s\to\infty\) (the coefficient of the largest exponential is \(+1/6\)), while \(2\in(1,z)\) would give \(f_B(2)<0\), contradicting \(f_B(2)=2\). If \(1<z<2\), then \(f_B>0\) on \((z,\infty)\) again (it contains \(2\)), hence \(f_B<0\) on \((1,z)\), contradicting positivity just to the right of \(1\). The case \(z=2\) is excluded by \(f_B(2)=2\). Hence no zero \(z>1\) exists, and since \(f_B(2)>0\), \(f_B(s)>0\) for all \(s>1\).

### Type C
The coefficient sign sequence at \(3-\sqrt3,\,2,\,4,\,3+\sqrt3\) is \((-,-,+,-)\), so \(V=2\); \(f_C\) has at most two real zeros counted with multiplicity. We have \(f_C(1)=0\), \(f_C(2)=1>0\), while \(f_C(s)\to-\infty\) as \(s\to\infty\) (largest coefficient is \(-1/12\)). By the intermediate value theorem there is a zero \(s^*\in(2,\infty)\). The zeros \(1\) and \(s^*\) have total multiplicity at least \(2\), so both are simple, there are no other zeros, and the sign is constant on \((1,s^*)\) and on \((s^*,\infty)\). Since \(2\in(1,s^*)\) and \(f_C(2)=1>0\), we have \(f_C>0\) on \((1,s^*)\); since \(f_C(s)\to-\infty\), we have \(f_C<0\) on \((s^*,\infty)\). In particular the zero \(s^*\) is unique in \((1,\infty)\).

### Type D
The coefficient sign sequence at \(3-\sqrt3,\,2,\,4,\,3+\sqrt3\) is \((+,-,-,+)\), so \(V=2\); \(f_D\) has at most two real zeros counted with multiplicity. Here
\[
f_D(s)=\frac{(2+\sqrt3)(3+\sqrt3)^s+(2-\sqrt3)(3-\sqrt3)^s}{12}-2^{s-2}-4^{s-1}.
\]
At \(s=1\),
\[
f_D'(1)=\frac{(9+5\sqrt3)\log(3+\sqrt3)+(9-5\sqrt3)\log(3-\sqrt3)}{12}-\frac52\log2.
\]
Since \(9-5\sqrt3>0\) and \(\log(3-\sqrt3)>0\), and since \(9+5\sqrt3>0\) and \(\log(3+\sqrt3)>2\log2\),
\[
f_D'(1)>\frac{(9+5\sqrt3)\cdot2\log2}{12}-\frac52\log2
=\left(\frac{9+5\sqrt3}{6}-\frac52\right)\log2
=\frac{5\sqrt3-6}{6}\log2>0.
\]
Thus \(f_D>0\) just to the right of \(1\). Also \(f_D(2)=2>0\) and \(f_D(s)\to+\infty\) as \(s\to\infty\). The same argument as for Type B shows that an extra zero \(z>1\) (which would force exactly two simple zeros \(1,z\) and opposite signs on \((1,z)\) and \((z,\infty)\)) is impossible. Hence \(f_D(s)>0\) for all \(s>1\).

This proves all statements of Theorem 0.1 except the numerical brackets for \(s^*\), which are established in §5.

---

## 5. Exact location of \(s^*\)

For integer \(s=n\ge1\), write \(t_n:=(3+\sqrt3)^n+(3-\sqrt3)^n\). The sequence satisfies \(t_0=2\), \(t_1=6\) and \(t_n=6t_{n-1}-6t_{n-2}\), so
\[
t_2=24,\quad t_3=108,\quad t_4=504,\quad t_5=2376,\quad t_6=11232,\quad t_7=53136.
\]
Hence, with \(F(s)=12f_C(s)=3\cdot4^s-3\cdot2^s-t_s\),
\[
F(6)=3\cdot4096-3\cdot64-11232=864>0,\qquad
F(7)=3\cdot16384-3\cdot128-53136=-4368<0.
\]
Since \(s^*\) is the unique zero of \(F\) in \((1,\infty)\), it follows rigorously that
\[
6<s^*<7.
\]
In particular \(s^*\notin\mathbb Z\).

For the finer decimal bracket, interval arithmetic (directed rounding at 80 decimal digits, `mpmath.iv`) applied to \(F\) gives
\[
F(6.46807391614758)\in[+3.26\times10^{-11},+3.27\times10^{-11}],
\]
\[
F(6.46807391614759)\in[-4.53\times10^{-12},-4.52\times10^{-12}],
\]
so \(6.46807391614758<s^*<6.46807391614759\). A high-precision solve of \(F(s)=0\) yields \(s^*=6.4680739161475887831135810341\ldots\). (The bracket \(6<s^*<7\) is proved by exact integer arithmetic; the finer bracket is a certified numerical corroboration, while uniqueness is the analytic statement proved in §4.)

---

## 6. Proof of the corollaries and relation to the archive

**Corollary 0.2(1).** By Theorem 0.1, for \(1<s<s^*\) all eight distance-2 entries are positive; at \(s=s^*\) the six entries of types A, B, D are still positive; for \(s>s^*\) those same six entries remain positive (their positivity on all of \((1,\infty)\) was proved in §4). Hence for every \(s>1\) there is a positive off-diagonal entry \((L^s)_{uv}>0\). The defining condition of a weighted graph Laplacian requires all off-diagonal entries to be \(\le0\), so \(L^s\) is not a weighted graph Laplacian. By the equivalence established in Part V of the archive (Lemma 2.1 there), the maximum principle and positivity of \(e^{-tL^s}\) fail.

**Corollary 0.2(2).** By §5, \(6<s^*<7\), so \(s^*\) is non-integer. By Theorem 0.1(2), \((L^{s^*})_{05}=(L^{s^*})_{34}=0\). Therefore the assertion "\(L^s\) is entrywise nonzero for every non-integer \(s>1\)" is false.

**Relation to archived inputs.** Part V of the archive proves that for every connected non-complete graph some distance-2 entry is positive for \(s\) near \(1\) and at \(s=2\), exhibits a six-vertex graph where \((L^{10})_{05}<0\), and lists as open points (i) the exact positivity set for a fixed graph and (ii) whether \(L^s\) is entrywise nonzero at every non-integer \(s>1\). The present report answers both for the explicit graph \(G^*\): the exact positivity set is \((1,s^*)\), and a zero entry occurs at the non-integer order \(s^*\). The graph \(G^*\) is different from the archive's six-edge example; its spectrum lies in \(\mathbb Q(\sqrt3)\) and all its non-edges are at distance \(2\), which makes the exact table and the uniqueness proof transparent. No archived theorem is needed in the proof above; the archived Part V supplies only the definitions, the conventions and the open questions.

---

## 7. Verification

`verify.py` is deterministic and uses exact arithmetic in \(\mathbb Q(\sqrt3)\) (`fractions.Fraction`) for all spectral and sign-pattern checks, plus high-precision interval arithmetic and a direct numerical eigendecomposition as corroboration. It checks, among other things:

* the graph, connectivity, the eight distance-2 pairs and the characteristic polynomial;
* the six explicit eigenvectors, their eigenvalues, orthogonality and norms, and the projector identities \(\sum P_\lambda=I\), \(P_\lambda^2=P_\lambda\), \(P_\lambda P_\mu=0\);
* the exact coefficient table for all eight pairs;
* the exact values \(f(1)=0\), \(f(2)\in\{1,2\}\), and \(F(6)=864>0>F(7)=-4368\);
* the coefficient sign sequences and the Descartes bounds \(V=1,2,2,2\);
* the derivative inequalities proving \(f_B'(1)>0\), \(f_D'(1)>0\);
* the certified interval bracket \(6.46807391614758<s^*<6.46807391614759\) and the estimate \(s^*\approx6.468073916147588783\);
* numerical agreement, at the sample orders \(0.5,1.001,1.5,2,3,4,5,6,6.4,6.5,7,10\), between the closed formulas and the direct eigendecomposition of \(L^s\), together with the sign pattern.

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED` (304 individual checks).
