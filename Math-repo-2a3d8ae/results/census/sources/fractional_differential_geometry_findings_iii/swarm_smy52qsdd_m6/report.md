# All-order positivity of distance-two entries of the spectral fractional Laplacian on cycles

**Member:** `m6` — **swarm:** `smy52qsdd` — **direction:** `d1` (Part V / DG5, cycle-family positivity and zero set).

**Status.** Complete, self-contained theorem with proof, exact hypotheses, deterministic verification in `verify.py` (output in `verify_output.txt`, 2863 checks, ending in `ALL CHECKS PASSED`). No claim of literature priority is made; provenance is separated in `sources.md`.

---

## 0. Results

Let $N\ge 4$ and let $C_N$ be the cycle graph with vertex set $\mathbb Z/N\mathbb Z$ and edges $\{j,j+1\}$. Let $L_N=D-A$ be its combinatorial graph Laplacian and, for $s>0$, let

$$
L_N^s:=\sum_{k=1}^{N-1}\lambda_{N,k}^{\,s}\,\phi_{N,k}\phi_{N,k}^{\mathsf T},
\qquad
\lambda_{N,k}:=4\sin^2\!\left(\frac{\pi k}{N}\right),
\tag{0.1}
$$

be the spectral fractional graph Laplacian of Part V of the archive, where $0=\lambda_{N,0}<\lambda_{N,1}\le\cdots\le\lambda_{N,N-1}$ and $\phi_{N,k}$ are the orthonormal cycle eigenvectors recalled in (1.1) below.

**Theorem 0.1 (exact positivity set of distance-two entries on cycles).**
*Let $N\ge 4$ and let $u\ne v$ be vertices of $C_N$ at graph distance $2$. Then*

$$
(L_N^s)_{uv}>0\qquad\text{for every }s>1.
\tag{0.2}
$$

*Moreover $(L_N^1)_{uv}=0$, and $(L_N^s)_{uv}<0$ for every $0<s<1$. Consequently the exact positivity set is*

$$
\bigl\{\,s>0:\ (L_N^s)_{uv}>0\,\bigr\}=(1,\infty),
\tag{0.3}
$$

*independently of $u,v$ and of $N\ge4$.*

**Theorem 0.2 (all non-adjacent entries for $1<s<2$).**
*For every $N\ge4$ and every $1<s<2$:*

1. *if $u,v$ are non-adjacent vertices of $C_N$, then $(L_N^s)_{uv}>0$;*
2. *if $u,v$ are adjacent vertices of $C_N$, then $(L_N^s)_{uv}<0$.*

Thus for $1<s<2$ the cycle fractional Laplacian has exactly the sign pattern "negative on edges, positive on non-edges" off the diagonal.

**Corollary 0.3 (all-order failure of the Markov property on cycles).**
*For every $N\ge4$ and every $s>1$, the matrix $L_N^s$ has a strictly positive off-diagonal entry (any distance-two pair). Hence $L_N^s$ is not a weighted graph Laplacian; the maximum principle and positivity of the semigroup $e^{-tL_N^s}$ fail at every order $s>1$. Together with the archived theorem for $0<s\le1$, the Markov order set of $L_N^s$ on every cycle is exactly $(0,1]$.*

This gives an infinite family of connected non-complete graphs on which every distance-two entry stays positive for all $s>1$ (so Markov failure holds at every $s>1$). In contrast, on the explicit six-vertex graph of the accepted report `swarm_smy518nlu_m5`, the two distance-two pairs of type C have positive entry in $(1,s^*)$, vanish at $s^*\approx6.468$, and become negative for $s>s^*$ (while six other distance-two pairs stay positive). Thus all-order positivity of a fixed distance-two pair is not universal among non-complete graphs; the cycle family settles it in the positive direction for every cycle and every distance-two pair, resolving the cycle instance of Part V's open point 1.

---

## 1. Setting, cycle spectrum, and archived inputs

We use exactly the conventions of Part V of `results/fractional_differential_geometry_findings.tex` (swarm `smy3n6sgg`, member `m1`). For $C_N$, $N\ge4$, the Laplacian is $L_N=D-A$: diagonal entries $2$, entries $-1$ at the two neighbours, and $0$ elsewhere. Its eigenvalues and orthonormal eigenvectors are

$$
\lambda_{N,k}=4\sin^2\!\left(\frac{\pi k}{N}\right)=2-2\cos\!\left(\frac{2\pi k}{N}\right),
\qquad
\phi_{N,k}(m)=\frac1{\sqrt N}e^{2\pi i km/N},
\quad k=0,\ldots,N-1.
\tag{1.1}
$$

For $s>0$, $L_N^s$ is defined by (0.1). Since $\lambda_{N,N-k}=\lambda_{N,k}$, the entries of $L_N^s$ are real and, for $0\le d\le N-1$,

$$
(L_N^s)_{0,d}
 =\frac1N\sum_{k=1}^{N-1}\lambda_{N,k}^{\,s}\cos\!\left(\frac{2\pi kd}{N}\right).
\tag{1.2}
$$

In particular, for distance $2$,

$$
F_N(s):=N\,(L_N^s)_{0,2}
 =\sum_{k=1}^{N-1}\lambda_{N,k}^{\,s}\cos\!\left(\frac{4\pi k}{N}\right),
 \qquad s\in\mathbb R,
\tag{1.3}
$$

where for real $s$ and $\lambda>0$ we use the positive real power $\lambda^s=e^{s\log\lambda}$.

We use the following archived facts of Part V (they are inputs, not new claims):

* **(A1)** For every connected graph and every $0<s<1$, all off-diagonal entries of $L^s$ are strictly negative: $(L^s)_{uv}<0$ for $u\ne v$ (Theorem 3.1(1), formula (3.1)).
* **(A2)** For a connected graph, a Laplacian $L$, and non-adjacent vertices $u\ne v$,
  $$
  (L\log L)_{uv}=\int_0^\infty t\,(L+tI)^{-1}_{uv}\,dt>0
  \qquad\text{(Lemma 3.2)}.
  \tag{1.4}
  $$
* **(A3)** For $t>0$, every entry of $(L+tI)^{-1}$ is strictly positive, and for $0<\alpha<1$,
  $$
  (L^\alpha)_{uv}=-\frac{\sin(\pi\alpha)}{\pi}\int_0^\infty t^\alpha\,(L+tI)^{-1}_{uv}\,dt
  \qquad (u\ne v)
  \qquad\text{(Lemma 2.1 and formula (2.2))}.
  \tag{1.5}
  $$

For completeness, here is the short proof of (A2) recalled from the archive: let $h(t)=(L+tI)^{-1}_{uv}$. By (A3), $h(t)>0$ for $t>0$. As $t\downarrow0$, only the constant eigenvector contributes a singular term, so $h(t)=1/(nt)+O(1)$; as $t\to\infty$, the expansion $(L+tI)^{-1}=t^{-1}I-t^{-2}L+t^{-3}L^2+O(t^{-4})$ and the conditions $u\ne v$, $L_{uv}=0$ give $h(t)=O(t^{-3})$. Hence $I(s)=\int_0^\infty t^s h(t)\,dt$ is finite and continuously differentiable near $s=1$. By (1.5), $(L^s)_{uv}=-(\sin\pi s/\pi)I(s)$ for $0<s<1$; both sides extend differentiably to $s=1$, and differentiating at $s=1$ (where $\sin\pi s=0$ and $(\sin\pi s)'=\pi\cos\pi=-\pi$) gives $(L\log L)_{uv}=I(1)=\int_0^\infty t h(t)\,dt>0$.

We also use the elementary facts $(L_N^1)_{02}=0$ because $0$ and $2$ are not adjacent in $C_N$ for $N\ge4$, and that $L\mapsto L^s$ is differentiable at $s=1$ with derivative $L\log L$ (with $0\log0:=0$), by finite-dimensional functional calculus.

---

## 2. Spectral reduction and the sign pattern of the coefficients

Put

$$
M:=\left\lfloor\frac N2\right\rfloor,\qquad
m_{N,k}:=\begin{cases}2,&1\le k<M\text{ or }N\text{ odd},\\[2pt]1,&N\text{ even and }k=M,\end{cases}
\tag{2.1}
$$
and
$$
a_{N,k}:=m_{N,k}\cos\!\left(\frac{4\pi k}{N}\right),\qquad
1\le k\le M.
\tag{2.2}
$$

The eigenvalues $\lambda_{N,1}<\lambda_{N,2}<\cdots<\lambda_{N,M}$ are distinct because $\sin(\pi k/N)$ is strictly increasing on $(0,\pi/2]$ for $k=1,\ldots,M$; the multiplicity of $\lambda_{N,k}$ in the spectrum of $L_N$ is $m_{N,k}$. Grouping equal eigenvalues in (1.3) gives the finite exponential sum

$$
F_N(s)=\sum_{k=1}^{M} a_{N,k}\,\lambda_{N,k}^{\,s}
     =\sum_{k=1}^{M} a_{N,k}\,e^{\,s\log\lambda_{N,k}},
\qquad s\in\mathbb R.
\tag{2.3}
$$

We delete from (2.3) those $k$ for which $a_{N,k}=0$.

**Lemma 2.1 (at most two coefficient sign changes).**
*Order the nonzero coefficients in (2.3) by increasing $k$ (equivalently by increasing exponent $\mu_{N,k}=\log\lambda_{N,k}$). Their sign sequence has at most two sign changes. Moreover the coefficient of the largest exponent $\lambda_{N,M}$ is strictly positive.*

*Proof.* Since $m_{N,k}>0$, the sign of $a_{N,k}$ equals the sign of $\cos(4\pi k/N)$. Set $\varphi_k:=4\pi k/N$. For $1\le k\le M$ we have $0<\varphi_k\le2\pi$ (with equality only when $N$ is even and $k=M=N/2$). On $(0,2\pi]$ the cosine is positive on $(0,\pi/2)\cup(3\pi/2,2\pi]$, zero at $\pi/2$ and $3\pi/2$, and negative on $(\pi/2,3\pi/2)$. As $k$ increases, $\varphi_k$ strictly increases, so its sign sequence can pass from positive to negative, and then from negative to positive, at most once each: at most two sign changes after zeros are deleted.

For the last coefficient: if $N=2M$ is even then $a_{N,M}=1>0$. If $N=2M+1$ is odd then
$$
a_{N,M}=2\cos\!\left(\frac{4\pi M}{N}\right)
       =2\cos\!\left(2\pi-\frac{2\pi}{N}\right)
       =2\cos\!\left(\frac{2\pi}{N}\right)>0,
$$
because $N\ge5$ gives $0<2\pi/N<2\pi/5<\pi/2$. $\square$

---

## 3. A classical variation-diminishing lemma

We use the classical Descartes rule for real exponential sums (the same elementary lemma used in the accepted report `swarm_smy518nlu_m5`; a proof is included for self-containment).

**Lemma 3.1.** *Let $r\ge1$, let $\mu_1<\cdots<\mu_r$ be real numbers and let $c_1,\ldots,c_r$ be nonzero real numbers. Let $V(c_1,\ldots,c_r)$ be the number of indices $j\in\{1,\ldots,r-1\}$ with $c_jc_{j+1}<0$. Then the entire function*

$$
f(x)=\sum_{j=1}^{r} c_j e^{\mu_j x}
$$

*has at most $V(c_1,\ldots,c_r)$ real zeros, counted with multiplicity.*

*Proof.* We use induction on $r$. For $r=1$, $f=c_1e^{\mu_1x}$ has no zeros. For $r\ge2$, put $g(x)=e^{-\mu_1x}f(x)=c_1+\sum_{j=2}^{r}c_je^{(\mu_j-\mu_1)x}$. Then $g$ has the same zeros with the same multiplicities as $f$, and
$$
g'(x)=\sum_{j=2}^{r}c_j(\mu_j-\mu_1)e^{(\mu_j-\mu_1)x}.
$$
The coefficients $c_j(\mu_j-\mu_1)$ for $j\ge2$ have the signs of $c_2,\ldots,c_r$, so by induction $N(g')\le V(c_2,\ldots,c_r)=:V'$, where $N(h)$ denotes the number of real zeros of $h$ counted with multiplicity.

For a $C^1$ function with finitely many zeros, $N(g)\le N(g')+1$: if $x_1<\cdots<x_\ell$ are its distinct zeros with multiplicities $k_1,\ldots,k_\ell$, then $g'$ vanishes at $x_i$ to multiplicity $k_i-1$ and, by Rolle, at least once in each interval $(x_i,x_{i+1})$, so $N(g')\ge \sum_i(k_i-1)+(\ell-1)=N(g)-1$.

If $c_1c_2<0$, then $V=V'+1$ and $N(g)\le N(g')+1\le V'+1=V$. If $c_1c_2>0$, then $V=V'$; assume for contradiction $N(g)\ge V+1$. Then necessarily $N(g)=V+1$ and $N(g')=V$. Replacing $g$ by $-g$ if necessary, take $c_1>0$ and hence $c_2>0$. Then $g(x)\to c_1>0$ as $x\to-\infty$ and $g'(x)=c_2(\mu_2-\mu_1)e^{(\mu_2-\mu_1)x}(1+o(1))>0$ for large negative $x$. Since $g$ has zeros, let $x_1$ be its smallest zero; then $g>0$ on $(-\infty,x_1)$ and $g'$ must be negative somewhere to the left of $x_1$ (otherwise $g$ would be nondecreasing there, contradicting $g(x_1)=0$ and $g>0$ on the left). By continuity $g'$ then has a zero strictly smaller than $x_1$ in addition to the $N(g)-1=V$ zeros forced by Rolle on $[x_1,x_\ell]$. Thus $N(g')\ge V+1$, a contradiction. $\square$

---

## 4. Proof of Theorem 0.1

Let $N\ge4$. We apply Lemma 3.1 to the function $F_N$ in (2.3). By Lemma 2.1, after deleting zero coefficients, the distinct exponents $\mu_{N,k}=\log\lambda_{N,k}$ are strictly increasing, the coefficients are nonzero, and their sign sequence has at most two sign changes. Therefore

$$
F_N \text{ has at most two real zeros, counted with multiplicity.}
\tag{4.1}
$$

We record three exact properties of $F_N$.

**(i) $F_N(1)=0$.** Indeed, by (1.3) and the spectral formula at $s=1$, $F_N(1)=N(L_N^1)_{02}=N(L_N)_{02}=0$, since $0$ and $2$ are not adjacent in $C_N$ for $N\ge4$.

**(ii) $F_N'(1)>0$.** Since $F_N(s)=N(L_N^s)_{02}$, differentiating at $s=1$ gives
$$
F_N'(1)=N\,(L_N\log L_N)_{02}.
\tag{4.2}
$$
The archived Lemma 3.2 (fact (A2)) gives $(L_N\log L_N)_{02}>0$ because $0$ and $2$ are non-adjacent. Hence $F_N'(1)>0$. In particular $s=1$ is a simple zero of $F_N$.

**(iii) $F_N(s)\to+\infty$ as $s\to+\infty$.** By (2.3) and Lemma 2.1, the coefficient $a_{N,M}$ of the largest exponent $\lambda_{N,M}$ is strictly positive, while all other eigenvalues are strictly smaller than $\lambda_{N,M}$. Hence
$$
F_N(s)=a_{N,M}\,\lambda_{N,M}^{\,s}\bigl(1+o(1)\bigr)\longrightarrow+\infty
\qquad(s\to+\infty).
\tag{4.3}
$$

Now suppose for contradiction that there exists $z>1$ with $F_N(z)=0$. Since $1$ is a simple zero by (ii) and $F_N$ has at most two real zeros counted with multiplicity by (4.1), the zero $z$ must be simple and there are no other real zeros of $F_N$. Because $F_N'(1)>0$, the function $F_N$ is strictly positive immediately to the right of $1$; having no zeros in $(1,z)$, it is positive on $(1,z)$. Since $z$ is simple, the sign changes at $z$, so $F_N(s)<0$ for all $s>z$. This contradicts (iii). Hence $F_N$ has no zero in $(1,\infty)$. Together with $F_N'(1)>0$ and continuity, this yields

$$
F_N(s)>0\qquad\text{for every }s>1.
$$

By (1.3), $(L_N^s)_{02}=F_N(s)/N>0$ for all $s>1$. Since the dihedral automorphism group of $C_N$ acts transitively on the unordered pairs at graph distance $2$, the same holds for every distance-two pair $u,v$.

At $s=1$, $(L_N^1)_{uv}=L_{uv}=0$ for non-adjacent $u,v$. For $0<s<1$, the archived Theorem 3.1(1), fact (A1), gives $(L_N^s)_{uv}<0$. Therefore (0.3) holds. $\square$

---

## 5. Proof of Theorem 0.2: all non-adjacent entries for $1<s<2$

Let $N\ge4$, write $s=1+\alpha$ with $0<\alpha<1$, and let $M=\lfloor N/2\rfloor$. Since $L_N^{1+\alpha}=L_N L_N^\alpha$ by the spectral calculus, we can compute the entries of $L_N^{1+\alpha}$ from those of $L_N^\alpha$ and the three nonzero entries of row $0$ of $L_N$.

By vertex-transitivity and dihedral symmetry of $C_N$, there are numbers $c_\alpha(k)>0$ ($1\le k\le M$) such that

$$
(L_N^\alpha)_{uv}=-c_\alpha(k)\qquad\text{whenever }\operatorname{dist}_{C_N}(u,v)=k,
\tag{5.1}
$$

with positivity exactly the archived fact (A1). We need two monotonicity properties of $c_\alpha$.

**Lemma 5.1.** *For every $0<\alpha<1$, the sequence $c_\alpha(1),\ldots,c_\alpha(M)$ is strictly decreasing, and it is strictly convex in the interior sense: for $2\le k\le M-1$,*

$$
c_\alpha(k-1)-2c_\alpha(k)+c_\alpha(k+1)>0.
\tag{5.2}
$$

*Proof.* Fix $t>0$ and define
$$
h_t(d):=((L_N+tI)^{-1})_{0,v_d},\qquad v_d=d\in\mathbb Z/N\mathbb Z,
\tag{5.3}
$$
so that $h_t(N-d)=h_t(d)$ and $h_t(d)>0$ for all $d$ by archived Lemma 2.1. Extend $h_t$ to $d=0,1,\ldots,N$ by $h_t(N)=h_t(0)$. For every $d\in\{1,\ldots,N-1\}$, the vector $h_t$ satisfies $(L_N+tI)h_t=\delta_0$ at coordinate $d\ne0$, namely
$$
(2+t)h_t(d)-h_t(d-1)-h_t(d+1)=0.
\tag{5.4}
$$
Therefore
$$
h_t(d-1)-2h_t(d)+h_t(d+1)=t\,h_t(d)>0,
\qquad 1\le d\le N-1.
\tag{5.5}
$$

Let $\delta_d:=h_t(d)-h_t(d-1)$ for $1\le d\le N$. Then (5.5) says $\delta_{d+1}>\delta_d$ for all $1\le d\le N-1$, while $\sum_{d=1}^Nh_t(d)-h_t(d-1)=h_t(N)-h_t(0)=0$, and symmetry gives $\delta_{N-d+1}=-\delta_d$. Hence $\delta_d<0$ whenever $d<N-d+1$, i.e. $2d<N+1$; in particular
$$
h_t(0)>h_t(1)>\cdots>h_t(M)>0.
\tag{5.6}
$$
Integrating the archived subordination identity (A3), formula (1.5), gives
$$
c_\alpha(k)=\frac{\sin(\pi\alpha)}{\pi}\int_0^\infty t^\alpha\,h_t(k)\,dt,
\qquad 1\le k\le M.
\tag{5.7}
$$
The weight $t^\alpha$ is positive on $(0,\infty)$, so (5.6) implies that $c_\alpha(k)$ is strictly decreasing. Likewise, for $2\le k\le M-1$, (5.5) gives
$$
\begin{aligned}
c_\alpha(k-1)-2c_\alpha(k)+c_\alpha(k+1)
 &=\frac{\sin(\pi\alpha)}{\pi}\int_0^\infty t^\alpha
   \bigl(h_t(k-1)-2h_t(k)+h_t(k+1)\bigr)\,dt\\
 &=\frac{\sin(\pi\alpha)}{\pi}\int_0^\infty t^{\alpha+1}h_t(k)\,dt>0.
\end{aligned}
$$
This proves the lemma. $\square$

We now compute the entries of $L_N^{1+\alpha}=L_NL_N^\alpha$. Fix vertex $0$ and let vertex $d\ne0$. Since row $0$ of $L_N$ has $L_{0,0}=2$ and $L_{0,1}=L_{0,N-1}=-1$,

$$
(L_N^{1+\alpha})_{0,d}
 =2(L_N^\alpha)_{0,d}-(L_N^\alpha)_{1,d}-(L_N^\alpha)_{N-1,d}.
\tag{5.8}
$$

**Non-adjacent pairs.** By reflection $d\mapsto N-d$ we may assume $2\le d\le M$.

* If $2\le d\le M-1$, then $\operatorname{dist}(0,d)=d$, $\operatorname{dist}(1,d)=d-1$ and $\operatorname{dist}(N-1,d)=d+1$. By (5.1) and (5.8),
  $$
  (L_N^{1+\alpha})_{0,d}
   =-2c_\alpha(d)+c_\alpha(d-1)+c_\alpha(d+1)>0
  $$
  by (5.2).

* If $N=2M$ is even and $d=M$, then both neighbours $1$ and $N-1$ of $0$ are at distance $M-1$ from $d$, so
  $$
  (L_N^{1+\alpha})_{0,M}
   =-2c_\alpha(M)+2c_\alpha(M-1)=2\bigl(c_\alpha(M-1)-c_\alpha(M)\bigr)>0
  $$
  by strict decrease.

* If $N=2M+1$ is odd and $d=M$, then $\operatorname{dist}(1,M)=M-1$ and $\operatorname{dist}(N-1,M)=M$, so
  $$
  (L_N^{1+\alpha})_{0,M}
   =-2c_\alpha(M)+c_\alpha(M-1)+c_\alpha(M)
   =c_\alpha(M-1)-c_\alpha(M)>0
  $$
  by strict decrease.

This proves part 1 of Theorem 0.2.

**Adjacent pairs.** Put $d=1$ in (5.8). Let $d_\alpha:=(L_N^\alpha)_{11}=(L_N^\alpha)_{00}$, which is independent of the vertex by vertex-transitivity. Since $(L_N^\alpha)_{0,1}=-c_\alpha(1)$ and $(L_N^\alpha)_{N-1,1}=-c_\alpha(2)$, we get
$$
(L_N^{1+\alpha})_{0,1}
 =-2c_\alpha(1)-d_\alpha+c_\alpha(2)<0,
\tag{5.9}
$$
because $0<c_\alpha(2)<c_\alpha(1)$ and $d_\alpha>0$. (Here $d_\alpha>0$ follows from row sums: $0=(L_N^\alpha\mathbf 1)_0=d_\alpha-\sum_{v\ne0}c_\alpha(\operatorname{dist}(0,v))$, so $d_\alpha>0$.) This proves part 2. By vertex-transitivity, the signs hold for all pairs. $\square$

---

## 6. Corollaries, contrast, and relation to Part V's open points

* From Theorem 0.1 and the archived negativity for $0<s<1$, the exact positivity set of distance-two entries on every cycle is $(1,\infty)$. The zero at $s=1$ is isolated and simple (indeed $F_N'(1)>0$).
* By Theorem 0.2, for $1<s<2$ every non-adjacent pair has positive entry, while every edge has negative entry. At the integer order $s=2$, the archived locality/bandwidth Proposition 3.5 gives $(L_N^2)_{uv}=0$ whenever $\operatorname{dist}(u,v)>2$ (for instance $(L_N^2)_{0,3}=0$ for $N\ge6$), so positivity on all non-edges does not extend to $s=2$. The cycle family nevertheless keeps every distance-two entry positive at all orders $s>1$.
* Corollary 0.3 extends the archived near-$1$/at-$2$ failure statement to every $s>1$ on every cycle. Together with the six-vertex accepted report (`swarm_smy518nlu_m5`), where the two type-C distance-two pairs stop being positive above $s^*\approx6.468$ (while six other distance-two pairs remain positive for all $s>1$), this shows that all-order positivity of every distance-two pair is graph-dependent; cycles form an explicit infinite family with positivity of all distance-two pairs for all $s>1$.

---

## 7. Deterministic verification

`verify.py` is deterministic (no random input) and runs in under one second. It checks:

1. For all $N=4,\ldots,200$, using exact integer arithmetic for the sign of $\cos(4\pi k/N)$: the multiplicity grouping, the fact that the ordered nonzero coefficients have at most two sign changes, the positivity of the largest-exponent coefficient, and strict increase of the distinct eigenvalues.
2. For $N=4,\ldots,40$ with 60-digit `mpmath` arithmetic: $F_N(1)=0$, $F_N(2)=N$ (with $F_4(2)=8$), $F_N'(1)>0$, and $F_N(s)>0$ on a grid of 18 orders $s>1$ including $1.0001$ and $20$.
3. For $N\in\{4,5,6,7,8,9,10,12,15,20,25,30\}$: independent `numpy` eigendecomposition of the cycle Laplacian reproduces $(L_N^s)_{0,2}$ and $(L_N\log L_N)_{0,2}$, including the correct signs in $0<s<1$, at $s=1$, and in $s>1$.
4. For $N\in\{4,5,6,7,8,9,10,12,15,18\}$ and $\alpha\in\{0.1,0.3,0.5,0.7,0.9\}$: positivity, strict decrease and strict convexity of $c_\alpha(k)$, positivity of all non-adjacent entries of $L_N^{1+\alpha}$, and negativity of edge entries, with an additional direct eigendecomposition check at $s=3/2$.
5. For $N\in\{4,5,6,7,8,9,10,12,15,20\}$: the archived negativity of distance-two entries for $0<s<1$ and the zero at $s=1$.

The script output `verify_output.txt` lists 2863 passed checks and ends with `ALL CHECKS PASSED`. Numerical computations corroborate the analytic proof; they do not replace it.
