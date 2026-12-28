# Finite complex fractional-moment interpolation by off-critical-line symmetric zero models

**Member:** m7, swarm `smy55x32g`  
**Status:** self-contained unconditional theorem and construction. The Riemann Hypothesis is not asserted, disproved or used as a hypothesis anywhere in the proof below. The object is the abstract class of admissible symmetric zero multisets introduced in the archived Part II report of swarm `smy3fiw8o`; no statement is made that the constructed models are zero sets of the Riemann xi-function.

---

## 0. Setup and the precise question

We use the definitions and notation of the archived report `smy3fiw8o/m2` (Part II of the findings volume).

A multiset $\mathcal Z\subset\{z\in\mathbb C:0<\Re z<1\}$ is **admissible** if:

- (A1) $\mathcal Z$ is invariant under $z\mapsto\bar z$ and under $z\mapsto 1-z$;
- (A2) $\mathcal Z$ has no finite accumulation point and $\inf_{z\in\mathcal Z}|z|>0$;
- (A3) $N_{\mathcal Z}(R):=\#\{z\in\mathcal Z:|z|\le R\}=O(R\log R)$ as $R\to\infty$.

For an admissible $\mathcal Z$ and $\Re w>1$, the **complex fractional moment** is
$$
F_{\mathcal Z}(w):=\sum_{\rho\in\mathcal Z}\rho^{-w},
\qquad \rho^{-w}:=\exp(-w\Log\rho),
$$
with the principal logarithm ($\Re\rho>0$). The series converges absolutely and locally uniformly on $\Re w>1$ (archived Theorem 2.1). The archived Theorem 4.5 proves that the *full* function $F_{\mathcal Z}(w)$ ($\Re w>1$) determines $\mathcal Z$ as a multiset, whereas Theorem 4.1 gives an infinite admissible radial-moment counterexample. The open point addressed here is the ordered finite-data question: given $w_1,\dots,w_N$ and prescribed complex values, construct explicit admissible symmetric models matching those finite values.

A finite multiset satisfying (A1) is automatically admissible: (A2) is vacuous because the set is finite and lies in $\{\Re z>0\}$, and (A3) is immediate. In this report all constructed models are finite.

### 0.1 Compatibility space

Let $N\ge1$ and let $w_1,\dots,w_N$ be distinct complex numbers with $\Re w_j>1$. Define the real subspace
$$
\mathscr C(w_1,\dots,w_N)
 :=\left\{y=(y_1,\dots,y_N)\in\mathbb C^N:
 \begin{array}{l}
 y_j\in\mathbb R\ \text{if }w_j\in\mathbb R,\\[2pt]
 y_k=\overline{y_j}\ \text{if }w_k=\overline{w_j}
 \end{array}\right\}.
\tag{0.1}
$$
Here the second condition is imposed for every pair $j,k$ with $w_k=\overline{w_j}$ (in particular $j=k$ gives $y_j\in\mathbb R$ when $w_j$ is real, and the first line is only a reminder of the real case). Any conjugation-invariant zero multiset obeys
$$
F_{\mathcal Z}(\overline w)=\overline{F_{\mathcal Z}(w)}
\tag{0.2}
$$
term by term, because $\mathcal Z=\overline{\mathcal Z}$ and $\Re w>1$ gives absolute convergence. Hence $F_{\mathcal Z}(w_j)\in\mathscr C(w_1,\dots,w_N)$. Thus compatibility is necessary. The main theorem below shows it is also sufficient.

For $a\in(0,\tfrac12)$ and $\gamma>0$, define the four-point **off-line symmetric orbit**
$$
\mathcal O(a,\gamma)
:=\Bigl\{\tfrac12+a+i\gamma,\ \tfrac12+a-i\gamma,\ 
        \tfrac12-a+i\gamma,\ \tfrac12-a-i\gamma\Bigr\}.
\tag{0.3}
$$
It is invariant under $z\mapsto\bar z$ and $z\mapsto1-z$, and all four points have $0<\Re z<1$ and $\Re z\ne\tfrac12$. Its moment vector is the vector-valued function
$$
Q(a,\gamma;w):=\sum_{\epsilon,\eta\in\{\pm1\}}
 \Bigl(\tfrac12+\epsilon a+i\eta\gamma\Bigr)^{-w},
\tag{0.4}
$$
so the $j$-th coordinate of the moment vector is $Q_j(a,\gamma):=Q(a,\gamma;w_j)$. A multiset union of orbits is again symmetric; if an orbit is repeated $k\in\mathbb N$ times we say it has multiplicity $k$.

---

## 1. Main results

### Theorem 1.1 (exact interpolation of compatible finite complex data)

Let $N\ge1$, let $w_1,\dots,w_N$ be distinct complex numbers with $\Re w_j>1$, and let $y=(y_1,\dots,y_N)\in\mathscr C(w_1,\dots,w_N)$. Then there exist finitely many pairs $(a_i,\gamma_i)\in(0,\tfrac12)\times(0,\infty)$ and positive integers $k_i$ such that the finite multiset
$$
\mathcal Z:=\biguplus_i k_i\,\mathcal O(a_i,\gamma_i)
\tag{1.1}
$$
satisfies
$$
F_{\mathcal Z}(w_j)=y_j\qquad (j=1,\dots,N).
\tag{1.2}
$$
All zeros of $\mathcal Z$ lie off the critical line $\Re z=\tfrac12$.

More quantitatively, fix any finite zero convex combination as in Lemma 4.3 below with $M$ orbit parameters. For every sufficiently large integer $K$ one can take the multiplicities to satisfy $k_i=\lfloor K\theta_i\rfloor+1$ with $k_i/K\to\theta_i>0$, and the parameters $(a_i,\gamma_i)$ converge to the fixed base points as $K\to\infty$. Consequently there are infinitely many distinct models satisfying (1.2), with total zero counts tending to infinity.

### Corollary 1.2 (finite complex moments never determine an admissible model)

For every finite list $w_1,\dots,w_N$ with $\Re w_j>1$ and every compatible data vector $y\in\mathscr C(w_1,\dots,w_N)$ there are infinitely many pairwise distinct finite admissible symmetric zero models $\mathcal Z_{K}$ (with unbounded total zero count) such that
$$
F_{\mathcal Z_K}(w_j)=y_j\qquad (j=1,\dots,N).
\tag{1.3}
$$
In particular, if $y$ is the finite moment list of any admissible model whatsoever (for instance a critical-line model, or the actual zero multiset of $\xi$), then there is an admissible model with all zeros off the critical line having exactly the same prescribed finite complex moments. Thus no finite list of complex fractional moments can certify the critical-line property, in contrast to the complete moment function in archived Theorem 4.5.

### Corollary 1.3 (optimality of the compatibility condition)

A prescribed finite list $y_j$ is realizable as $F_{\mathcal Z}(w_j)$ for an admissible conjugation-symmetric zero model if and only if $y\in\mathscr C(w_1,\dots,w_N)$.

The "only if" part is (0.2); the "if" part is Theorem 1.1. In particular, for a real exponent $w_j$ a non-real prescribed value can never occur, and conjugate exponents force conjugate values.

### Corollary 1.4 (zero-moment models exist in every compatible finite configuration)

Taking $y=0$ in Theorem 1.1, for every finite list $w_1,\dots,w_N$ with $\Re w_j>1$ there exists a nonempty finite admissible symmetric zero model $\mathcal Z$ with all zeros off the critical line and
$$
F_{\mathcal Z}(w_j)=0,\qquad j=1,\dots,N.
\tag{1.4}
$$
This gives a finite nonempty zero-moment model, a phenomenon specific to complex moments and finite interpolation (the archived radial counterexample uses infinite unions).

---

## 2. Boundary asymptotic of an off-line orbit

Put $\delta:=\tfrac12-a\in(0,\tfrac12)$ and write $\gamma=\delta\eta$ with $\eta>0$. Then (0.4) splits as
$$
Q_j(a,\gamma)=R_j(\delta,\eta)+\delta^{-w_j}G_j(\eta),
\tag{2.1}
$$
where
$$
R_j(\delta,\eta):=(1-\delta+i\delta\eta)^{-w_j}
 +(1-\delta-i\delta\eta)^{-w_j},
\tag{2.2}
$$
and
$$
G_j(\eta):=(1+i\eta)^{-w_j}+(1-i\eta)^{-w_j},
\qquad \eta>0.
\tag{2.3}
$$
The formula is exact: the two points with real part $1-\delta$ give $R_j$, and the two points with real part $\delta$ give
$$
(\delta+i\delta\eta)^{-w_j}+(\delta-i\delta\eta)^{-w_j}
 =\delta^{-w_j}\bigl((1+i\eta)^{-w_j}+(1-i\eta)^{-w_j}\bigr)
 =\delta^{-w_j}G_j(\eta),
$$
because $\delta>0$ and the arguments lie in $(-\pi/2,\pi/2)$, so the principal logarithm is additive on these products.

For fixed $\eta>0$, as $\delta\downarrow0$,
$$
R_j(\delta,\eta)\longrightarrow 1+1=2.
\tag{2.4}
$$
Two elementary facts about $G_j$ will be used.

**(G1) Real exponents change sign.** If $w=u\in(1,\infty)$ is real and $\eta>0$, writing $\theta=\arctan\eta\in(0,\pi/2)$ gives
$$
G(\eta):=(1+i\eta)^{-u}+(1-i\eta)^{-u}
 =2(1+\eta^2)^{-u/2}\cos(u\theta).
\tag{2.5}
$$
As $\theta$ runs over $(0,\pi/2)$, $u\theta$ runs over $(0,u\pi/2)$, which contains $(\pi/2,\pi)$ because $u>1$; hence $\cos(u\theta)$ takes both positive and negative values. Thus $G(\eta)$ is not one-signed on $(0,\infty)$. Also $G(0)=2\ne0$, so $G$ is not identically zero.

**(G2) Non-real exponents.** If $w=u+iv$ with $v\ne0$, then $G(\eta)$ is not identically zero on $(0,\infty)$; indeed $G(0)=2$. If $w'=\bar w$ then
$$
G_{w'}(\eta)=\overline{G_w(\eta)}.
\tag{2.6}
$$
Finally, for every complex $w$ with $\Re w>1$, $G_w$ is continuous and not identically zero.

---

## 3. The boundary cone is the whole compatibility space

Let $V:=\mathscr C(w_1,\dots,w_N)$ regarded as a real Euclidean space of dimension $d=\dim_{\mathbb R}V$ (so $d\ge N$). For a real-linear functional $\ell\in V^*$, write $\ell(y)=\Re\sum_{j=1}^N c_jy_j$ with $c_j\in\mathbb C$ (every real-linear functional on $\mathbb C^N$ has this form). We recall that the compatibility relations on $V$ identify some coefficient combinations: if $w_k=\bar w_j$, then the pair of coordinates satisfies $y_k=\bar y_j$, and its contribution to $\ell$ is
$$
\Re(c_jy_j+c_ky_k)=\Re\bigl((c_j+\bar c_k)y_j\bigr).
\tag{3.1}
$$
Hence a coefficient vector is irrelevant (gives zero on that compatible block) precisely when $c_j+\bar c_k=0$; for a real index $w_j\in\mathbb R$ the contribution is $(\Re c_j)y_j$, so it is irrelevant when $\Re c_j=0$.

**Lemma 3.1 (separation lemma).** For every nonzero real-linear functional $\ell\in V^*$ there exist $(a_+,\gamma_+),(a_-,\gamma_-)\in(0,\tfrac12)\times(0,\infty)$ such that
$$
\ell\bigl(Q(a_+,\gamma_+;w_1),\dots,Q(a_+,\gamma_+;w_N)\bigr)>0,
\qquad
\ell\bigl(Q(a_-,\gamma_-;w_1),\dots,Q(a_-,\gamma_-;w_N)\bigr)<0.
\tag{3.2}
$$
Consequently the convex cone generated by the orbit vectors $\{Q(a,\gamma;w_\bullet):a\in(0,\tfrac12),\gamma>0\}$ is dense in $V$, and $0$ is an interior point of their convex hull.

*Proof.* Group the indices $j$ by the value of $u_j:=\Re w_j$. Let $u^{(1)}>\cdots>u^{(L)}$ be the distinct real parts, and let $J_r=\{j:u_j=u^{(r)}\}$. The space $V$ decomposes as a direct sum of the compatible subspaces supported on the blocks $J_r$ (conjugate exponents have the same real part). Hence some block restriction of $\ell$ is nonzero. Let $u=u^{(r_0)}$ be the largest real part among those blocks, write $J:=J_{r_0}$, and let $v_j:=\Im w_j$ for $j\in J$.

Set $t:=-\log\delta\to+\infty$; then $\delta^{-w_j}=e^{u_jt}e^{iv_jt}$ (for any complex $w_j=u_j+iv_j$). Define the leading trigonometric-exponential expression
$$
F(t,\eta):=\Re\sum_{j\in J}c_j e^{iv_jt}G_j(\eta).
\tag{3.3}
$$
For fixed $\eta$, (2.1)–(2.4) give, as $t\to\infty$,
$$
\ell(Q(a,\gamma;w_\bullet))
 =e^{ut}F(t,\eta)+o(e^{ut}),
\qquad a=\tfrac12-e^{-t},\quad \gamma=e^{-t}\eta.
\tag{3.4}
$$
We claim that $F$ is neither identically zero nor one-signed on $\mathbb R\times(0,\infty)$.

First suppose $F\equiv0$. Since the $v_j$ are frequencies of a finite exponential polynomial, distinct frequencies have independent coefficients. If $v_j\ne0$ is unpaired in $J$ (no $k\in J$ with $v_k=-v_j$), the coefficient of $e^{iv_jt}$ is $\tfrac12c_jG_j(\eta)$, so $c_j=0$. If $J$ contains a conjugate pair $w_k=\bar w_j$ (equivalently $v_k=-v_j$), then by (2.6) the coefficient of $e^{iv_jt}$ is $\tfrac12(c_j+\bar c_k)G_j(\eta)$, hence $c_j+\bar c_k=0$ by (G1)–(G2). If $J$ contains the real index $v_j=0$, its term is $(\Re c_j)G_j(\eta)$, so $\Re c_j=0$. By the compatibility discussion (3.1), all these conditions say exactly that the restriction of $\ell$ to the block $J$ is zero, contradicting the choice of $u$. Thus $F\not\equiv0$.

Next suppose $F(t,\eta)\ge0$ for all $(t,\eta)$. For each fixed $\eta>0$, take the mean over a long $t$-interval. Since $v_j=0$ occurs at most once in $J$ (the $w_j$ are distinct and all have real part $u$), all nonzero frequencies average to zero, giving
$$
0\le \overline{F}(\eta)
   =\begin{cases}
      (\Re c_r)G_r(\eta), & \text{if the real index }r\in J\text{ exists},\\
      0,&\text{if no real index belongs to }J.
     \end{cases}
\tag{3.5}
$$
In the second case $F\equiv0$ because $F\ge0$ has zero mean on every interval in $t$; contradiction. In the first case (3.5) forces $(\Re c_r)G_r(\eta)\ge0$ for all $\eta>0$. If $\Re c_r\ne0$, this contradicts (G1), while if $\Re c_r=0$ the real term vanishes identically and the previous zero-mean argument again gives $F\equiv0$. Thus $F$ cannot satisfy $F\ge0$ identically; the same argument with $-F$ rules out $F\le0$. Hence $F$ takes some strictly positive value and some strictly negative value.

A finite exponential polynomial with real frequencies is uniformly almost periodic in $t$ (equivalently, by the standard recurrence theorem for finite exponential sums, every value taken at one $t_0$ is approximated at arbitrarily large $t$). For fixed $\eta_+$ with $F(t_0,\eta_+)>0$, choose $t_n\to\infty$ with $F(t_n,\eta_+)>0$; similarly choose $s_n\to\infty$ with $F(s_n,\eta_-)<0$ for an $\eta_-$ giving a negative value. By (3.4), for $t_n,s_n$ large enough the two signs survive in $\ell(Q(a,\gamma;w_\bullet))$, giving (3.2). $\square$

**Remark 3.2.** Lemma 3.1 is where the full flexibility of the off-line orbit is used: the parameter $\eta$ produces sign changes for real exponents, while the phases $e^{it\Im w_j}$ together with the conjugate compatibility relations handle non-real exponents. No growth assumption on $y$ enters.

---

## 4. A zero convex combination with full tangent rank

Let
$$
A:=\{\mathbf Q(a,\gamma)\in V:a\in(0,\tfrac12),\ \gamma>0\},
\qquad \mathbf Q(a,\gamma):=(Q(a,\gamma;w_1),\dots,Q(a,\gamma;w_N)).
\tag{4.1}
$$

**Lemma 4.1.** The origin $0\in V$ is an interior point of $\operatorname{conv}(A)$. Consequently there exist finitely many distinct parameters $p_i^0=(a_i^0,\gamma_i^0)\in(0,\tfrac12)\times(0,\infty)$ and weights $\theta_i>0$ with $\sum_i\theta_i=1$ such that
$$
\sum_i\theta_i\,\mathbf Q(p_i^0)=0,
\tag{4.2}
$$
where $\mathbf Q(a,\gamma):=(Q(a,\gamma;w_1),\dots,Q(a,\gamma;w_N))\in V$.

*Proof.* If $0\notin\operatorname{int}\operatorname{conv}(A)$, the finite-dimensional separation theorem gives a nonzero $\ell\in V^*$ with $\ell(v)\ge0$ for all $v\in\operatorname{conv}(A)$, hence for all $v\in A$, contradicting Lemma 3.1. Thus $0$ is interior. The strengthened Carathéodory theorem says that an interior point of the convex hull of a set in a $d$-dimensional real vector space is a convex combination of $d+1$ points of the set with strictly positive weights and affinely independent (hence spanning) vectors. $\square$

**Lemma 4.2 (tangent rank).** Let $p=(a,\gamma)\in(0,\tfrac12)\times(0,\infty)$ and let
$$
D\mathbf Q(p):\mathbb R^2\longrightarrow V,\qquad
D\mathbf Q(p)(\alpha,\beta)
 :=\alpha\,\partial_a\mathbf Q(p)+\beta\,\partial_\gamma\mathbf Q(p).
\tag{4.3}
$$
Then the union of the images $D\mathbf Q(p)(\mathbb R^2)$ over $p\in(0,\tfrac12)\times(0,\infty)$ spans $V$ over $\mathbb R$.

*Proof.* Suppose all these images lie in a proper real subspace $W\subsetneq V$. Choose a nonzero $\ell\in W^\perp$. Then $\ell(\mathbf Q(p))$ has zero differential with respect to $(a,\gamma)$ at every point of the connected domain $(0,\tfrac12)\times(0,\infty)$; therefore $\ell(\mathbf Q(p))$ is constant on this domain. This contradicts Lemma 3.1, which gives two points where its values have opposite signs. $\square$

Since $V$ is finite-dimensional, Lemma 4.2 provides finitely many parameters $p_1^*,\dots,p_L^*$ whose tangent images together span $V$.

**Lemma 4.3 (augmented zero combination).** There exist finitely many distinct points $p_1^0,\dots,p_M^0\in(0,\tfrac12)\times(0,\infty)$ and strictly positive weights $\theta_1,\dots,\theta_M>0$ with $\sum_{i=1}^M\theta_i=1$ such that
$$
\sum_{i=1}^M\theta_i\,\mathbf Q(p_i^0)=0
\tag{4.4}
$$
and the linear map
$$
L:\mathbb R^{2M}\longrightarrow V,\qquad
L(\xi_1,\dots,\xi_M):=\sum_{i=1}^M\theta_i\,D\mathbf Q(p_i^0)\xi_i
\tag{4.5}
$$
is surjective.

*Proof.* Start with the combination (4.2) from Lemma 4.1 and let its total vector be $0$ with weights summing to $1$. By Lemma 4.1 there is $r>0$ such that the closed ball $\overline{B_V(0,r)}$ lies in $\operatorname{conv}(A)$. Add the finitely many tangent-spanning points $p_1^*,\dots,p_L^*$ with a small positive weight $\varepsilon>0$. Put
$$
s:=\varepsilon\sum_{\ell=1}^L\mathbf Q(p_\ell^*).
$$
Choose $\varepsilon$ so small that $\|s\|<r$. Since $-s\in\operatorname{conv}(A)$, there are finitely many points $q_m\in(0,\tfrac12)\times(0,\infty)$ and coefficients $\mu_m\ge0$ with $\sum_m\mu_m=1$ (omit terms with $\mu_m=0$) such that
$$
-s=\sum_m\mu_m\,\mathbf Q(q_m).
\tag{4.6}
$$
Adding (4.2), $\varepsilon\sum_\ell\mathbf Q(p_\ell^*)$, and (4.6) gives a zero vector combination with all coefficients strictly positive (every retained $\mu_m$ is positive, and $\varepsilon>0$). Dividing by the total positive sum of the coefficients makes the weights sum to $1$ without changing the zero vector. The tangent images of the finitely many points include those of $p_1^*,\dots,p_L^*$, hence their weighted sum spans $V$, proving (4.5). Duplicate parameters, if any, may be merged by adding their coefficients; the distinct-parameter statement is obtained by keeping one representative. $\square$

---

## 5. An integer-scaling implicit-function lemma

We isolate the elementary finite-dimensional principle that converts a real zero convex combination into exact integer-multiplicity models.

**Lemma 5.1 (integer scaling).** Let $U\subset\mathbb R^q$ be open, let $\mathbf f_1,\dots,\mathbf f_M:U\to V$ be $C^2$ maps into a finite-dimensional real Euclidean space $V$, and let $p_1^0,\dots,p_M^0\in U$, $\theta_i>0$, $\sum_i\theta_i=1$, satisfy
$$
\sum_{i=1}^M\theta_i\,\mathbf f_i(p_i^0)=0.
\tag{5.1}
$$
Assume the linear map
$$
L:\mathbb R^{qM}\to V,\qquad
L(\xi_1,\dots,\xi_M):=\sum_{i=1}^M\theta_i\,D\mathbf f_i(p_i^0)\xi_i
\tag{5.2}
$$
is surjective. Then there is $K_0\in\mathbb N$ such that for every integer $K\ge K_0$ and every $y\in V$ there exist points $p_i=p_i(K,y)\in U$ (converging to $p_i^0$ as $K\to\infty$ uniformly on compact $y$-sets) satisfying
$$
\sum_{i=1}^M k_i\,\mathbf f_i(p_i)=y,
\qquad k_i:=\lfloor K\theta_i\rfloor+1.
\tag{5.3}
$$
In particular the $k_i$ are positive integers with $k_i/K\to\theta_i$.

*Proof.* Choose a linear right inverse $A:V\to\mathbb R^{qM}$ of $L$, so $LA=\mathrm{Id}_V$, and put $\tau:=\|A\|<\infty$. Define, for large $K$,
$$
H_K(p_1,\dots,p_M):=\frac1K\sum_{i=1}^M k_i\,\mathbf f_i(p_i).
\tag{5.4}
$$
Since $k_i/K=\theta_i+O(1/K)$ with an error bounded by $1/K$, and the $\mathbf f_i$ are $C^2$ near $p_i^0$,
$$
DH_K(p^0)\xrightarrow[K\to\infty]{}L,\qquad
D^2H_K\ \text{is bounded uniformly in }K
\tag{5.5}
$$
on a fixed small ball around $p^0=(p_1^0,\dots,p_M^0)$. Restrict to the affine $d$-plane $p=p^0+A v$, $v\in V$ (here $A$ maps into the product coordinate space), and set $\Psi_K(v):=H_K(p^0+A v)$. Then $D\Psi_K(0)\to LA=\mathrm{Id}_V$ and $D^2\Psi_K$ is uniformly bounded on a ball $B_V(0,\rho)$ for a fixed small $\rho>0$. Therefore, for all $K\ge K_1$, $D\Psi_K(0)$ is invertible with $\|D\Psi_K(0)^{-1}\|\le2$, and after shrinking $\rho$ if necessary the standard quantitative inverse-function theorem (Banach fixed-point proof of the inverse function theorem) gives a constant $c_0>0$, independent of $K$, such that
$$
B_V\bigl(\Psi_K(0),\,c_0\rho\bigr)\subset\Psi_K\bigl(B_V(0,\rho)\bigr)
\qquad(K\ge K_1).
\tag{5.6}
$$
On the other hand, by (5.1) and $k_i=K\theta_i+O(1)$,
$$
H_K(p^0)=\frac1K\sum_i k_i\mathbf f_i(p_i^0)
 =\frac1K\sum_i (k_i-K\theta_i)\mathbf f_i(p_i^0)=O(1/K).
\tag{5.7}
$$
For a fixed $y\in V$, we also have $y/K\to0$. Hence for all sufficiently large $K\ge K_0$, the vector $y/K$ belongs to the ball in (5.6) around $\Psi_K(0)=\Psi_K(0)-0$; explicitly,
$$
\|y/K-H_K(p^0)\|\le \frac{\|y\|+C_0}{K}\le c_0\rho.
$$
Thus there exists $v\in B_V(0,\rho)$ with $\Psi_K(v)=y/K$, i.e. with $p_i=p_i^0+A v$ satisfying (5.3) after multiplying by $K$. $\square$

*Explicit nature of the constants.* For fixed data $w_1,\dots,w_N$, the points $p_i^0$ and weights $\theta_i$ are finite; the bound $C_0$ in (5.7) can be taken as $\sum_i\|\mathbf f_i(p_i^0)\|$, and the constants $\rho,c_0$ depend only on a bound for $D^2\mathbf f_i$ on a fixed compact neighbourhood of $p_i^0$ and on a right inverse norm $\tau$. Thus the threshold $K_0$ is effective in principle from finitely many derivatives of the explicit elementary functions (0.4). We do not need a numerical value of $K_0$ for the existence theorem; the worked examples in Section 7 are actual instances at small $K$.

---

## 6. Proof of the theorem and corollaries

### Proof of Theorem 1.1

Take $\mathbf f_i(p):=\mathbf Q(p;w_1,\dots,w_N)$ on $U=(0,\tfrac12)\times(0,\infty)\subset\mathbb R^2$ for $i=1,\dots,M$. By Lemma 4.3 there are distinct $p_i^0\in U$ and strictly positive $\theta_i$ summing to $1$ satisfying (4.4) (the hypothesis (5.1) of Lemma 5.1) and such that the weighted tangent map (4.5) is surjective. Applying Lemma 5.1 gives, for every sufficiently large $K$, parameters $p_i=(a_i,\gamma_i)\in U$ and positive integers $k_i$ with
$$
\sum_{i=1}^M k_i\,\mathbf Q(a_i,\gamma_i;w_\bullet)=y.
\tag{6.1}
$$
Define $\mathcal Z$ by (1.1). Each $\mathcal O(a_i,\gamma_i)$ is a four-point orbit inside the open strip, off the critical line, and symmetric under conjugation and $z\mapsto1-z$; a finite multiset union of such orbits therefore satisfies (A1), (A2), (A3). Its complex moment vector is exactly (6.1), so (1.2) holds. The $K\to\infty$ limits give infinitely many distinct models: for $K$ and $K'$ with $\sum_i k_i(K)\ne\sum_i k_i(K')$, the total number of zeros $4\sum_i k_i$ differs, so the multisets are distinct. This proves Theorem 1.1. $\square$

### Proof of Corollaries 1.2–1.4

Corollary 1.2 is the last assertion of Theorem 1.1 together with term-by-term conjugation symmetry (0.2) for the "if" direction. If the prescribed data come from an admissible model (possibly infinite), the constructed finite model $\mathcal Z$ is a different admissible model (finite) matching the same finite list; taking the model all of whose zeros lie off the critical line shows that finite complex moments cannot force the critical-line property. Corollary 1.3 combines the necessity of compatibility (0.2) with Theorem 1.1. Corollary 1.4 is the case $y=0$ of Theorem 1.1; the conclusion is nonempty because $K$ is large and all $k_i\ge1$, hence $\mathcal Z\ne\varnothing$. $\square$

---

## 7. Explicit numerical instances (corroboration only)

The accompanying deterministic script `verify.py` checks two explicit pairs of distinct models (all zeros strictly in the strip and off the critical line) produced by the construction; its saved output is `verify_output.txt`. The numerical residuals are corroborative checks of the formulas, not substitutes for the proof.

**Example A (two non-real, non-conjugate exponents).** Take
$$
w_1=2+1.3i,\qquad w_2=1.5-2.1i,\qquad
y_1=0.7+0.2i,\qquad y_2=-0.3+0.5i.
$$
Two distinct off-line models (5 orbits = 20 zeros, and 6 orbits = 24 zeros) are given by the parameter pairs $(a_i,\gamma_i)$

- Model A (5 orbits):
  $a=(0.20095554819248676,\,0.12323105052329306,\,0.312241258320632,\,0.300305047699442,\,0.11873000939910992)$,
  $\gamma=(1.448419621791699,\,0.06200286878947729,\,0.5170707632943595,\,2.4239302623072523,\,2.155032615505517)$.
- Model B (6 orbits):
  $a=(0.25094627307403966,\,0.06390026369997753,\,0.38003628619994934,\,0.06992973160297264,\,0.015868583699994,\,0.0980145431979877)$,
  $\gamma=(0.5402571510293434,\,2.508588450693405,\,2.421726277692625,\,0.9953583152275737,\,2.513159765893424,\,0.03569210770033683)$.

Both realize $F(w_1)=y_1$, $F(w_2)=y_2$ to machine precision (the script reports residuals at the $10^{-14}$ level) and all their zeros have $0<\Re z<1$, $\Re z\ne\tfrac12$.

**Example B (real exponents and real target).** Take
$$
w_1=2,\qquad w_2=3,\qquad y_1=1.2,\qquad y_2=-0.7.
$$
Models with 2 orbits (8 zeros) and 3 orbits (12 zeros), respectively, realize the data:
- Model C: $a=(0.43386274888675597,\,0.020896467202507867)$,
  $\gamma=(0.4701088925756077,\,0.22880578354546904)$.
- Model D: $a=(0.407805556766278,\,0.044658308204568224,\,0.35552868009229893)$,
  $\gamma=(0.5632408472203607,\,0.22260483155206648,\,0.8169063942055845)$.

The script also checks the compatibility conditions and the boundary asymptotic (2.1)/(2.4). The saved output ends with `ALL CHECKS PASSED`.

---

## 8. Scope and limitations

1. **RH is untouched.** The theorem is a statement about the abstract class of admissible symmetric zero multisets defined in archived Part II. It neither constructs nor asserts zero sets of the Riemann $\xi$-function, nor any Euler product or Hadamard-product analytic function realizing these zeros. In particular there is no claim that these models arise from $\zeta$; they are counterexample models for finite moment data exactly in the sense of archived Theorem 4.1.
2. **Finite vs infinite moments.** The result is strictly about finitely many exponents $w_1,\dots,w_N$. It is consistent with archived Theorem 4.5: as $N\to\infty$ and the list exhausts a set with accumulation points in $\Re w>1$, the full moment function determines the multiset. The constructed models for different $K$ necessarily separate at some exponent outside the prescribed finite list.
3. **Construction is existential in $w,y$.** Lemmas 3.1–4.3 use finite-dimensional separation and Carathéodory; Lemma 5.1 uses the quantitative inverse function theorem. Thus the proof supplies a finite-dimensional algorithm (find a zero convex combination, choose large $K$, solve the smooth system by Newton/IFT), not a closed-form formula valid uniformly for symbolic $w_j,y_j$. Explicit constants are finite and determined by finitely many derivatives of the elementary functions (2.1); two fully explicit numerical instances are included.
4. **Necessary compatibility.** The theorem does not claim realization of arbitrary complex $N$-tuples at real or conjugate exponents; such data are impossible by conjugation invariance, as stated in Corollary 1.3.
5. **Literature.** No literature-priority claim is made. The elementary facts used (separation theorem, Carathéodory, inverse function theorem, recurrence of finite exponential sums) are classical; the archived Part II definitions and Theorem 4.1/4.5 are the project inputs; the boundary separation lemma, tangent-rank argument, integer-scaling lemma and interpolation theorem are proved here.
