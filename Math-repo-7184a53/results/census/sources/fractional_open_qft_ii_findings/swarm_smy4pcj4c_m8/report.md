# Weighted fractional Sobolev norms, simultaneous rotation-generator blow-up, and the angular regularity needed to force $O(3)$ invariance

**Member:** `m8` (direction `d7`, swarm `smy4pcj4c`)  
**Deliverables:** this `report.md`, deterministic `verify.py`, saved `verify_output.txt`.

---

## Abstract

This report sharpens the functional-analytic statement in the prior volume that the DGR weighted Sobolev norm does not control the spatial rotation generator $L_{12}=x_1\partial_2-x_2\partial_1$. The main points are:

1. **The weighted norms are rotation isometries and the rotation group is strongly continuous on them.** For every $a,b>0$, the norm
   $N_{a,b}(\varphi)=\|(1+|x|)^{-b}(1-\Delta)^{-a}\varphi\|_{L^2(\mathbb R^3)}$
   is invariant under all of $O(3)$. The completion $X_{a,b}$ carries a strongly continuous unitary rotation group. The closure of the infinitesimal generator $L_{12}$ is unbounded—as is unavoidable for a nontrivial one-parameter unitary group on an infinite-dimensional Hilbert space—but this unboundness alone is **not** a failure of rotation continuity. In particular, it does not obstruct weak rotation continuity of finite measures on $\mathcal S'(\mathbb R^3)$.

2. **One single $B_3$-symmetric high-frequency sequence defeats every $N_{a,b}$ and every finite family simultaneously.** Averaging a compactly supported wave packet $\chi(x)\cos(Rx_1)$ over the hyperoctahedral group $B_3$ gives a $B_3$-invariant smooth configuration $\Phi_R$. It satisfies
   $$\sup_{a,b>0,\;R\ge2}N_{a,b}(\Phi_R)\leq 48\|\chi\|_2,$$
   while for every $a,b>0$ and every $k\ge1$,
   $$N_{a,b}(L_{12}^{\,k}\Phi_R)\asymp_{a,b,k,\chi} R^{\,k-2a}>0,\qquad
   \frac{N_{a,b}(L_{12}^{\,k}\Phi_R)}{N_{a,b}(\Phi_R)}\asymp R^k\longrightarrow\infty.$$
   Thus no finite family of weights and smoothing orders, and no fixed number of generator powers, controls $L_{12}$; for $k=1$ and any $a<\tfrac12$ the absolute norm also blows up like $R^{1-2a}$.

3. **Uniform rotational equicontinuity fails on $N_{a,b}$-bounded sets.** For every $a,b>0$ and every small angle sequence $t_R=\eta/R\to0$ (with a fixed $\eta>0$), the normalized configurations $\Phi_R/N_{a,b}(\Phi_R)$ satisfy
   $$\liminf_{R\to\infty}
   \frac{N_{a,b}(U_{t_R}\Phi_R-\Phi_R)}{N_{a,b}(\Phi_R)}\ge c_{a,b,\chi,\eta}>0,$$
   where $U_t$ denotes rotation about the $x_3$-axis. Thus compactness or boundedness in any or all $N_{a,b}$ does not give a uniform modulus of continuity in the rotation angle.

4. **Exact minimal angular strengthening.** On the graph domain of $L_{12}$, the angular graph norm
   $$E_{a,b}(\varphi):=N_{a,b}(\varphi)+N_{a,b}(L_{12}\varphi)$$
   gives the uniform Lipschitz bound
   $N_{a,b}(U_t\varphi-\varphi)\le |t|\,N_{a,b}(L_{12}\varphi)$.
   In Fourier variables, $L_{12}$ becomes $\partial_\theta$ in cylindrical coordinates, so the graph norm adds the angular weight $1+m^2$ to the cylindrical Fourier modes. The DGR norms contain only the unweighted $m=0$-order angular $L^2$ norm. No finite power of $L_{12}$ is controlled by any $N_{a,b}$, as item 2 shows.

None of these statements proves or disproves $O(3)$ invariance of any DGR accumulation point. They identify precisely what weighted-norm compactness can and cannot supply, and remove an overstrong generator-control requirement from the list of possible sufficient conditions.

---

## 0. Setting and relation to prior results

Let
$$w_b(x):=(1+|x|)^{-b},\qquad
N_{a,b}(\varphi):=\|w_b(1-\Delta)^{-a}\varphi\|_{L^2(\mathbb R^3)},
\qquad a,b>0. \tag{0.1}$$
This is the weighted Bessel-potential norm used in the DGR quartic exponential bound
$$\int e^{\theta\,N_{a,b}(\varphi)^4}\,\nu(d\varphi)<\infty \tag{0.2}$$
and in the OS0 estimate of the prior volumes. Let
$$L_{12}:=x_1\partial_2-x_2\partial_1 \tag{0.3}$$
be the generator of rotations in the $(x_1,x_2)$-plane, and let $B_3=O(3)\cap GL(3,\mathbb Z)$ be the order-$48$ signed permutation group.

We use without re-proof the established DGR facts: the finite lattice measures are translation- and $B_3$-invariant and reflection positive in every coordinate hyperplane; accumulation points inherit these properties and (0.2); all prior invariant-theory, moment-determinacy and finite-jet obstructions are as recorded in the archived volumes. The prior `smy4nezdq/m3` report (Theorem 5.2) proved that, for every fixed $a,b>0$,
$$N_{a,b}(L_{12}\varphi_R)\asymp R^{1-2a}\quad\text{while}\quad
N_{a,b}(\varphi_R)\asymp R^{-2a},\qquad \varphi_R=\chi(x)\cos(Rx_1). \tag{0.4}$$
The present report strengthens this to all weights simultaneously, to $B_3$-symmetric configurations, to all fixed generator powers, and to the failure of uniform equicontinuity; it also corrects the interpretation of unboundedness by establishing isometry and strong continuity.

---

## 1. Rotation isometries, strong continuity, and the completed spaces

For a spatial rotation $Q\in SO(3)$, define the action on functions/distributions by
$$(T_Q\varphi)(x):=\varphi(Q^{-1}x). \tag{1.1}$$
Let $U_t:=T_{R_{-t}}$ be rotation through angle $t$ about the $x_3$-axis; its infinitesimal generator on smooth compactly supported functions is $L_{12}$.

### Theorem 1.1 (isometry and strong continuity)

Fix $a,b>0$.

1. For every $Q\in O(3)$ and every $\varphi\in\mathcal S(\mathbb R^3)$,
   $$N_{a,b}(T_Q\varphi)=N_{a,b}(\varphi). \tag{1.2}$$
   Hence $T_Q$ extends to a unitary operator on the norm completion $X_{a,b}$ of $\mathcal S(\mathbb R^3)$ under $N_{a,b}$.
2. The map $t\mapsto U_t$ is a strongly continuous one-parameter unitary representation of $SO(2)$ on $X_{a,b}$:
   $$\lim_{t\to0}N_{a,b}(U_t\varphi-\varphi)=0\qquad
   \text{for every }\varphi\in X_{a,b}. \tag{1.3}$$
3. The infinitesimal generator $A_{a,b}$ on $X_{a,b}$ is the closure of $L_{12}$ from $\mathcal S(\mathbb R^3)$. It is skew-adjoint and unbounded.

#### Proof

1. Both $w_b(x)=(1+|x|)^{-b}$ and the operator $(1-\Delta)^{-a}$ are rotation invariant. Thus
   $w_b(1-\Delta)^{-a}T_Q=T_Qw_b(1-\Delta)^{-a}$ on $\mathcal S$, and $T_Q$ is an isometry in $L^2$; (1.2) follows. The space $\mathcal S$ is dense in $X_{a,b}$ by definition, and the isometry extends uniquely.

2. Put $T:=w_b(1-\Delta)^{-a}$, viewed as a bounded map $X_{a,b}\to L^2$ (it is an isometry from the completion onto the closure of its range). Since $w_b$ and $(1-\Delta)^{-a}$ are radial, $T$ commutes with every rotation:
   $$T\,U_t=U_t\,T. \tag{1.4}$$
   For $\varphi\in\mathcal S$,
   $$N_{a,b}(U_t\varphi-\varphi)=\|U_tT\varphi-T\varphi\|_{L^2}\longrightarrow0
   \quad(t\to0), \tag{1.5}$$
   because spatial rotations form a strongly continuous group on $L^2$. The bound $\|T\|_{X\to L^2}=1$ and density of $\mathcal S$ extend (1.5) to every $\varphi\in X_{a,b}$.

3. By Stone's theorem the generator of a strongly continuous unitary group in a Hilbert space is skew-adjoint. On $\mathcal S$, differentiation gives $L_{12}$; hence its closure is that generator. Unboundedness follows directly from Theorem 2.3 below (or from the standard fact that an infinite-dimensional strongly continuous one-parameter unitary group cannot have a bounded generator). $\square$

### Corollary 1.2 (radial norms carry no orientational information)

For every $a,b>0$, every $Q\in O(3)$, and every Borel probability measure $\nu$ on $\mathcal S'(\mathbb R^3)$ for which $N_{a,b}$ is measurable,
$$\int f\bigl(N_{a,b}(\varphi)\bigr)\,d(T_Q)_*\nu(\varphi)
=\int f\bigl(N_{a,b}(\varphi)\bigr)\,d\nu(\varphi) \tag{1.6}$$
for every nonnegative Borel $f$. In particular, all moments and all distributions of all $N_{a,b}$ are identical for a measure and any rotation of it. Equality of weighted-norm moment profiles can never distinguish $O(3)$ invariance from anisotropic orientation.

#### Proof

Immediate from (1.2): $N_{a,b}(T_Q\varphi)=N_{a,b}(\varphi)$, and $T_Q$ preserves the measurable structure. $\square$

### Remark 1.3 (what prior unboundedness does and does not say)

Theorem 5.2 of the prior report is correct: for each $a,b>0$, $L_{12}$ does not extend to a bounded operator on $X_{a,b}$, and no estimate $N_{a,b}(L_{12}\varphi)\le C N_{a,b}(\varphi)$ holds. But finite rotations $U_t$ are isometries of $X_{a,b}$ and $t\mapsto U_t$ is strongly continuous. An unbounded generator is the generic Hilbert-space phenomenon and by itself does not imply failure of rotation continuity, nor does it create a discontinuity in pushforwards of finite measures on $\mathcal S'$. The nontrivial uniform statement is Theorem 3.1 below: the modulus of rotational continuity is not uniform on $N_{a,b}$-bounded sets.

---

## 2. A single $B_3$-symmetric packet defeating all weighted norms and all generator powers

### 2.1 Construction

Cut off a small ball around $x_0:=(1,2,4)$. The orbit $B_3x_0$ has $48$ distinct points and minimum pairwise Euclidean distance
$$d_{\min}=\min_{g\ne h\in B_3}|gx_0-hx_0|=\sqrt2. \tag{2.1}$$
Choose $r_*\in(0,d_{\min}/4)$ and a smooth radial cutoff $\rho\in C_c^\infty(\mathbb R^3)$, $0\le\rho\le1$, with $\rho=1$ near the origin and $\operatorname{supp}\rho\subseteq B(0,1)$. Put
$$\chi(x):=\rho\!\left(\frac{x-x_0}{r_*}\right). \tag{2.2}$$
Then $\chi\in C_c^\infty$, and for $g\ne h$ the sets $g\,\operatorname{supp}\chi$ and $h\,\operatorname{supp}\chi$ are disjoint. Also all $48$ orbit points have all three coordinates different from zero, so on each support all coordinate functions are bounded away from zero.

Define
$$\psi_R(x):=\chi(x)\cos(Rx_1),\qquad
\Phi_R:=\sum_{g\in B_3}T_g\psi_R,\qquad R\ge2. \tag{2.3}$$
Explicitly $T_g\psi_R(x)=\chi(g^{-1}x)\cos(R(g^{-1}x)_1)$.

**Basic properties.** $\Phi_R\in C_c^\infty(\mathbb R^3;\mathbb R)$,
$T_h\Phi_R=\Phi_R$ for every $h\in B_3$ (so $\Phi_R$ is $B_3$-invariant), and $\Phi_R$ is even because $-I\in B_3$.

For $g\in B_3$, write
$$\ell_g(x):=(g^{-1}x)_1. \tag{2.4}$$
Then $\ell_g$ is a signed coordinate function $\pm x_{\pi(g)}$. Among the $48$ elements of $B_3$, exactly $16$ map to each of $\pm x_1,\pm x_2,\pm x_3$ (up to sign distribution; in total $32$ involve $x_1$ or $x_2$ and $16$ involve $x_3$). Since
$$L_{12}(v_1x_1+v_2x_2+v_3x_3)=x_1v_2-x_2v_1, \tag{2.5}$$
the function $L_{12}\ell_g$ is identically zero exactly when $\ell_g=\pm x_3$, i.e. for $16$ elements $g$; for $32$ elements it is a nonzero linear coordinate function and is nonzero on $\operatorname{supp}(T_g\psi_R)$.

### Lemma 2.1 (high-frequency Bessel-potential expansion)

Let $A\in C_c^\infty(\mathbb R^3)$, let $\ell(x)=v\cdot x$ with $|v|=1$, and let $a>0$. Then, as $R\to\infty$ in $L^2(\mathbb R^3)$,
$$(1-\Delta)^{-a}\!\left(Ae^{iR\ell}\right)
=R^{-2a}e^{iR\ell}\left(A+\frac{B_{a,v}A}{R}+O_{A,a,v}(R^{-2})\right), \tag{2.6}$$
where $B_{a,v}$ is a first-order differential operator with constant coefficients. In particular
$$\left\|(1-\Delta)^{-a}(Ae^{iR\ell})-R^{-2a}Ae^{iR\ell}\right\|_2
\le C_{A,a}R^{-2a-1}. \tag{2.7}$$

#### Proof

Let $\widehat f(\xi)=(2\pi)^{-3/2}\int e^{-ix\cdot\xi}f(x)\,dx$. Then
$\widehat{Ae^{iR\ell}}(\xi)=\widehat A(\xi-Rv)$. Multiplying by the Bessel symbol $(1+|\xi|^2)^{-a}$ and setting $\xi=\eta+Rv$ gives
$$(1-\Delta)^{-a}(Ae^{iR\ell})(x)
=e^{iRv\cdot x}(2\pi)^{-3/2}\int e^{i\eta\cdot x}
(1+|\eta+Rv|^2)^{-a}\widehat A(\eta)\,d\eta. \tag{2.8}$$
For $R\ge2$,
$$(1+|Rv+\eta|^2)^{-a}
=R^{-2a}\left[1-2a\,\frac{v\cdot\eta}{R}
+O_a\!\left(\frac{1+|\eta|^2}{R^2}\right)\right]. \tag{2.9}$$
Multiplication by $1$ and by $(v\cdot\eta)$ in the $\eta$-integral produces $A$ and a constant-coefficient first derivative of $A$; the $O((1+|\eta|^2)/R^2)$ term produces $O(R^{-2a-2})$ after integration against the Schwartz function $\widehat A$, uniformly in $L^2$. This gives (2.6)–(2.7). $\square$

### Lemma 2.2 (asymptotics of the symmetrized packet and its generator powers)

Fix $a,b>0$ and an integer $k\ge0$. Then:
$$N_{a,b}(\Phi_R)\sim C_{a,b,\chi}^{(0)}\,R^{-2a},\qquad R\to\infty, \tag{2.10}$$
with $C_{a,b,\chi}^{(0)}>0$ independent of $R$; and for every $k\ge1$,
$$N_{a,b}(L_{12}^{\,k}\Phi_R)\sim C_{a,b,k,\chi}^{(k)}\,R^{\,k-2a},
\qquad R\to\infty, \tag{2.11}$$
with $C_{a,b,k,\chi}^{(k)}>0$. Moreover,
$$N_{a,b}(\Phi_R)\le 48\|\chi\|_2\qquad
\text{for all }R\ge2,\;a>0,\;b>0. \tag{2.12}$$

#### Proof

Let $\chi_g(x):=\chi(g^{-1}x)$ and $\ell_g$ as in (2.4), so
$T_g\psi_R=\chi_g(x)\cos(R\ell_g(x))$. The supports of the $48$ terms are pairwise disjoint.

Apply Lemma 2.1 separately to the complex exponentials $e^{\pm iR\ell_g}$, using that $|\nabla\ell_g|=1$. Summing over $g$ and taking real parts gives
$$(1-\Delta)^{-a}\Phi_R
=R^{-2a}\Phi_R+O_{\chi,a}(R^{-2a-1}) \tag{2.13}$$
in $L^2$. Multiplying by $w_b$ (which is smooth and bounded) gives
$N_{a,b}(\Phi_R)=R^{-2a}\|w_b\Phi_R\|_2+O(R^{-2a-1})$.
Because the supports are disjoint,
$$\|w_b\Phi_R\|_2^2
=\sum_{g\in B_3}\int w_b(x)^2\chi_g(x)^2\cos^2(R\ell_g(x))\,dx. \tag{2.14}$$
On each compact support, $\cos^2(R\ell_g)\rightharpoonup\tfrac12$ in the weak-* topology of $L^\infty$ (Riemann–Lebesgue). Since $w_b^2\chi_g^2\in L^1$,
$$\int w_b^2\chi_g^2\cos^2(R\ell_g)\,dx
\longrightarrow \frac12\int w_b^2\chi_g^2\,dx>0. \tag{2.15}$$
Thus $\|w_b\Phi_R\|_2\to(\frac12\sum_g\int w_b^2\chi_g^2)^{1/2}>0$, proving (2.10).

Next, for a smooth amplitude $A$ and phase $\ell$,
$$L_{12}(Ae^{iR\ell})=e^{iR\ell}
\left(L_{12}A+iR\,(L_{12}\ell)A\right). \tag{2.16}$$
Iterating $k$ times gives a finite sum
$$L_{12}^{\,k}\bigl(\chi_g e^{iR\ell_g}\bigr)
=e^{iR\ell_g}\sum_{j=0}^{k}R^j A_{g,j}(x), \tag{2.17}$$
where $A_{g,j}\in C_c^\infty(\operatorname{supp}\chi_g)$, and the top term is
$$A_{g,k}(x)=(i\,L_{12}\ell_g(x))^k\chi_g(x). \tag{2.18}$$
Taking real parts, summing over $g$, and applying Lemma 2.1 term by term yields
$$(1-\Delta)^{-a}(L_{12}^{\,k}\Phi_R)
=R^{-2a}L_{12}^{\,k}\Phi_R
+O_{\chi,a,k}(R^{k-2a-1}) \tag{2.19}$$
because the errors from a term of size $R^j$ are $O(R^{j-2a-1})$, and the largest is $j=k$. For $k\ge1$, the leading oscillatory term from (2.17) has amplitude $R^k$ times $(L_{12}\ell_g)^k\chi_g$; on each of the $32$ supports where $L_{12}\ell_g\not\equiv0$ (and hence is bounded away from zero on the support), its square averages to a strictly positive multiple of $(L_{12}\ell_g)^{2k}\chi_g^2$. On the remaining $16$ supports the top term vanishes and the contribution is lower order. Since supports are disjoint,
$$\|w_bL_{12}^{\,k}\Phi_R\|_2^2
=R^{2k}\sum_{g:\,L_{12}\ell_g\not\equiv0}
\int w_b^2\chi_g^2\cos^2\!\left(R\ell_g+\frac{k\pi}{2}\right)
|L_{12}\ell_g|^{2k}\,dx
+O(R^{2k-1}). \tag{2.20}$$
Riemann–Lebesgue again gives a positive limit $C_k^2$ for the sum. Combining with (2.19) gives (2.11).

Finally, (2.12) follows from $\|w_b\|_\infty\le1$ and $\|(1-\Delta)^{-a}\|_{L^2\to L^2}\le1$:
$$N_{a,b}(\Phi_R)\le\|\Phi_R\|_2
\le\sum_{g\in B_3}\|\chi_g\cos(R\ell_g)\|_2
\le48\|\chi\|_2. \tag{2.21}$$
$\square$

### Theorem 2.3 (simultaneous norm boundedness and generator blow-up)

Fix any $B_3$-invariant smooth packet family $\Phi_R$ as in (2.3).

1. **All $N_{a,b}$ norms are uniformly bounded.** For every $p\in[1,\infty]$ and every $a,b>0$,
   $$\sup_{R\ge2}N_{a,b}(\Phi_R)<\infty. \tag{2.22}$$
   More strongly, one has the $R,a,b$-independent bound (2.12).

2. **Every fixed generator power blows up relative to every norm.** For every $a,b>0$ and every $k\ge1$,
   $$\lim_{R\to\infty}\frac{N_{a,b}(L_{12}^{\,k}\Phi_R)}{N_{a,b}(\Phi_R)}
=\frac{C_{a,b,k,\chi}^{(k)}}{C_{a,b,\chi}^{(0)}}\,R^k=\infty. \tag{2.23}$$
   In particular, for every fixed $a,b>0$, the operator $L_{12}^{\,k}$ is unbounded on $X_{a,b}$ for every $k\ge1$.

3. **Absolute blow-up occurs at the natural order.** For $k=1$ and every $a\in(0,\tfrac12)$, every $b>0$,
   $$N_{a,b}(L_{12}\Phi_R)\sim C_{a,b,\chi}^{(1)}R^{1-2a}\longrightarrow\infty. \tag{2.24}$$

4. **Any finite family.** Let $\{(a_j,b_j)\}_{j=1}^J$ be any finite set of positive weights and smoothing orders (and, if desired, let $k_j\ge1$). Then the single sequence $\Phi_R$ has all $N_{a_j,b_j}(\Phi_R)$ uniformly bounded; for each $j$ the ratio (2.23) with $k=k_j$ diverges; and if some $a_j<\tfrac12$ and $k_j=1$, the corresponding absolute norm diverges.

5. **Moment-norm witness.** Let $\mu_R:=\frac12(\delta_{\Phi_R}+\delta_{-\Phi_R})$ on $\mathcal S'(\mathbb R^3)$. Then $\mu_R$ is $B_3$-invariant and field-parity symmetric, and for every $a,b>0$ and $p\ge1$,
   $$\int_{\mathcal S'}N_{a,b}(\varphi)^p\,d\mu_R(\varphi)
=N_{a,b}(\Phi_R)^p\le(48\|\chi\|_2)^p, \tag{2.25}$$
   uniformly in $R$, while
   $$\int_{\mathcal S'}N_{a,b}(L_{12}\varphi)\,d\mu_R(\varphi)
=N_{a,b}(L_{12}\Phi_R)\longrightarrow\infty
\quad\text{for }a<\tfrac12. \tag{2.26}$$

#### Proof

Items 1–3 follow directly from Lemma 2.2: (2.23) is the ratio of (2.11) and (2.10), and (2.24) is (2.11) at $k=1$. Item 4 is the conjunction of finitely many instances. Item 5 follows from the definition of $\mu_R$ and (2.12). Note $\mu_R$ is only a norm-moment witness; it is not translation invariant and is not a DGR counterexample. $\square$

### Remark 2.4 (why higher smoothing cannot help)

Adding more negative Sobolev smoothing, i.e. increasing $a$, multiplies both $N_{a,b}(\Phi_R)$ and $N_{a,b}(L_{12}\Phi_R)$ by the same leading factor $R^{-2a}$; the ratio still grows like $R$. This is why no fixed $a$ and no finite family of such $a$ controls the generator. The obstruction is angular, not radial: the packet has angular frequency content of order $R$ on the Fourier sphere of radius $R$, while $N_{a,b}$ only measures an unweighted angular $L^2$ norm.

---

## 3. Failure of uniform equicontinuity on norm balls

Theorem 1.1 gives continuity at each fixed configuration, but the modulus is not uniform on $N_{a,b}$-bounded sets. The following theorem makes this quantitative.

### Theorem 3.1 (no uniform equicontinuity at the identity)

Fix $a,b>0$ and a sufficiently small $\eta>0$ (for example $\eta=\tfrac1{10}$). Let $R_n\to\infty$ and put $t_n:=\eta/R_n\to0$. Let $U_t$ denote rotation by angle $t$ about the $x_3$-axis. Then there exists $c=c(a,b,\chi,\eta)>0$ such that
$$\liminf_{n\to\infty}
\frac{N_{a,b}\bigl(U_{t_n}\Phi_{R_n}-\Phi_{R_n}\bigr)}
{N_{a,b}(\Phi_{R_n})}
\ge c. \tag{3.1}$$
Consequently, for every $a,b>0$ the orbit map $(t,\varphi)\mapsto U_t\varphi$ is **not uniformly continuous** on $[-\delta,\delta]\times\{\varphi:N_{a,b}(\varphi)=1\}$ for any $\delta>0$.

#### Proof

Let $\ell_g$ be as in (2.4). Recall that for the $32$ elements $g$ with $\ell_g$ involving $x_1$ or $x_2$, the function $L_{12}\ell_g$ is a nonzero linear coordinate and is bounded away from zero on the compact support of $\chi_g$. The action is
$$(U_t\Phi_R)(x)=\Phi_R(R_{-t}x)
=\sum_{g\in B_3}\chi_g(R_{-t}x)\cos\bigl(R\,\ell_g(R_{-t}x)\bigr). \tag{3.2}$$
On a fixed smaller ball inside each support, $\chi_g=1$ and for $t=t_n=\eta/R_n\to0$,
$$R_n\bigl(\ell_g(R_{-t_n}x)-\ell_g(x)\bigr)
=\eta\,q_g(x)+O(1/R_n), \tag{3.3}$$
where
$$q_g(x):=\left.\frac{d}{dt}\ell_g(R_{-t}x)\right|_{t=0}=-L_{12}\ell_g(x) \tag{3.4}$$
(up to a sign convention that is immaterial). On the $32$ relevant supports, $q_g$ is a nonzero linear coordinate function. Choose $\eta>0$ so small that $q_g$ is not identically an integer multiple of $2\pi$ on any support ball; then
$$\int_{\mathrm{inner}_g} w_b(x)^2\,\bigl(1-\cos(\eta q_g(x))\bigr)\,dx>0. \tag{3.5}$$
Because the spatial supports are at a positive distance from one another and $t_n\to0$, rotating them by $t_n$ keeps them in disjoint neighborhoods. The standard nonstationary-phase/Riemann–Lebesgue identity
$$\int_{\mathrm{inner}_g} w_b^2
\bigl[\cos(R\ell_g)-\cos(R\ell_g\circ R_{-t})\bigr]^2 dx
\longrightarrow
\int_{\mathrm{inner}_g}w_b^2
\bigl(1-\cos(\eta q_g)\bigr)\,dx>0 \tag{3.6}$$
holds as $R\to\infty$: expanding the square gives $\cos^2$ terms tending to $\tfrac12\int w_b^2$ and a cross term whose phase is nonstationary with gradient of size $R$, hence tends to $\frac12\int w_b^2\cos(\eta q_g)$. On the $16$ supports with $\ell_g=\pm x_3$, the phase is unchanged by rotation about the $x_3$-axis; their contribution comes only from the amplitude shift $\chi_g(R_{-t}x)-\chi_g(x)=O(t)=O(1/R)$, hence is lower order.

Now apply Lemma 2.1 to the difference $U_{t_n}\Phi_{R_n}-\Phi_{R_n}$, which is again a finite sum of compactly supported oscillatory terms with unit phase gradients. It gives
$$(1-\Delta)^{-a}\bigl(U_{t_n}\Phi_{R_n}-\Phi_{R_n}\bigr)
=R_n^{-2a}\bigl(U_{t_n}\Phi_{R_n}-\Phi_{R_n}\bigr)
+O(R_n^{-2a-1}). \tag{3.7}$$
Combining (3.6) and (3.7), and using that $w_b$ is positive and bounded below on the fixed supports, gives
$$N_{a,b}(U_{t_n}\Phi_{R_n}-\Phi_{R_n})\ge c_0 R_n^{-2a} \tag{3.8}$$
for some $c_0>0$. By (2.10), $N_{a,b}(\Phi_{R_n})\le C_0 R_n^{-2a}$. Therefore the ratio is bounded below by $c_0/C_0>0$, proving (3.1). The final statement is the negation of uniform equicontinuity on the unit sphere. $\square$

### Remark 3.2

The phase average (3.6) is also checked numerically in `verify.py` on a two-dimensional box around $(x_1,x_2)=(1,2)$ for $R=20,40,80,160$ and $\eta=0.1$; the average converges to $\mathbb E[1-\cos(\eta x_2)]\approx0.01995>0$. This is a check of the leading oscillatory term only; the proof above supplies the rigor.

---

## 4. What angular regularity does control the rotation generator?

### Theorem 4.1 (graph norm suffices)

Define, for $\varphi\in\mathcal S(\mathbb R^3)$,
$$E_{a,b}(\varphi):=N_{a,b}(\varphi)+N_{a,b}(L_{12}\varphi). \tag{4.1}$$
Then for every $\varphi$ in the graph domain $\mathcal D(A_{a,b})$ of the generator,
$$N_{a,b}(U_t\varphi-\varphi)\le |t|\,N_{a,b}(L_{12}\varphi). \tag{4.2}$$
Consequently, any set $\mathcal A\subseteq\mathcal S$ satisfying
$\sup_{\varphi\in\mathcal A}E_{a,b}(\varphi)\le M$ is uniformly equicontinuous under rotations.

#### Proof

The generator $A_{a,b}$ of the strongly continuous unitary group $U_t$ is skew-adjoint (Theorem 1.1). For $\varphi\in\mathcal D(A_{a,b})$, the Bochner integral formula
$U_t\varphi-\varphi=\int_0^t U_s A_{a,b}\varphi\,ds$ and unitarity give (4.2). For $\varphi\in\mathcal S$, $A_{a,b}\varphi=L_{12}\varphi$, so the bound is $|t|N_{a,b}(L_{12}\varphi)$. $\square$

### Fourier angular characterization

Let $h:=T\varphi=w_b(1-\Delta)^{-a}\varphi$ (or the corresponding element of the range of $T$). Since $w_b$ and $(1-\Delta)^{-a}$ are rotation invariant, $T$ commutes with $L_{12}$, and
$$N_{a,b}(L_{12}\varphi)=\|w_b(1-\Delta)^{-a}L_{12}\varphi\|_2
=\|L_{12}h\|_2. \tag{4.3}$$
In cylindrical Fourier coordinates $\xi=(\rho\cos\theta,\rho\sin\theta,z)$,
$$\widehat{L_{12}h}(\xi)
=\bigl(\xi_1\partial_{\xi_2}-\xi_2\partial_{\xi_1}\bigr)\widehat h(\xi)
=\partial_\theta\widehat h(\rho,\theta,z). \tag{4.4}$$
Decomposing $\widehat h$ in angular modes $e^{im\theta}$,
$$\|\widehat h\|_2^2+\|\partial_\theta\widehat h\|_2^2
=2\pi\sum_{m\in\mathbb Z}(1+m^2)
\int_{\mathbb R_+\times\mathbb R}\!|\widehat h_m(\rho,z)|^2\,\rho\,d\rho\,dz. \tag{4.5}$$
Thus the graph norm is precisely the angular $H^1$ norm (weight $1+m^2$) on the smoothed field $h$. The DGR norm $N_{a,b}$ corresponds to the unweighted angular $L^2$ norm; it contains no $m^2$ control. Lemma 2.2 shows that even all finite powers $L_{12}^{\,k}$ are uncontrolled: the packet $\Phi_R$ has angular frequencies of size $\sim R$, and
$N_{a,b}(L_{12}^{\,k}\Phi_R)/N_{a,b}(\Phi_R)\asymp R^k$.

### Corollary 4.2 (topologies that do and do not suffice)

1. **Insufficient:** the topology generated by any finite family of norms
   $N_{a,b}$ ($a,b>0$), even together with all $p$-moments of these norms, does not give uniform rotational equicontinuity on bounded sets; Theorems 2.3 and 3.1 give explicit sequences.
2. **Sufficient:** a uniform bound in the graph norm $E_{a,b}$ (or any stronger angular Sobolev norm) gives Lipschitz equicontinuity of rotations by (4.2).
3. **Not supplied by DGR:** the quartic exponential bound (0.2) controls a single $N_{a,b}$ and its moments. It gives no bound on $L_{12}\varphi$, no bound on any $L_{12}^{\,k}\varphi$, and no angular Sobolev regularity of the Fourier transform. Hence this sufficient strengthening is genuinely new input.

### Remark 4.3 (weak rotation continuity needs no generator bound)

For any finite Borel measure $\nu$ on $\mathcal S'(\mathbb R^3)$, the maps $Q\mapsto T_Q$ are weakly continuous on $\mathcal S'$ because $Q\mapsto T_Q f$ is continuous in $\mathcal S$ for every fixed $f\in\mathcal S$. Hence $\nu\mapsto (T_Q)_*\nu$ is weakly continuous for each fixed $Q$, and for a convergent sequence $\nu_n\rightharpoonup\nu$ in $\mathcal S'$ one automatically has $(T_Q)_*\nu_n\rightharpoonup(T_Q)_*\nu$ for every fixed $Q\in O(3)$. No $X_{a,b}$-generator bound is required for this. What boundedness in $N_{a,b}$ cannot do is give a **uniform modulus in $Q$** or identify $\nu$ with its rotated copies; that requires either approximate rotational invariance of the finite-$\varepsilon$ measures or uniqueness. Theorems 3.1 and 4.1 locate exactly the missing uniformity.

---

## 5. Consequences for the DGR accumulation problem (A)

The established DGR accumulation points satisfy (0.2) for some $a,b>0$ and are $B_3$-invariant. Combining this with the present results:

- **What is ruled out.** No proof can infer uniform rotational equicontinuity, or a generator estimate, merely from uniform bounds/moments of any $N_{a,b}$ or any finite family of them. A compactness argument that requires the orbit map $t\mapsto U_t$ to be uniformly continuous on $N_{a,b}$-balls cannot work. All radial norms $N_{a,b}$ are rotation invariant, so their moment profiles cannot distinguish a measure from its rotated copy at all (Corollary 1.2).

- **What is not ruled out.** The weak $O(3)$-action on $\mathcal S'$ is continuous, tightness of the DGR family is unaffected, and rotations of any accumulation point remain admissible accumulation-candidate measures with identical norm moment profiles. The obstruction is not lack of rotation continuity on $\mathcal S'$ and not unboundedness of the infinitesimal generator per se.

- **What would suffice along this route.** A quantity that is not rotation invariant (for example an anisotropic harmonic coefficient in a correlation function) must be shown to vanish or to converge to a rotation-invariant value, or one needs a genuine uniqueness/orientational-universality theorem. In functional-analytic terms, a uniform bound in the angular graph norm $E_{a,b}$ (or an equivalent angular Sobolev control) would restore uniform equicontinuity, but the DGR quartic exponential bound does not imply it, and the explicit packets $\Phi_R$ show that it fails on $N_{a,b}$-bounded sets already in the class of smooth $B_3$-invariant configurations.

No assertion is made here that these obstructions prevent the actual DGR limit from being $O(3)$-invariant. They specify which norm-compactness and generator-control arguments cannot replace an orientational-universality proof.

---

## 6. Verification summary

The deterministic script `verify.py` checks:

1. $|B_3|=48$, $|B_3\cap SO(3)|=24$, $B_3=O\cup(-I)O$, and the orbit of $x_0=(1,2,4)$ has size $48$ with minimum separation $\sqrt2$.
2. Of the $48$ phase functions $\ell_g=(g^{-1}x)_1$, exactly $32$ have $L_{12}\ell_g\not\equiv0$ and $16$ are $\pm x_3$ with $L_{12}\ell_g\equiv0$.
3. Symbolic identities $L_{12}x_1=-x_2$, $L_{12}x_2=x_1$, $L_{12}x_3=0$, and $L_{12}w_b(|x|)=0$ for radial polynomial and analytic weights.
4. The Bessel-symbol Taylor expansion $(1+|R e_1+\eta|^2)^{-a}
   =R^{-2a}[1-2a\eta_1/R+O(R^{-2})]$, confirming the $R^{-2a}$ leading factor.
5. Exact exponent bookkeeping: $N_{a,b}(L_{12}^{\,k}\Phi_R)/N_{a,b}(\Phi_R)\asymp R^k$ for all sampled $a>0,k\ge1$; and for a sample finite family, $\Phi_R$ is uniformly bounded in every norm while at least one $L_{12}$-norm diverges absolutely.
6. Positivity of the leading constants at the $32$ nondegenerate orbit centers.
7. A numerical quadrature check that the squared phase difference in (3.6) persists at a positive value as $R$ increases with $t=0.1/R$.
8. Fourier angular identities: $L_{12}$ becomes $\partial_\theta$, acts as $im$ on $e^{im\theta}$, so the graph norm adds $1+m^2$, absent from $N_{a,b}$.
9. The vector-field finite-dimensional sanity check that the exponential of a skew-adjoint generator is orthogonal.
10. Uniform $p$-moment boundedness of the signed atomic witness and divergence of its $L_{12}$ expectation.

The output ends with `ALL CHECKS PASSED`.

---

## 7. Relation to prior accepted work and limitations

**Prior work cited, not re-proved.** The DGR construction and its listed properties; finite-cycle reflection positivity; $B_3$-invariance, reflection positivity, quartic exponential moments and OS0; the prior weighted norm computation $N_{a,b}(\varphi_R)\asymp R^{-2a}$, $N_{a,b}(L_{12}\varphi_R)\asymp R^{1-2a}$ of `smy4nezdq/m3` Theorem 5.2; the invariant-theory and finite-jet obstructions of the same volume. The present report is the finite-family/all-powers/$B_3$-symmetrized strengthening together with the isometry/strong-continuity clarification and the non-equicontinuity theorem.

**Limitations.** (i) The sequences $\Phi_R$ are deterministic smooth configurations, not elements of the support of a DGR accumulation point; they are sharp norm-topology counterexamples, not counterexamples to DGR's bounds. (ii) The signed atomic measures in Theorem 2.3(5) have uniformly bounded norms and moments but are not translation invariant or reflection positive, so they are not DGR measures. (iii) The failure of uniform equicontinuity in the weighted norms does not imply that the weak $O(3)$-action on $\mathcal S'$ is discontinuous; the opposite is true and stated in Remark 4.3. (iv) No claim about $O(3)$, clustering, or a stress tensor is made. The actual DGR rotation-invariance question remains open.

**Primary sources.** The DGR construction is P. Duch, M. Gubinelli, P. Rinaldi, *Parabolic stochastic quantisation of the fractional $\Phi^4_3$ model in the full subcritical regime*, arXiv:2303.18112, J. Eur. Math. Soc. (2026), DOI:10.4171/JEMS/1816. The standard Sobolev/Fourier and Stone-theorem facts used here require no external citation beyond standard functional analysis. All DGR properties are taken from the archived repository reports, where the primary-source checks are recorded.
