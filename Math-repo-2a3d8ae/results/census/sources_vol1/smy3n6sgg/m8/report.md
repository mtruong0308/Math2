# Fractional Order as Metric Dimension: Snowflaked Riemannian Geometry, Fractional Laplacians, and Sharp Thresholds

**Member:** m8 (swarm `smy3n6sgg`)  
**Direction:** d8 — Snowflaked Riemannian metric geometry.

## Scope and status

This report studies one precise question: when can a fractional power $\Delta_g^s$ of the Laplace–Beltrami operator on a Riemannian manifold be regarded as a *second-order* geometric operator after changing the metric distance, and which geometric, measure-theoretic and spectral statements survive exactly?

The answer developed here is: for every $0<s<1$, the snowflake metric
$$d_s(x,y):=d_g(x,y)^s$$
turns the manifold into a metric measure space of Hausdorff dimension $Q=n/s$ on which the first-order Slobodeckij (Dirichlet) energy is **identical** to the Riemannian fractional Sobolev energy of order $s$, and on which the fractional Laplacian has the Weyl/heat exponent $Q/2$ of a second-order operator in dimension $Q$. At the same time, $(M,d_s)$ has no nonconstant rectifiable curves, is not bi-Lipschitz to any Riemannian manifold, and the energy is nonlocal. The snowflake exponent range $0<s\le 1$ is sharp: $s>1$ violates the triangle inequality, $s=0$ gives a discrete topology, and $s>1$ therefore gives no compatible power metric realizing $\Delta_g^s$ as a second-order operator.

All numbered theorems, propositions, lemmas and counterexamples below are proved in this report. Standard ingredients (Weyl's law, Slobodeckij–Bessel equivalence, subordination of the fractional Laplacian, hyperbolic and Heisenberg metric facts) are cited as classical in `references.md`; no literature priority is claimed for the synthesis or for any statement. The numerical script `verify.py` and its saved output `verification_output.txt` illustrate the identities; they are not used as proofs.

---

## 1. Conventions, function spaces, and normalizations

### 1.1 Riemannian data

Let $(M,g)$ be a smooth Riemannian manifold of dimension $n\ge 1$. Unless otherwise stated, $M$ is **closed, connected and oriented** in the spectral sections, and connected in the metric sections. We write:

- $d_g$ for the Riemannian geodesic distance on connected $M$;
- $\operatorname{Vol}_g$ for the Riemannian volume measure;
- $\omega_n=\pi^{n/2}/\Gamma(n/2+1)$ for the Lebesgue volume of the unit Euclidean ball $B^n\subset\mathbb R^n$;
- 
$$\Delta_g:=-\operatorname{div}_g(\nabla_g)\ge 0$$
for the nonnegative Laplace–Beltrami operator. Thus on flat $\mathbb T^n=\mathbb R^n/(2\pi\mathbb Z)^n$ with $g=\sum_i dx_i^2$, one has $\Delta_g=-\sum_i\partial_i^2$, with eigenvalues $|m|^2$, $m\in\mathbb Z^n$.

For a closed connected $M$, the spectrum of $\Delta_g$ is
$$0=\mu_0<\mu_1\le \mu_2\le \cdots\to\infty,$$
with an orthonormal eigenbasis $\{\varphi_j\}_{j\ge0}$ in $L^2(M,\operatorname{Vol}_g)$, $\Delta_g\varphi_j=\mu_j\varphi_j$. For every real $s>0$, the fractional Laplace–Beltrami operator is defined by the spectral theorem:
$$\Delta_g^s\varphi_j=\mu_j^s\varphi_j,\qquad \mu_0^s:=0,$$
with domain $H^{2s}(M,g)$ (Bessel-potential Sobolev space); its quadratic-form domain is $H^s(M,g)$. We set $\Delta_g^0:=0$ on constants and the identity on the orthogonal complement of constants only when explicitly stated; the main range is $0<s<1$ and the threshold discussion also includes $s\ge1$.

For $0<s<1$, we write
$$Q:=\frac{n}{s},\qquad d_s(x,y):=d_g(x,y)^s.$$

### 1.2 Fractional Sobolev spaces and Slobodeckij energies

For $0<s<1$ and $f\in L^2(M,\operatorname{Vol}_g)$, define the Slobodeckij (Gagliardo) seminorm
$$[f]_{W^{s,2}(M,g)}^2
 :=\int_M\int_M
 \frac{|f(x)-f(y)|^2}{d_g(x,y)^{\,n+2s}}\,
 d\operatorname{Vol}_g(x)\,d\operatorname{Vol}_g(y). \tag{1.1}$$
On a closed Riemannian manifold the classical Slobodeckij–Bessel theorem gives
$W^{s,2}(M,g)=H^s(M,g)$ as sets, with equivalent norms
$$\|f\|_{W^{s,2}}^2:=\|f\|_{L^2}^2+[f]_{W^{s,2}}^2
 \asymp \|f\|_{L^2}^2+\|\Delta_g^{s/2}f\|_{L^2}^2. \tag{1.2}$$
We recall that (1.1) is finite for every $f\in C^\infty(M)$ because near the diagonal the integrand is $O(r^{2-n-2s})$ and $2-n-2s>-n$ when $s<1$.

For metric measure spaces we use the same notation:
- On $(\mathbb R^n,|\cdot|)$ the standard fractional Laplacian is normalized by
$$\begin{aligned}
(-\Delta)^s f(x)
 &=C_{n,s}\,\mathrm{PV}\!\int_{\mathbb R^n}
   \frac{f(x)-f(y)}{|x-y|^{n+2s}}\,dy,\\
C_{n,s}
 &=\frac{4^s\Gamma\!\left(\frac n2+s\right)}
        {\pi^{n/2}|\Gamma(-s)|}
 =\frac{4^s s\,\Gamma\!\left(\frac n2+s\right)}
        {\pi^{n/2}\Gamma(1-s)},\qquad 0<s<1.
\end{aligned} \tag{1.3}$$
With the Fourier convention $\widehat f(\xi)=\int_{\mathbb R^n}f(x)e^{-ix\cdot\xi}dx$, the operator in (1.3) is multiplication by $|\xi|^{2s}$.

### 1.3 Hausdorff measure

For a metric space $(X,d)$, $q\ge0$ and $\delta>0$, let
$$H^q_{d,\delta}(E)
 :=\inf\Big\{\sum_{i}(\operatorname{diam}_d U_i)^q:
 E\subset\bigcup_i U_i,\ \operatorname{diam}_d U_i\le\delta\Big\},
 \qquad
H^q_d(E):=\sup_{\delta>0}H^q_{d,\delta}(E). \tag{1.4}$$
No $\omega_q2^{-q}$ normalization is inserted. On $\mathbb R^n$ with the Euclidean metric, $H^n$ equals $(2^n/\omega_n)$ times Lebesgue measure; on a Riemannian manifold, $H^n_{d_g}=(2^n/\omega_n)\operatorname{Vol}_g$.

---

## 2. The snowflake metric: metric, measure and tangent structure

### Theorem 2.1 (Sharp exponent range for snowflake metrics)

Let $(M,g)$ be a connected Riemannian manifold of dimension $n\ge1$.

1. For every $0<s\le1$, the function $d_s(x,y)=d_g(x,y)^s$ is a metric on $M$ inducing the same topology as $d_g$. It is complete if and only if $(M,d_g)$ is complete.
2. For $s=1$, $d_1=d_g$.
3. For every $s>1$, $d_g^s$ does **not** satisfy the triangle inequality. Explicitly, if $x,y,z$ lie on a nontrivial geodesic segment with $d_g(x,y)=d_g(y,z)=r>0$ and $d_g(x,z)=2r$, then
$$d_g(x,y)^s+d_g(y,z)^s=2r^s<(2r)^s=d_g(x,z)^s. \tag{2.1}$$
On any connected Riemannian manifold with at least two points and positive dimension one can choose such a geodesic segment.
4. For $s=0$, the prescription $d_0(x,x)=0$ and $d_0(x,y)=1$ for $x\ne y$ gives the discrete metric, which changes the topology when $M$ is connected and has more than one point. For $s<0$, the prescription $d_g(x,y)^s$ with $0^s:=0$ does satisfy symmetry, separation and the triangle inequality, but balls are not compatible with the given topology: if $x_k\to x$ in $d_g$ with $x_k\ne x$, then $d_g(x_k,x)^s\to+\infty$.

Consequently, the exponents $s$ for which $d_g^s$ is a metric inducing the original manifold topology are exactly $0<s\le1$.

**Proof.**

(1) Symmetry and separation are immediate from $d_g$. For $0<s<1$ and $a,b\ge0$, the function $t\mapsto t^s$ is subadditive:
$$(a+b)^s\le a^s+b^s \tag{2.2}$$
(concavity of $t^s$ on $[0,\infty)$ with $t^s(0)=0$). Applying this to $a=d_g(x,y)$, $b=d_g(y,z)$ and using $d_g(x,z)\le d_g(x,y)+d_g(y,z)$ gives $d_s(x,z)\le d_s(x,y)+d_s(y,z)$. For $s=1$ this is the triangle inequality for $d_g$.

Topology: $d_s(x_k,x)\to0$ iff $d_g(x_k,x)^s\to0$ iff $d_g(x_k,x)\to0$ (for $0<s<\infty$). Hence the topologies coincide. For completeness, for $0<\varepsilon<1$, $d_s(x_k,x_\ell)<\varepsilon^s$ iff $d_g(x_k,x_\ell)<\varepsilon$, so Cauchy sequences are the same; for $\varepsilon\ge1$ the condition is automatic or follows by rescaling.

(2) is the definition $d_1=d_g^1=d_g$.

(3) On a geodesic segment of length $2r$ with midpoint $y$, $d_g(x,z)=2r$ and $d_g(x,y)=d_g(y,z)=r$. Since $s>1$, $2^s>2$, so (2.1) holds. Every connected Riemannian manifold is a length space locally: choosing $x\ne y$ close enough to lie in a convex geodesic ball and putting $z$ on a minimizing geodesic gives such a segment. (More globally, a complete connected Riemannian manifold has midpoints along minimizing geodesics.)

(4) For $s=0$, $d_0$ is the discrete metric and every singleton is open, while a connected manifold with more than one point is not discrete. For $s<0$, write $s=-t$ with $t>0$. For $a,b>0$,
$$(a+b)^{-t}\le a^{-t}\le a^{-t}+b^{-t},$$
and with the convention $d_g(x,x)^s=0$ the triangle inequality follows by checking whether some of $x,y,z$ coincide. But if $x_k\to x$ with $x_k\ne x$, then $d_g(x_k,x)\to0$, hence $d_g(x_k,x)^s\to+\infty$; for any fixed $R>0$ and $k$ large, $x_k\notin B_{d_s}(x,R)$, so the topology is different. This proves the asserted sharp range. $\square$

---

### Theorem 2.2 (Exact Hausdorff measure, dimension, and Ahlfors regularity)

Let $(X,d)$ be any metric space, $0<s<1$, and $q\ge0$. Then for every subset $E\subset X$,
$$H^q_{d^s}(E)=H^{sq}_d(E). \tag{2.3}$$
In particular, if $(M,g)$ is an $n$-dimensional Riemannian manifold, then for $Q=n/s$:
$$\dim_H(M,d_s)=\frac ns=Q,\qquad
 H^Q_{d_s}(E)=H^n_{d_g}(E)
 =\frac{2^n}{\omega_n}\operatorname{Vol}_g(E) \tag{2.4}$$
for every Borel set $E\subset M$ (with the right-hand side finite or infinite as the case may be).

If moreover $M$ is closed and connected, then $\mu:=\operatorname{Vol}_g$ is $Q$-Ahlfors regular with respect to $d_s$: there is $C\ge1$ such that
$$C^{-1}r^Q\le \operatorname{Vol}_g\big(B_{d_s}(x,r)\big)\le C r^Q
 \qquad (0<r\le\operatorname{diam}_{d_s}(M),\ x\in M). \tag{2.5}$$
For small $r$, uniformly in $x$,
$$\operatorname{Vol}_g\big(B_{d_s}(x,r)\big)
 =\omega_n r^{Q}\big(1+O_s(r^{2/s})\big)
 \qquad (r\downarrow0). \tag{2.6}$$

**Proof.**

Since $\operatorname{diam}_{d^s}(U)=\operatorname{diam}_d(U)^s$, for every cover $\{U_i\}$ one has
$$\sum_i(\operatorname{diam}_{d^s}U_i)^q
 =\sum_i(\operatorname{diam}_d U_i)^{sq}.$$
The diameter constraint $\operatorname{diam}_{d^s}U_i\le\delta$ is $\operatorname{diam}_dU_i\le\delta^{1/s}$. Taking infimum over covers gives
$$H^q_{d^s,\delta}(E)=H^{sq}_{d,\delta^{1/s}}(E),$$
and taking $\sup_{\delta>0}$ gives (2.3). Setting $q=Q=n/s$ and using $H^n_{d_g}=(2^n/\omega_n)\operatorname{Vol}_g$ gives (2.4). It follows that the Hausdorff dimension of $(M,d_s)$ is the unique $q$ for which $H^q$ changes from infinite to zero, namely $q=n/s$.

For (2.6), let $r>0$ and put $R=r^{1/s}$. By definition,
$$d_s(x,y)\le r\iff d_g(x,y)\le R,$$
so $B_{d_s}(x,r)=B_{d_g}(x,R)$. On a closed Riemannian manifold, the volume of a small geodesic ball satisfies, uniformly in $x\in M$,
$$\operatorname{Vol}_g(B_{d_g}(x,R))
 =\omega_n R^n\big(1+O(R^2)\big)\qquad (R\downarrow0). \tag{2.7}$$
Indeed, in normal coordinates the metric is $g_{ij}=\delta_{ij}+O(R^2)$ and the volume element is $1+O(R^2)$, uniformly because $M$ is compact and the curvature tensor is bounded. Substituting $R=r^{1/s}$ into (2.7) gives (2.6), since $R^n=r^{n/s}=r^Q$.

For small $r\le r_0$, (2.6) implies (2.5) with constants close to $\omega_n$ (say $\omega_n/2\le V/r^Q\le2\omega_n$ for $r$ small). For $r\ge r_0$, the continuous positive function $r\mapsto\operatorname{Vol}_g(B_{d_s}(x,r))$ on the compact set $M\times[r_0,\operatorname{diam}_{d_s}M]$ is bounded above and below by positive constants; since $r^Q\in[r_0^Q,\operatorname{diam}_{d_s}^{Q}]$ is also bounded above and below, adjusting $C$ gives (2.5) for all $r$. $\square$

---

### Theorem 2.3 (Unrectifiability, nonexistence of geodesics, non-Riemannianity)

Let $(M,g)$ be connected Riemannian, $\dim M=n\ge1$, and $0<s<1$.

1. Every curve $\gamma:[a,b]\to M$ of finite $d_s$-length
$$L_{d_s}(\gamma):=
 \sup_{\substack{a=t_0<\cdots<t_N=b\\N\in\mathbb N}}
 \sum_{j=1}^N d_s(\gamma(t_j),\gamma(t_{j-1}))<\infty \tag{2.8}$$
is constant. Equivalently, every nonconstant continuous curve has infinite $d_s$-length.
2. The induced length metric
$$\ell_{d_s}(x,y):=\inf\{L_{d_s}(\gamma):\gamma\ \text{rectifiable from }x\text{ to }y\}$$
satisfies $\ell_{d_s}(x,y)=+\infty$ for $x\ne y$; hence $(M,d_s)$ contains no nonconstant rectifiable curves, no nontrivial geodesics, and is not a length space.
3. No nonempty open subset of $(M,d_s)$ is bi-Lipschitz equivalent to an open subset of any positive-dimensional Riemannian manifold or normed vector space. In particular, $d_s$ is not the geodesic distance of any Riemannian metric compatible with the topology of $M$ (nor of any Riemannian metric on another manifold under a bi-Lipschitz identification).

**Proof.**

1. Assume $L:=L_{d_s}(\gamma)<\infty$. A standard metric-space rectifiability lemma says that a curve of finite length admits a unit-speed (i.e. $1$-Lipschitz) parametrization: there is a surjective map $\widetilde\gamma:[0,L]\to\gamma([a,b])$ with
$$d_s(\widetilde\gamma(u),\widetilde\gamma(v))\le |u-v|
 \qquad (u,v\in[0,L]). \tag{2.9}$$
For completeness, take the arc-length function $\sigma(t):=L_{d_s}(\gamma|_{[a,t]})$, which is continuous and nondecreasing; $\gamma$ is constant on the level intervals of $\sigma$ (those have zero $d_s$-length, so all their points coincide), hence $\widetilde\gamma(\sigma(t))=\gamma(t)$ is well-defined and satisfies (2.9) by additivity of variation.

Now $d_s=d_g^s$, so (2.9) gives
$$d_g(\widetilde\gamma(u),\widetilde\gamma(v))
 =d_s(\widetilde\gamma(u),\widetilde\gamma(v))^{1/s}
 \le |u-v|^{1/s}. \tag{2.10}$$
Because $s<1$, the exponent $\beta:=1/s>1$. If $0\le u<v\le L$ and $N\in\mathbb N$, subdivide $[u,v]$ into $N$ equal intervals of length $(v-u)/N$. Then
$$d_g(\widetilde\gamma(u),\widetilde\gamma(v))
 \le \sum_{j=1}^N d_g\big(\widetilde\gamma(t_{j-1}),\widetilde\gamma(t_j)\big)
 \le N\left(\frac{v-u}{N}\right)^{\beta}
 =(v-u)^\beta N^{1-\beta}\xrightarrow[N\to\infty]{}0.$$
Hence $\widetilde\gamma(u)=\widetilde\gamma(v)$ for all $u,v$; thus $\gamma$ is constant. The equivalence with infinite length of nonconstant curves is immediate.

2. If $\gamma$ is a curve from $x$ to $y$ with finite $d_s$-length, then $\gamma$ is constant by (1), so $x=y$. Hence the infimum over curves from $x$ to $y\ne x$ is $+\infty$ (with the standard convention $\inf\varnothing=+\infty$). A geodesic joining distinct points would in particular be rectifiable of finite length, so none exists. A length space requires every pair of points to be joined by curves of length arbitrarily close to the distance; here no curves of finite length join distinct points.

3. Suppose $\Phi:U\to V$ is bi-Lipschitz between open sets $U\subset(M,d_s)$ and $V\subset(N,h)$ for a Riemannian manifold $N$ (or a normed space) of positive dimension. Choose a nonconstant $C^1$ curve $\sigma:[a,b]\to V$. Since $\Phi^{-1}$ is Lipschitz, $\gamma(t):=\Phi^{-1}(\sigma(t))$ has finite $d_s$-length:
$$L_{d_s}(\gamma)\le \operatorname{Lip}(\Phi^{-1})\,L_h(\sigma)<\infty.$$
By (1), $\gamma$ is constant, hence $\sigma=\Phi\circ\gamma$ is constant, a contradiction. The final assertions follow because a compatible Riemannian metric has nonconstant smooth curves in every open set. $\square$

---

### Proposition 2.4 (Pointed tangent cone is a snowflaked Euclidean space)

Let $(M,g)$ be complete and $x\in M$. Fix $s\in(0,1)$. For any sequence $\lambda_j\downarrow0$, the pointed metric spaces
$$(M,\ \lambda_j^{-s}d_s,\ x)$$
converge in the pointed Gromov–Hausdorff sense to the snowflaked Euclidean tangent space
$$(T_xM,\ |\cdot|_g^s).$$
For $s<1$ this tangent cone is not isometric to any normed vector space.

**Proof.**

Identify $T_xM$ with $\mathbb R^n$ via an orthonormal frame and let $\exp_x$ be the exponential map. For bounded $v,w\in T_xM$, normal-coordinate expansion gives
$$d_g(\exp_x(\lambda v),\exp_x(\lambda w))
 =\lambda|v-w|+O(\lambda^2(|v|+|w|))$$
uniformly for $v,w$ in a bounded set, provided $\lambda$ is small enough to stay inside the injectivity radius. Raising to the $s$-th power,
$$\lambda^{-s}d_s(\exp_x(\lambda v),\exp_x(\lambda w))
 =\big(\lambda^{-1}d_g(\exp_x(\lambda v),\exp_x(\lambda w))\big)^s
 \longrightarrow |v-w|^s. \tag{2.11}$$
Thus the maps $F_\lambda(v)=\exp_x(\lambda v)$ are asymptotically isometric from bounded subsets of $(T_xM,|\cdot|^s)$ into $(M,\lambda^{-s}d_s)$. Conversely, any point $y$ with $\lambda^{-s}d_s(x,y)\le R$ satisfies $d_g(x,y)\le (R\lambda^s)^{1/s}=R^{1/s}\lambda$, hence $y=\exp_x(\lambda v)$ with $|v|\le R^{1/s}+o(1)$. Therefore the images of bounded balls cover the corresponding balls in the rescaled spaces, and (2.11) yields pointed Gromov–Hausdorff convergence. The last statement follows since, by Theorem 2.3(1) applied to $(\mathbb R^n,|\cdot|^s)$, there are no nonconstant rectifiable curves in the tangent cone, whereas every positive-dimensional normed space has such curves. $\square$

---

### Counterexample 2.5 (Explicit failure of $s>1$ and of finite snowflake length on $\mathbb S^1$)

Let $\mathbb S^1=\mathbb R/(2\pi\mathbb Z)$ with its round length metric $d_{\mathbb S^1}$.

1. **Triangle failure for $s>1$.** Take the three angles $0,\pi/2,\pi$. Their circle distances are $d(0,\pi/2)=\pi/2$, $d(\pi/2,\pi)=\pi/2$, $d(0,\pi)=\pi$. For every $s>1$,
$$d(0,\pi)^s=\pi^s
 >2\left(\frac\pi2\right)^s
 =d(0,\pi/2)^s+d(\pi/2,\pi)^s, \tag{2.12}$$
since $2^s>2$ (equivalently $1>2^{1-s}$). For example, at $s=3/2$ the left side is $\pi^{3/2}\approx5.5683$ and the right side is $2(\pi/2)^{3/2}\approx3.9374$.
2. **Divergence of snowflake length for $0<s<1$.** Let $\gamma(t)=t$ parametrize a shortest arc $[0,L]\subset\mathbb S^1$ with $L=\pi/2$, and partition it at $t_j=jL/N$. Then
$$\sum_{j=1}^N d_s(\gamma(t_j),\gamma(t_{j-1}))^1
 =\sum_{j=1}^N\left(\frac LN\right)^s
 =L^sN^{1-s}\xrightarrow[N\to\infty]{}+\infty, \tag{2.13}$$
because $1-s>0$. This is an explicit instance of Theorem 2.3(1).

---

## 3. Snowflake first-order energy equals fractional Sobolev energy

### Lemma 3.1 (Pointwise exponent identity)

Let $0<s<1$, $Q=n/s$, and $d_s=d_g^s$. Then for all $x,y\in M$,
$$d_s(x,y)^{Q+2}
 =\big(d_g(x,y)^s\big)^{n/s+2}
 =d_g(x,y)^{\,n+2s}. \tag{3.1}$$
Hence the first-order Slobodeckij energy of the metric measure space $(M,d_s,\operatorname{Vol}_g)$ in dimension $Q$,
$$\mathcal E_s(f):=
 \int_M\int_M
 \frac{|f(x)-f(y)|^2}{d_s(x,y)^{Q+2}}\,
 d\operatorname{Vol}_g(x)\,d\operatorname{Vol}_g(y), \tag{3.2}$$
is **identically equal** to the Riemannian fractional Sobolev seminorm:
$$\mathcal E_s(f)=[f]_{W^{s,2}(M,g)}^2 \tag{3.3}$$
for every measurable $f:M\to\mathbb C$ (both sides finite or $+\infty$ together).

**Proof.** Algebra:
$d_s^{Q+2}=(d_g^s)^{n/s+2}=d_g^{s(n/s+2)}=d_g^{n+2s}$. Substituting into (3.2) gives (1.1). $\square$

This is the central exact identity of this direction: *the fractional order $s$ in dimension $n$ is the first order in the snowflake dimension $Q=n/s$*.

---

### Lemma 3.2 (Euclidean normalization of the Slobodeckij energy)

Let $0<s<1$ and let $C_{n,s}$ be as in (1.3). For $f\in C_c^\infty(\mathbb R^n)$,
$$\int_{\mathbb R^n}\int_{\mathbb R^n}
 \frac{|f(x)-f(y)|^2}{|x-y|^{n+2s}}\,dx\,dy
 =\frac{2}{C_{n,s}}\,(2\pi)^{-n}
 \int_{\mathbb R^n}|\xi|^{2s}|\widehat f(\xi)|^2\,d\xi. \tag{3.4}$$
Consequently, the energy form
$$\mathcal E_s^{\mathbb R^n}(f)=\int_{\mathbb R^n}\int_{\mathbb R^n}
 \frac{|f(x)-f(y)|^2}{|x-y|^{n+2s}}\,dx\,dy$$
is associated with the operator $\frac{2}{C_{n,s}}(-\Delta)^s$, and its normalization $\frac{C_{n,s}}2\mathcal E_s^{\mathbb R^n}$ is associated with $(-\Delta)^s$.

**Proof (classical).**

Let $A=(-\Delta)^s$ with the normalization (1.3), so $\widehat{Af}(\xi)=|\xi|^{2s}\widehat f(\xi)$. On the one hand, by Plancherel,
$$\langle f,Af\rangle_{L^2}
 =(2\pi)^{-n}\int_{\mathbb R^n}|\xi|^{2s}|\widehat f(\xi)|^2\,d\xi. \tag{3.5}$$
On the other hand, by the principal-value representation in (1.3) and symmetry of the kernel,
$$\begin{aligned}
\langle f,Af\rangle
 &=C_{n,s}\int_{\mathbb R^n}f(x)\,
   \mathrm{PV}\!\int_{\mathbb R^n}\frac{f(x)-f(y)}{|x-y|^{n+2s}}\,dy\,dx\\
 &=\frac{C_{n,s}}2
   \int_{\mathbb R^n}\int_{\mathbb R^n}
   \frac{(f(x)-f(y))^2}{|x-y|^{n+2s}}\,dx\,dy,
\end{aligned} \tag{3.6}$$
where the symmetrization uses $\int\int f(x)(f(x)-f(y))K=\frac12\int\int(f(x)-f(y))^2K$ for the symmetric kernel $K(x,y)=|x-y|^{-n-2s}$. Comparing (3.5) and (3.6) gives (3.4). $\square$

**Example 3.3 (Gaussian check).** For $n=1$, $s=1/2$, $f(x)=e^{-x^2/2}$, one has $C_{1,1/2}=1/\pi$ and
$$\int_{\mathbb R}\int_{\mathbb R}\frac{|f(x)-f(y)|^2}{|x-y|^2}\,dx\,dy=2\pi.$$
The verification script evaluates the reduced one-dimensional integral $\sqrt\pi\int_{\mathbb R}(1-e^{-w^2})w^{-2}dw$ and obtains $2\pi$ to 80 digits.

---

### Classical Lemma 3.4 (Slobodeckij–Bessel equivalence on closed manifolds)

Let $(M,g)$ be closed connected Riemannian, $\dim M=n$, and $0<s<1$. There are constants $0<c_{M,s}\le C_{M,s}<\infty$ such that for all $f\in C^\infty(M)$,
$$c_{M,s}\big(\|f\|_{L^2}^2+\|\Delta_g^{s/2}f\|_{L^2}^2\big)
 \le \|f\|_{L^2}^2+[f]_{W^{s,2}}^2
 \le C_{M,s}\big(\|f\|_{L^2}^2+\|\Delta_g^{s/2}f\|_{L^2}^2\big). \tag{3.7}$$
Consequently, $\mathcal E_s$ is a closed, densely defined, regular Dirichlet form on $L^2(M,\operatorname{Vol}_g)$ with form domain $H^s(M,g)$.

This is the classical identification of Slobodeckij spaces with Bessel-potential spaces (see `references.md`, classical item C2). A proof is obtained by a partition of unity, local Euclidean Fourier characterization on charts, and the equivalence of the local norms with the spectral norm.

---

### Theorem 3.5 (The snowflake Laplace operator and its relation to $\Delta_g^s$)

Let $(M,g)$ be closed connected of dimension $n$, $0<s<1$, $Q=n/s$, and $\mathcal E_s$ as in (3.2)–(3.3).

1. **Associated operator.** There is a unique nonnegative self-adjoint operator $L_{g,s}$ on $L^2(M,\operatorname{Vol}_g)$ such that
$$\mathcal E_s(f,h)=\int_M f\,L_{g,s}h\,d\operatorname{Vol}_g
 \qquad (f\in H^s,\ h\in\operatorname{Dom}L_{g,s}), \tag{3.8}$$
where
$$\mathcal E_s(f,h):=\int_M\int_M
 \frac{(f(x)-f(y))(h(x)-h(y))}{d_g(x,y)^{n+2s}}
 d\operatorname{Vol}_g(x)d\operatorname{Vol}_g(y). \tag{3.9}$$
Its form domain is $H^s(M,g)$, its kernel consists of constants, and formally
$$L_{g,s}f(x)
 =2\,\mathrm{PV}\!\int_M
 \frac{f(x)-f(y)}{d_g(x,y)^{n+2s}}\,d\operatorname{Vol}_g(y). \tag{3.10}$$
2. **Jump kernel in snowflake dimension.** Relative to $\operatorname{Vol}_g$, the jump kernel is
$$J(x,y)=\frac{2}{d_g(x,y)^{n+2s}}
 =\frac{2}{d_s(x,y)^{Q+2}}. \tag{3.11}$$
Thus $J$ has exactly the homogeneous scaling $r^{-(Q+2)}$ of a second-order kernel in a $Q$-dimensional space.
3. **Comparison with the spectral fractional Laplacian.** Set
$$L^{\mathrm{norm}}_{g,s}:=\frac{C_{n,s}}2\,L_{g,s}. \tag{3.12}$$
Then both $L^{\mathrm{norm}}_{g,s}$ and $\Delta_g^s$ are elliptic pseudodifferential operators of order $2s$ with principal symbol $|\xi|^{2s}$ in local coordinates; hence $L^{\mathrm{norm}}_{g,s}-\Delta_g^s$ is a pseudodifferential operator of order at most $2s-1$. In particular there exist $0<c\le C$ such that for all mean-zero $f\in H^s(M,g)$,
$$c\,\langle f,\Delta_g^s f\rangle_{L^2}
 \le \mathcal E_s(f)
 \le C\,\langle f,\Delta_g^s f\rangle_{L^2}. \tag{3.13}$$
On $\mathbb R^n$ with the Euclidean metric, $L^{\mathrm{norm}}_{g,s}=(-\Delta)^s$ and equality holds in (3.4). On a general closed curved manifold, the two operators need not coincide; their difference is lower order.

**Proof.**

1. By Lemma 3.4, $\mathcal E_s$ is a closed nonnegative quadratic form with dense domain $H^s$. The representation theorem for closed quadratic forms yields a unique nonnegative self-adjoint $L_{g,s}$ satisfying (3.8). Constants have $\mathcal E_s(f,1)=0$, so $L_{g,s}1=0$; conversely, if $\mathcal E_s(f,f)=0$, then $f(x)=f(y)$ for a.e. $x,y$, so $f$ is constant. The formula (3.10) follows by varying $h$ (or by symmetry and the singular kernel $d_g^{-n-2s}$): $2\int(f(x)-f(y))K(x,y)h(x)\,dy\,dx$ gives the pairing; the factor $2$ is the standard symmetrization factor.
2. Substitute (3.1) into (3.10).
3. The principal symbol of $L_{g,s}$ is $2C_{n,s}^{-1}|\xi|^{2s}$ by (3.10) and the Euclidean computation (Lemma 3.2: the Euclidean operator has symbol $2C_{n,s}^{-1}|\xi|^{2s}$); hence $L^{\mathrm{norm}}$ has symbol $|\xi|^{2s}$. The spectral fractional power $\Delta_g^s$ has the same principal symbol. The difference of two classical pseudodifferential operators of order $2s$ with the same principal symbol has order at most $2s-1$. The comparison (3.13) is the Slobodeckij–Bessel equivalence (3.7), using Poincaré's inequality on mean-zero functions to replace $\|f\|_2^2$ by $\|\Delta_g^{s/2}f\|_2^2$. The equality on $\mathbb R^n$ is Lemma 3.2. $\square$

---

### Theorem 3.6 (Nonlocality, failure of the Leibniz rule, and the absent local gradient)

Let $0<s<1$ and let $(M,g)$ be connected Riemannian (closed for the spectral statement).

1. **No local Dirichlet form.** Let $f,h\in C^\infty(M)$ have disjoint supports. Then
$$\mathcal E_s(f,h)
 =-2\int_M\int_M f(x)h(y)\,d_g(x,y)^{-n-2s}
 d\operatorname{Vol}_g(x)d\operatorname{Vol}_g(y). \tag{3.14}$$
If $f,h\ge0$ are nonzero, the right-hand side is strictly negative, hence $\mathcal E_s(f,h)\ne0$.
By contrast, for a local Riemannian energy $\int_M\langle\nabla f,\nabla h\rangle_g\,d\operatorname{Vol}_g$, disjoint supports give $0$. Therefore $\mathcal E_s$ is not the local Dirichlet energy of any Riemannian metric, and $L_{g,s}$ has no Carré du champ $\Gamma(f,h)=\frac12(L_{g,s}(fh)-fL_{g,s}h-hL_{g,s}f)$ coming from a gradient.
2. **Explicit failure of the product rule.** On $\mathbb S^1=\mathbb R/(2\pi\mathbb Z)$ with $\Delta_{g}=-d^2/dx^2$, one has
$$\Delta_g^s\cos(kx)=|k|^{2s}\cos(kx)\qquad(k\in\mathbb Z_{\ge0}), \tag{3.15}$$
and at $s=\frac12$, for $f=g=\cos x$:
$$\Delta_g^{1/2}(fg)-f\Delta_g^{1/2}g-g\Delta_g^{1/2}f
 =\cos(2x)-\bigl(1+\cos 2x\bigr)=-1. \tag{3.16}$$
Thus the fractional Laplace–Beltrami operator is not a derivation: the Leibniz rule fails by an explicit nonzero constant.

**Proof.**

1. With the polarization of (3.9),
$$\mathcal E_s(f,h)=\int\int\bigl(f(x)-f(y)\bigr)\bigl(h(x)-h(y)\bigr)K(x,y)$$
where $K=d_g^{-n-2s}$ (we omit the constant $1$; $\mathcal E_s$ has no extra $1/2$ in (3.9)). Expanding,
$$\int\int\bigl(f(x)h(x)+f(y)h(y)-f(x)h(y)-f(y)h(x)\bigr)K.$$
Since $fh\equiv0$ pointwise, the first two terms vanish; by symmetry of $K$, the last two are equal, giving (3.14). If $f,h\ge0$ and nonzero, the double integral in (3.14) is positive, so $\mathcal E_s(f,h)<0$.
2. Equation (3.15) is immediate because $\cos(kx)$ is an eigenfunction of $-d^2/dx^2$ with eigenvalue $k^2$, and $\Delta_g^s$ has eigenvalues $(k^2)^s=|k|^{2s}$. At $s=1/2$, $fg=\cos^2x=(1+\cos2x)/2$; since $\Delta_g^{1/2}1=0$ and $\Delta_g^{1/2}\cos2x=2\cos2x$, we get $\Delta_g^{1/2}(fg)=\cos2x$, while $2\cos x\,\Delta_g^{1/2}\cos x=2\cos^2x=1+\cos2x$. This proves (3.16). $\square$

**Remark 3.7.** The positive jump kernel (3.11) is nonzero for every pair $x\ne y$, and for $0<s<1$ the semigroup $e^{-t\Delta_g^s}$ is positivity preserving with a strictly positive kernel by subordination; see Proposition 4.4. Thus nonlocality is not a technical artifact: the snowflake first-order energy is a genuine nonlocal Dirichlet form despite having the critical $r^{-(Q+2)}$ scaling in the snowflake dimension $Q$.

---

## 4. Spectral dimension, Weyl law, and fractional heat trace

### Theorem 4.1 (Weyl law in snowflake dimension)

Let $(M,g)$ be closed connected of dimension $n$ and let $s>0$. Define the eigenvalue counting function
$$N_s(\Lambda):=\#\{j\ge1:\mu_j^s\le\Lambda\}
 \qquad(\Lambda>0). \tag{4.1}$$
Then
$$N_s(\Lambda)\sim
 \frac{\omega_n}{(2\pi)^n}\operatorname{Vol}_g(M)\,
 \Lambda^{\,n/(2s)}
 =C_W(M)\,\Lambda^{Q/2}
 \qquad(\Lambda\to\infty), \tag{4.2}$$
where $Q=n/s$ and $C_W(M)=\omega_n(2\pi)^{-n}\operatorname{Vol}_g(M)$. Consequently
$$\dim_{\mathrm{spec}}(\Delta_g^s)
 :=2\lim_{\Lambda\to\infty}\frac{\log N_s(\Lambda)}{\log\Lambda}
 =\frac ns=Q=\dim_H(M,d_s). \tag{4.3}$$

**Proof.**

The classical Weyl law for the nonnegative Laplace–Beltrami operator on a closed $n$-dimensional Riemannian manifold says
$$N_1(\lambda):=\#\{j\ge1:\mu_j\le\lambda\}
 \sim \frac{\omega_n}{(2\pi)^n}\operatorname{Vol}_g(M)\,\lambda^{n/2}
 \qquad(\lambda\to\infty). \tag{4.4}$$
Since $\mu_j^s\le\Lambda\iff\mu_j\le\Lambda^{1/s}$,
$$N_s(\Lambda)=N_1(\Lambda^{1/s})
 \sim C_W(M)(\Lambda^{1/s})^{n/2}
 =C_W(M)\Lambda^{n/(2s)}.$$
Taking logarithms gives (4.3), and $n/s=Q=\dim_H(M,d_s)$ by Theorem 2.2. $\square$

---

### Theorem 4.2 (Fractional heat-trace asymptotic)

Let $(M,g)$ be closed connected of dimension $n$ and $s>0$. Then
$$\operatorname{Tr}\!\left(e^{-t\Delta_g^s}\right)
 :=\sum_{j\ge0}e^{-t\mu_j^s}
 \sim C_H(M,s)\,t^{-n/(2s)}\qquad(t\downarrow0), \tag{4.5}$$
with
$$\begin{aligned}
C_H(M,s)
 &=(2\pi)^{-n}\operatorname{Vol}_g(M)
  \int_{\mathbb R^n}e^{-|\xi|^{2s}}\,d\xi\\
 &=\operatorname{Vol}_g(M)\,
  \frac{\pi^{n/2}\Gamma(n/(2s))}
       {s(2\pi)^n\Gamma(n/2)}
 =C_W(M)\,\Gamma\!\left(1+\frac n{2s}\right).
\end{aligned} \tag{4.6}$$

**Proof.**

Set $\alpha:=n/(2s)=Q/2$. Let $\lambda_j:=\mu_j^s$ for $j\ge1$. By (4.2), the counting function of $\{\lambda_j\}$ satisfies $N(\lambda)\sim C_W\lambda^\alpha$. The Karamata Tauberian theorem (applied to the Laplace–Stieltjes transform; see `references.md`) gives
$$\sum_{j\ge1}e^{-t\lambda_j}
 \sim C_W\Gamma(\alpha+1)\,t^{-\alpha}\qquad(t\downarrow0). \tag{4.7}$$
The zero eigenvalue contributes $1=O(t^{-\alpha})$, so (4.5) follows. It remains to evaluate the constants. Using polar coordinates,
$$\begin{aligned}
\int_{\mathbb R^n}e^{-|\xi|^{2s}}d\xi
 &=n\omega_n\int_0^\infty r^{n-1}e^{-r^{2s}}dr\\
 &=n\omega_n\cdot\frac{1}{2s}\Gamma\!\left(\frac n{2s}\right)
 =\frac{\pi^{n/2}}{s\Gamma(n/2)}\Gamma\!\left(\frac n{2s}\right),
\end{aligned} \tag{4.8}$$
where we used $n\omega_n=2\pi^{n/2}/\Gamma(n/2)$. On the other hand,
$$\begin{aligned}
C_W\Gamma\!\left(1+\frac n{2s}\right)
 &=\frac{\omega_n}{(2\pi)^n}\operatorname{Vol}_g(M)
   \frac n{2s}\Gamma\!\left(\frac n{2s}\right)\\
 &=(2\pi)^{-n}\operatorname{Vol}_g(M)
   \frac{\pi^{n/2}}{s\Gamma(n/2)}\Gamma\!\left(\frac n{2s}\right),
\end{aligned}$$
which equals (4.8) times $(2\pi)^{-n}\operatorname{Vol}_g(M)$. This proves (4.6). $\square$

The exponent in (4.5) is $n/(2s)=Q/2$: the fractional Laplacian on the snowflake metric measure space has the heat-trace decay of a second-order Laplacian in dimension $Q$, even though in the original metric it has order $2s$ and nonlocal tails.

---

### Proposition 4.3 (Sharp threshold for the compatible snowflake exponent)

Let $(M,g)$ be a connected closed Riemannian manifold of dimension $n\ge1$. The following hold.

1. For $0<s<1$, $\Delta_g^s$ is the spectral fractional Laplacian of order $2s$ in dimension $n$; in the snowflake metric $d_s=d_g^s$ its first-order energy is (3.2), its jump kernel has exponent $Q+2=n/s+2$, and its Weyl/heat exponent is $Q/2=n/(2s)$ with $Q=n/s$.
2. For $s=1$, $Q=n$, $d_1=d_g$, the energy is the local Dirichlet energy $\int|\nabla f|_g^2$, and $\Delta_g^1=\Delta_g$ is a local second-order operator. This is the unique $s$ for which the spectral dimension, the Hausdorff dimension of the compatible metric, and the topological dimension all equal $n$.
3. For $s>1$, the function $d_g^s$ fails the triangle inequality (Theorem 2.1(3)), so there is no compatible snowflake metric of the form $d_g^\alpha$ whose dimension $Q=n/\alpha$ and first-order energy realize $\Delta_g^s$ as an order-$2$ operator. The effective spectral exponent $n/(2s)<n/2$ is smaller than the Euclidean exponent, while the topological dimension stays $n$; for integer $s\ge2$ the operator $\Delta_g^s$ is a local higher-order differential operator, and for noninteger $s>1$ it is a nonlocal pseudodifferential operator of order $2s>2$.
4. As $s\downarrow0^+$, $Q=n/s\to\infty$, $d_g(x,y)^s\to1$ for every fixed pair $x\ne y$, the Hausdorff dimension diverges, and the Sobolev order $s$ tends to zero. At $s=0$ the formula gives the discrete metric, whose topology is not the manifold topology. Thus $s=0$ is a genuine degeneration threshold, not a limiting manifold geometry.

**Proof.**

(1) is the combination of Lemma 3.1, Theorem 3.5(2), Theorem 4.1, and Theorem 4.2. (2) is immediate from $d_1=d_g$, $\mathcal E_1(f)=[f]_{W^{1,2}}^2=\int|\nabla f|^2$, and the classical Laplacian. (3) is Theorem 2.1(3): to match the exponent in Lemma 3.1 with the fractional order $s$ one needs the snowflake exponent $\alpha=s$; for $s>1$ this is not a metric. The statement about spectral exponent is Theorem 4.1 since $n/(2s)<n/2$. (4) follows from Theorem 2.1(4), Theorem 2.2, and the definitions; the Sobolev order is $s\to0$, and its form domain $H^s(M,g)$ increases to $L^2(M)$ as $s\downarrow0$. $\square$

---

### Proposition 4.4 (Positivity and subordination for $0<s<1$)

For $0<s<1$, the semigroup $e^{-t\Delta_g^s}$ ($t>0$) is positivity preserving and has a smooth strictly positive kernel $p_t^{(s)}(x,y)$ on $M\times M$:
$$p_t^{(s)}(x,y)=\int_0^\infty p_u(x,y)\,\nu_{s,t}(du), \tag{4.9}$$
where $p_u$ is the classical heat kernel of $\Delta_g$ and $\nu_{s,t}$ is a positive measure on $(0,\infty)$. In particular, the generator $\Delta_g^s$ is a nonlocal Dirichlet-form generator and $p_t^{(s)}(x,y)>0$ for all $x,y\in M$ and all $t>0$.

**Proof.**

The function $\lambda\mapsto\lambda^s$ is a Bernstein function for $0<s<1$, so it has a Lévy–Khintchine representation $\lambda^s=\int_0^\infty(1-e^{-u\lambda})\,\rho_s(du)$ with $\rho_s\ge0$. For fixed $t>0$, this yields $e^{-t\lambda^s}=\int_0^\infty e^{-u\lambda}\,\nu_{s,t}(du)$ with a positive measure $\nu_{s,t}$; applying the spectral theorem gives (4.9). On a closed connected Riemannian manifold, $p_u(x,y)>0$ for all $x,y$ and all $u>0$ by the strong maximum principle/heat-kernel positivity. Integrating against the nonzero positive measure $\nu_{s,t}$ gives strict positivity. $\square$

---

## 5. Explicit solvable geometries

### 5.1 Flat tori $\mathbb T^n=\mathbb R^n/(2\pi\mathbb Z)^n$

Let $g=\sum_{i=1}^n dx_i^2$, so $\operatorname{Vol}_g(\mathbb T^n)=(2\pi)^n$ and $\Delta_g=-\sum_i\partial_i^2$. The orthonormal eigenfunctions are
$$\varphi_m(x)=(2\pi)^{-n/2}e^{im\cdot x},\qquad m\in\mathbb Z^n,$$
with ordinary eigenvalues $|m|^2$ and fractional eigenvalues $|m|^{2s}$. The kernel of $e^{-t\Delta_g^s}$ is
$$p_t^{(s)}(x,y)
 =(2\pi)^{-n}\sum_{m\in\mathbb Z^n}
 e^{-t|m|^{2s}}e^{im\cdot(x-y)}, \tag{5.1}$$
and on the diagonal
$$p_t^{(s)}(x,x)
 =(2\pi)^{-n}\Theta_{n,s}(t),\qquad
 \Theta_{n,s}(t):=\sum_{m\in\mathbb Z^n}e^{-t|m|^{2s}}. \tag{5.2}$$
As $t\downarrow0$, the lattice Riemann sum gives
$$\Theta_{n,s}(t)
 \sim \left(\int_{\mathbb R^n}e^{-|\xi|^{2s}}d\xi\right)t^{-n/(2s)}
 =\frac{\pi^{n/2}\Gamma(n/(2s))}{s\Gamma(n/2)}\,t^{-n/(2s)}, \tag{5.3}$$
which agrees with (4.5)–(4.6) because $\operatorname{Vol}_g=(2\pi)^n$. The Weyl formula is also exact at the level of counting:
$$N_s(\Lambda)
 =\#\left\{m\in\mathbb Z^n:|m|^{2s}\le\Lambda\right\}
 =\#\left\{m\in\mathbb Z^n:|m|\le\Lambda^{1/(2s)}\right\}
 \sim \omega_n\Lambda^{n/(2s)}, \tag{5.4}$$
in agreement with (4.2) since $C_W(\mathbb T^n)=\omega_n$.

For $n=1$ ($\mathbb S^1$ of length $2\pi$),
$$\Theta_{1,s}(t)=1+2\sum_{k=1}^\infty e^{-tk^{2s}}
 \sim \frac{\Gamma(1/(2s))}{s}\,t^{-1/(2s)}
 =2\Gamma\!\left(1+\frac1{2s}\right)t^{-1/(2s)}. \tag{5.5}$$

**Proof.** Equations (5.1)–(5.2) are the spectral expansion of the heat semigroup, justified by absolute convergence for $t>0$ (since $\sum_m e^{-t|m|^{2s}}<\infty$ for every $t>0$ and $s>0$). Equation (5.4) is lattice-point counting in balls, equivalent to the classical Weyl law on the flat torus. For (5.3), use the standard Riemann-sum asymptotic for the rapidly decaying function $e^{-|x|^{2s}}$:
$$t^{n/(2s)}\sum_{m\in\mathbb Z^n}e^{-t|m|^{2s}}
 \longrightarrow\int_{\mathbb R^n}e^{-|\xi|^{2s}}d\xi\qquad(t\downarrow0).$$
This follows, e.g., by bracketing the lattice sum between upper and lower Riemann sums on cubes of mesh $t^{1/(2s)}$; the boundary error is $O(t^{1/(2s)})$ uniformly because $e^{-|x|^{2s}}$ is Schwartz and bounded. $\square$

### 5.2 Round spheres $\mathbb S^n$

Let $(M,g)=(\mathbb S^n,g_{\mathrm{round}})$ be the unit round sphere. The eigenvalues of $\Delta_g$ on functions are
$$\lambda_l=l(l+n-1),\qquad l=0,1,2,\dots, \tag{5.6}$$
with multiplicity
$$m_l=\frac{(2l+n-1)(n+l-2)!}{l!(n-1)!}\qquad(l\ge1),\quad m_0=1. \tag{5.7}$$
Thus $\Delta_g^s$ has eigenvalues $[l(l+n-1)]^s$ with the same multiplicities; the snowflake $d_s(\theta)=\theta^s$ (where $\theta\in[0,\pi]$ is the geodesic angle) has Hausdorff dimension $n/s$, and the general Theorems 2.2, 2.3, 4.1 and 4.2 apply.

For $n=2$, $m_l=2l+1$, so the counting function at the threshold $\Lambda=[L(L+1)]^s$ is exactly
$$N_s\big([L(L+1)]^s\big)
 =\sum_{l=0}^L(2l+1)=(L+1)^2, \tag{5.8}$$
while the Weyl prediction (4.2) is $\Lambda^{1/s}=L(L+1)$ (because $C_W(\mathbb S^2)=1$); the ratio is $(L+1)/L\to1$. For $n=1$, $\mathbb S^1$ is the circle of length $2\pi$ treated above.

### 5.3 Hyperbolic space $\mathbb H^n$

Let $\mathbb H^n$ have constant sectional curvature $-1$ and Riemannian distance $\rho$. For $n\ge2$, the volume of a geodesic ball of radius $r$ is
$$V_{\mathbb H^n}(r)
 =n\omega_n\int_0^r\sinh^{n-1}(t)\,dt, \tag{5.9}$$
so $V_{\mathbb H^n}(r)\sim c_n e^{(n-1)r}$ as $r\to\infty$ for some $c_n>0$, and $V_{\mathbb H^n}(r)=\omega_nr^n(1+O(r^2))$ as $r\to0$. For $n=1$, $\mathbb H^1=\mathbb R$ and $V(r)=2r$.

Under the snowflake metric $d_s=\rho^s$, a ball of radius $R$ in $d_s$ is a ball of radius $R^{1/s}$ in $\rho$, so
$$V_{\mathbb H^n,s}(R)=V_{\mathbb H^n}(R^{1/s}). \tag{5.10}$$
Therefore:
- for small $R$, $V_{\mathbb H^n,s}(R)=\omega_nR^{n/s}(1+O(R^{2/s}))$, consistent with the local Ahlfors dimension $Q=n/s$;
- the Hausdorff dimension is $n/s$, and $H^{n/s}_{d_s}=H^n_\rho$ on every Borel set (Theorem 2.2, which does not require compactness);
- for $n\ge2$ and $s<1$, the global doubling property fails:
$$\log\frac{V_{\mathbb H^n,s}(2R)}{V_{\mathbb H^n,s}(R)}
 \sim(n-1)\left((2R)^{1/s}-R^{1/s}\right)\xrightarrow[R\to\infty]{}+\infty. \tag{5.11}$$
Thus compactness in Theorem 2.2(2) (global $Q$-Ahlfors regularity) is essential; hyperbolicity produces a locally $Q$-Ahlfors but globally non-doubling snowflake. For $n=1$, $V_s(R)=2R^{1/s}$ and the space is doubling with constant $2^{1/s}$.

### 5.4 Heisenberg group $\mathbb H^1$ (sub-Riemannian example)

Let $\mathbb H^1$ be the first Heisenberg group with its standard left-invariant horizontal distribution and Carnot–Carathéodory distance $d_{\mathrm{CC}}$. Its homogeneous dimension is $Q_H=4$ (for $\mathbb H^m$, $Q_H=2m+2$), and its Haar measure $\mu_H$ satisfies
$$c^{-1}r^{Q_H}\le\mu_H\big(B_{d_{\mathrm{CC}}}(x,r)\big)\le c\,r^{Q_H}
 \qquad(0<r\le1,\ x\in\mathbb H^1). \tag{5.12}$$
The metric space $(\mathbb H^1,d_{\mathrm{CC}})$ is a geodesic length space, but it is not Riemannian. For $0<s<1$, the snowflake $d_s:=d_{\mathrm{CC}}^s$ satisfies:
- $\dim_H(\mathbb H^1,d_s)=Q_H/s=4/s$;
- $H^{Q_H/s}_{d_s}=H^{Q_H}_{d_{\mathrm{CC}}}$;
- $\mu_H$ is $Q_H/s$-Ahlfors regular with respect to $d_s$ (balls of $d_s$-radius $R$ are $d_{\mathrm{CC}}$-balls of radius $R^{1/s}$);
- every finite-$d_s$-length curve is constant (Theorem 2.3 applies to any metric space);
- the first-order Slobodeckij energy on $(\mathbb H^1,d_s,\mu_H)$ is
$$\int\int\frac{|f(x)-f(y)|^2}{d_{\mathrm{CC}}(x,y)^{Q_H+2s}}\,d\mu_H(x)d\mu_H(y), \tag{5.13}$$
the fractional Sobolev energy of order $s$ relative to the Carnot–Carathéodory metric and homogeneous dimension.

This gives a genuinely sub-Riemannian explicit model of the same snowflake phenomenon; unlike the Riemannian torus/sphere, the underlying unsnowflaked geometry is already non-Riemannian, but its homogeneous dimension $Q_H$ plays the role of $n$ in the scaling formulas.

---

## 6. Summary of sharp thresholds, obstructions, and counterexamples

### Theorem 6.1 (Order–dimension dictionary and sharp exponent boundaries)

For a closed connected Riemannian $n$-manifold $(M,g)$ and $s\in(0,1)$, the following dictionary is exact:

| original data | snowflake data |
|---|---|
| dimension $n$ | Hausdorff dimension $Q=n/s$ |
| distance $d_g$ | $d_s=d_g^s$ |
| fractional order $s$ | first order in dimension $Q$ |
| fractional Sobolev space $H^s(M,g)$ | first-order Slobodeckij space $W^{1,2}(M,d_s,\operatorname{Vol}_g)$ |
| energy $[f]_{W^{s,2}}^2$ | $\mathcal E_s(f)$ (identically equal) |
| jump kernel $d_g^{-n-2s}$ | $d_s^{-(Q+2)}$ |
| Weyl exponent $n/(2s)$ | $Q/2$ |
| heat-trace exponent $n/(2s)$ | $Q/2$ |

The boundary statements are:

1. **$s>1$:** $d_g^s$ is not a metric; no compatible snowflake metric of the form $d_g^\alpha$ realizes $\Delta_g^s$ as a second-order operator. The spectral exponent $n/(2s)$ is smaller than $n/2$, while the topological dimension remains $n$.
2. **$s=1$:** $d_1=d_g$, $\mathcal E_1$ is the local Dirichlet energy, and $\Delta_g$ is the local second-order Laplace–Beltrami operator; this is the unique exponent where spectral, Hausdorff, and topological dimensions coincide.
3. **$s\downarrow0^+$:** $Q\to\infty$, $d_s(x,y)\to1$ for fixed $x\ne y$, the Hausdorff dimension diverges, and the Sobolev order tends to $0$. At $s=0$ one gets the discrete metric and a different topology.
4. **Metric compatibility:** For $0<s<1$, $(M,d_s)$ has no nonconstant rectifiable curves and is not locally bi-Lipschitz to any Riemannian manifold; its tangent cone is a snowflaked Euclidean space, not a normed vector space. Thus the fractional Laplacian is not a Riemannian Laplace–Beltrami operator in the ordinary smooth category; it is an order-$2$ *nonlocal* Dirichlet operator in a snowflake metric measure space.

---

### Counterexample 6.2 (A continuous first-order snowflake Sobolev function that is not in $H^1$)

Let $\mathbb S^1=\mathbb R/(2\pi\mathbb Z)$ and fix $0<s<1$. Put
$$\beta:=1+\frac{s}{2},\qquad
 f(x):=\sum_{k=2}^\infty k^{-\beta}\sin(kx). \tag{6.1}$$
Then $f$ is continuous on $\mathbb S^1$, belongs to $H^s(\mathbb S^1)=W^{1,2}(\mathbb S^1,d_s)$ (the first-order Sobolev space of the snowflake metric), but $f\notin H^1(\mathbb S^1)$ (the classical first-order Sobolev space of the Riemannian circle).

**Proof.**

Since $\beta>1$, the sine series converges absolutely and uniformly, so $f$ is continuous; its Fourier coefficients have magnitude $\asymp k^{-\beta}$ for $k\ge2$ (the precise constants are irrelevant for the Sobolev norms). In the spectral Sobolev norm on $\mathbb S^1$,
$$\|f\|_{H^s}^2\asymp \sum_{k\ge2} k^{2s}|c_k|^2
 =\sum_{k\ge2}k^{2s-2\beta}
 =\sum_{k\ge2}k^{-2+s}
 <\infty, \tag{6.2}$$
because $2\beta=2+s$, so $2s-2\beta=s-2<-1$ for $s<1$; here we used the standard characterization of $H^s(\mathbb S^1)$ by Fourier weights $(1+k^2)^{s/2}$ (equivalently $\langle k\rangle^{2s}$, $\langle k\rangle=(1+k^2)^{1/2}$). Hence $f\in H^s(\mathbb S^1)=W^{1,2}(\mathbb S^1,d_s)$ by Lemma 3.1 and the Slobodeckij–Bessel theorem.

On the other hand,
$$\|f\|_{H^1}^2\asymp\sum_{k\ge2}k^2|c_k|^2
 =\sum_{k\ge2}k^{2-2\beta}
 =\sum_{k\ge2}k^{-s}
 =+\infty \tag{6.3}$$
because $s<1$ and $k^{-s}$ is not summable. Thus $f\notin H^1(\mathbb S^1)$. This illustrates sharply that the snowflake first-order Sobolev space contains functions with no classical first-order regularity and no classical $H^1$ gradient; the Rademacher theorem has no rectifiable curves on which to operate (Theorem 2.3). $\square$

---

### Proposition 6.3 (No localization of the snowflake first-order energy)

By Theorem 3.6(1), the first-order energy $\mathcal E_s$ on $(M,d_s,\operatorname{Vol}_g)$ is nonlocal: it does not vanish on pairs of disjointly supported functions. The fractional Laplacian $\Delta_g^s$ is therefore **not** the Laplace–Beltrami operator of any Riemannian metric on $M$ (nor of any Riemannian metric obtained by a local change of coordinates), because a Riemannian Dirichlet energy is local and has a Carré du champ. The snowflake construction changes the *order/dimension bookkeeping* from $2s$ in dimension $n$ to $2$ in dimension $Q$, but it does not convert the fractional operator into a local differential operator. The explicit product-rule failure (3.16) is the algebraic manifestation of this obstruction.

---

## 7. Computational verification

The script `verify.py` runs the following checks; `verification_output.txt` contains the complete saved output. All are numerical illustrations of exact statements proved above.

1. **Metric threshold on $\mathbb S^1$.** For $4000$ random triples and $\alpha=0.25,0.5,0.75,1.0$, the maximum of $d_{13}^\alpha-d_{12}^\alpha-d_{23}^\alpha$ is nonpositive (up to $9\times10^{-16}$ at $\alpha=1$). For $\alpha=1.5$, the exact triple $(0,\pi/2,\pi)$ gives $\pi^{1.5}=5.5683279968$ versus $2(\pi/2)^{1.5}=3.9374024864$, violating the triangle inequality by $1.6309255104$.
2. **Unrectifiability.** For the shortest arc of length $L=\pi/2$ on $\mathbb S^1$, the partition sums $L^sN^{1-s}$ at $N=10,100,1000,10000$ grow with fitted log-log exponents $0.750000,0.500000,0.250000$ for $s=0.25,0.50,0.75$, matching $1-s$.
3. **Hausdorff dimension.** The exact diameter identity $(\operatorname{diam}_{d_g}U^s)^{n/s}=(\operatorname{diam}_{d_g}U)^n$ is verified to machine precision. For the small-ball volumes on $\mathbb T^2$, $\mathbb S^2$ and $\mathbb H^2$, the numerical logarithmic slopes between radii $10^{-4}$ and $10^{-8}$ are $8,4,2.666666667$ for $s=0.25,0.50,0.75$, matching $2/s$. For $\mathbb H^2$ with $s=0.5$, the non-doubling log-ratios grow from $2.85$ at $R=0.5$ to $3.88$ at $R=1$ and $12.04$ at $R=2$.
4. **Fractional Laplacian normalization.** Symbolically $C_{1,1/2}=1/\pi=0.318309886183791$. For the Gaussian $f(x)=e^{-x^2/2}$, the reduced quadrature gives the Slobodeckij energy $2\pi$ to a difference of $4.0\times10^{-44}$.
5. **Nonlocality and Leibniz.** Symbolically $\Delta^{1/2}(\cos^2x)-2\cos x\,\Delta^{1/2}(\cos x)=-1$. For two disjoint smooth bumps on $\mathbb R$ with $s=1/2$, the cross-energy is $-4.9274558091\times10^{-2}\ne0$.
6. **Weyl law and fractional heat trace on $\mathbb T^2$.** The lattice count $N_s(R^{2s})/\pi R^2$ approaches $1$ as $R=20,40,80,160$ (values $1.00029,0.99969,0.99875,0.99946$). For $s=0.5,0.75,1.0$ and small $t$, the heat trace $\Theta_{2,s}(t)$ divided by $C t^{-2/(2s)}$ approaches $1$; e.g. for $s=0.5$ and $t=0.05$ the ratio is $1.00000455$. On $\mathbb S^2$, the exact count $(L+1)^2$ divided by the Weyl prediction $L(L+1)$ approaches $1$ as $(L+1)/L$ for $L=10,100,1000,10000$.
7. **Snowflake Sobolev vs classical $H^1$.** For $s=0.5$, $\beta=1.25$, the $H^{1/2}$ partial sums of (6.1) stabilize at $1.60605$, while the $H^1$ partial sums grow to $629.997$ at $K=10^5$ with log-log exponent $0.5077$, consistent with $1-s=0.5$.

---

## 8. Open points and limitations

The following questions are not settled in this note; some may be known in the literature, and no priority is claimed.

1. **Off-diagonal singular asymptotics of the curved Slobodeckij operator.** We compared $L^{\mathrm{norm}}_{g,s}$ and $\Delta_g^s$ by principal symbol and quadratic forms, but did not compute the exact lower-order pseudodifferential symbol of $L^{\mathrm{norm}}_{g,s}-\Delta_g^s$ on a curved manifold, nor its heat-trace coefficients beyond the leading term.
2. **Sharp heat-kernel bounds on snowflake manifolds.** For $0<s<1$ on closed $M$, subordination gives positivity and upper/lower kernel bounds in terms of $d_g$; the exact two-sided estimates in terms of $d_s$, and the precise dependence on curvature, were not derived here. On $\mathbb H^n$ the global non-doubling behavior (5.11) shows that compactness assumptions cannot simply be dropped.
3. **Curvature and tensors in snowflake geometry.** The present metric $d_s$ is not smooth and has no tangent normed space for $s<1$; it is not clear which substitute for curvature, connection, or differential forms (measure-theoretic currents, bounded variation, or rough-path structures) is natural. This is outside the scope of this direction and should not be conflated with fractional Hodge/connection constructions on the original smooth manifold.
4. **Exact relation between fractional powers of the Heisenberg sub-Laplacian and the snowflake Slobodeckij form.** In §5.4 we proved the metric, measure, and energy identities for the snowflake of the Carnot–Carathéodory metric; we did not prove that the associated spectral fractional sub-Laplacian has the same operator norm equivalence or principal constants as the CC-Slobodeckij form.
5. **Order $s>1$ and higher-order geometry.** No snowflake metric $d_g^\alpha$ with $\alpha>1$ exists; whether a more general fractal metric on a different space can realize higher-order fractional operators as second-order Dirichlet forms is not addressed.
6. **Exact constants in the Slobodeckij–Bessel equivalence on curved spaces.** The comparison constants $c_{M,s},C_{M,s}$ in (3.7) are not explicit; on flat tori they depend on global periodic images and are not equal to the Euclidean constants.

---

## References

See `references.md` for the separation between classical ingredients and results derived in this report.
