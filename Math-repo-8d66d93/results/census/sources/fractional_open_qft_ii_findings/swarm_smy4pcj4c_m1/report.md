# Algebraic tails and absence of an OS mass gap in the convex massive fractional $\Phi^4$ regime

**Swarm `smy4pcj4c`, member `m1` (direction `d3`).**

**Scope.** This report proves an exact large-distance asymptotic for the interacting convex massive fractional $\Phi^4$ measure on $\mathbb Z^3$ in the convergent small-$\lambda$ (APS) regime, and deduces that it has clustering, a simple OS vacuum, finite susceptibility and uniformly bounded finite-volume constant-mode variance, yet **no OS spectral gap**. The theorem does not apply to the renormalized DGR measures because their one-loop quadratic coefficient is negative; no claim about DGR rotation invariance, clustering, uniqueness, or mass gap is made.

---

## 0. Summary of new results

Let $L_s$ be the spectral fractional Laplacian on $\mathbb Z^3$, $0<s<1$, with Fourier symbol $\ell(\theta)^s$, where
$$
\ell(\theta):=\sum_{j=1}^3(2-2\cos\theta_j),\qquad \ell(\theta)\sim |\theta|^2\quad(\theta\to0).
\tag{0.1}
$$
Consider the convex massive lattice measure
$$
d\mu_{a,\lambda}(\varphi)
=Z^{-1}\exp\!\Bigl[-\frac12\langle\varphi,(L_s+aI)\varphi\rangle
-\frac{\lambda}{4}\sum_{x\in\mathbb Z^3}\varphi_x^4\Bigr]\prod_x d\varphi_x,
\qquad a>0,\ \lambda>0.
\tag{0.2}
$$
(Equivalently, in the APS notation of prior `smy4nezdq/m5`, $J_a=\frac12(L_s+aI)$.)

The main additions to the three prior volumes are:

1. **1PI regularity of the self-energy (Lemma 2.1).** Fix $0<s<1$. In the APS small-$\lambda$ regime there is a real even kernel $\Sigma_{a,\lambda}:\mathbb Z^3\to\mathbb R$ with
   $$
   \sum_{x\in\mathbb Z^3}(1+|x|^6)|\Sigma_{a,\lambda}(x)|<\infty
   \tag{0.3}
   $$
   such that the connected two-point function $C_{a,\lambda}(x)=\mathbb E_{\mu_{a,\lambda}}[\varphi_0\varphi_x]$ has the Dyson representation
   $$
   \widehat C_{a,\lambda}(\theta)
   =\frac{1}{a+\ell(\theta)^s+\widehat\Sigma_{a,\lambda}(\theta)},
   \qquad
   |\widehat\Sigma_{a,\lambda}(0)|\le C\lambda.
   \tag{0.4}
   $$
   The sixth moment in (0.3) is finite for **every** $0<s<1$: every nonlocal one-particle-irreducible graph has at least three edge-disjoint propagator paths between its external vertices, so the leading nonlocal self-energy kernel is $O(G_a(x)^3)$ (the two-vertex sunset is proportional to $G_a(x)^3$), and $\sum_x(1+|x|^6)G_a(x)^3<\infty$ for every $s>0$.

2. **The algebraic tail persists under interaction (Theorem 3.1).** Put
   $$
   A:=a+\widehat\Sigma_{a,\lambda}(0)>0,\qquad
   K_{3,s}:=\frac{4^s s\,\Gamma(\frac32+s)}{\pi^{3/2}\Gamma(1-s)}.
   \tag{0.5}
   $$
   Then, as $|x|\to\infty$ in $\mathbb Z^3$,
   $$
   C_{a,\lambda}(x)
   =K_{3,s}\,A^{-2}|x|^{-(3+2s)}
   +O\!\left(|x|^{-(3+2s+\delta)}\right)
   \tag{0.6}
   $$
   for some $\delta=\delta(s)>0$; one may take any $\delta<\min(2-2s,2s)$. In particular the leading coefficient is strictly positive. Interaction only shifts $a$ to $a+\widehat\Sigma(0)$ at leading long-distance order.

3. **Clustering without an OS mass gap in an interacting fractional $\Phi^4$ model (Corollary 4.1).** In the same regime the measure is mixing with all truncated correlations in $\ell^1$ (prior APS specialization), has finite susceptibility, has a simple OS vacuum, and its finite-volume constant-mode variance obeys $0\le\mathbb E[\bar\varphi^2]\le (aN)^{-1}$ (prior Brascamp–Lieb/entrywise estimates). Nevertheless $C_{a,\lambda}(ne_1)\sim K_{3,s}A^{-2}n^{-(3+2s)}$, so the two-point function is not exponentially decaying and the OS Hamiltonian has no positive spectral gap above $0$. Thus the separation "clustering but no mass gap" occurs **inside the convex interacting fractional $\Phi^4$ class**, not only in the abstract bounded $\sin(G)$ witness of prior `smy4nezdq/m4`.

4. **Constant-mode control cannot detect the branch cut.** Finite susceptibility and $O(1/N)$ constant-mode variance exclude an atom at zero momentum but do not exclude spectral support accumulating at zero energy. In (0.2) the zero spectrum comes from the nonanalytic branch $|\theta|^{2s}$ at $\theta=0$. This is the sharp structural difference from an atom at $\theta=0$ (the zero-mode obstruction of prior `smy4nezdq/m2`).

5. **Scope and sharpness.** The argument applies throughout $0<s<1$ (in particular throughout the DGR window $\frac34<s\le1$ when $s<1$). At $s=1$ the symbol $\ell(\theta)$ is analytic at $0$ and the algebraic branch disappears, so the theorem is stated only for $s<1$. For the actual DGR measures the rescaled quadratic coefficient $a_\varepsilon=(m^2-r_{\varepsilon,M})\varepsilon^{2s}$ is negative for small $\varepsilon$ at one loop, so (0.2) does not apply to DGR accumulation points. The threshold $s=\frac34$ of the DGR construction is not used here; it enters the $L^2$ Wick-square theory, not the 1PI moment bound.

---

## 1. Setup and prior inputs

Let $d=3$ and $0<s<1$. The infinite-lattice fractional Laplacian $L_s$ has translation-invariant kernel $H_s(z)$ off the diagonal with
$$
H_s(z)\asymp |z|^{-5-2s},\qquad \sum_{z\ne0}H_s(z)<\infty,
\tag{1.1}
$$
and is an M-matrix for $0<s\le1$ (prior `smy4920nh/m4`, `smy4920nh/m8`). Hence the $\Phi^4$ measure (0.2) is reflection positive in all coordinate hyperplanes; the associated covariance is positive definite and, for $a>0$, the massive DLR Gibbs measure is unique (`smy4920nh/m4`).

We use the following results from the archives and standard cluster expansion.

* **Free covariance asymptotic (`smy45encj/m1`, `smy4920nh/m1`).** Let $G_a=(L_s+aI)^{-1}$. For $0<s<1$ and $a>0$,
  $$
  G_a(x)=\frac{1}{(2\pi)^3}\int_{[-\pi,\pi]^3}e^{i\theta\cdot x}
  \frac{d^3\theta}{a+\ell(\theta)^s}
  =K_{3,s}\,a^{-2}|x|^{-(3+2s)}\bigl(1+o(1)\bigr),
  \qquad |x|\to\infty,
  \tag{1.2}
  $$
  with $K_{3,s}$ as in (0.5). At $s=1$, $G_a$ decays exponentially.
* **Entrywise domination (`smy4nezdq/m5`, Theorem 4.1).** For $a>0,\lambda\ge0$,
  $$
  0\le C_{a,\lambda}(x)\le G_a(x),\qquad x\in\mathbb Z^3.
  \tag{1.3}
  $$
  In particular $\sum_x C_{a,\lambda}(x)\le\sum_x G_a(x)<\infty$ and $\widehat C_{a,\lambda}$ is continuous on the Brillouin zone.
* **Convex constant-mode bound (`smy4nezdq/m2`).** On a torus of $N$ sites, the Brascamp–Lieb inequality gives
  $$
  0\le\mathbb E_{\mu_{a,\lambda}}[\bar\varphi^2]\le\frac{1}{Na},
  \qquad
  \sum_x C_{a,\lambda}(x)\le\frac1a.
  \tag{1.4}
  $$
* **APS/BKAR expansion (`APS09`, fractional specialization in `smy4nezdq/m5`, §4.4).** For fixed $a>0$ there exists $\lambda_0(a,s)>0$ such that for $0<\lambda\le\lambda_0$, the two-point and all truncated correlations are represented by an absolutely convergent decoupling/tree-graph expansion; in particular all truncated correlations are $\ell^1$ in the other variables.
* **OS spectral criterion (`smy4920nh/m7`, `smy4nezdq/m4`).** For a translation-invariant reflection-positive measure with clustering, the vacuum is simple. A positive mass gap is equivalent to exponential decay in the chosen time coordinate for all smeared two-point (and higher) correlations.

---

## 2. The 1PI self-energy and its sixth-moment regularity

Set
$$
K_a:=L_s+aI,\qquad \widehat K_a(\theta)=a+\ell(\theta)^s.
\tag{2.1}
$$
The inverse $G_a=K_a^{-1}$ has Fourier symbol $\widehat G_a(\theta)=1/\widehat K_a(\theta)$.

### Lemma 2.1 (weighted 1PI regularity)

Fix $0<s<1$ and $a>0$. There exist $\lambda_0=\lambda_0(a,s)>0$ and constants $C_0,C_1<\infty$ such that, for $0<\lambda\le\lambda_0$, there is a real even kernel $\Sigma_{a,\lambda}:\mathbb Z^3\to\mathbb R$ satisfying
$$
\sum_{x\in\mathbb Z^3}(1+|x|^6)|\Sigma_{a,\lambda}(x)|\le C_0\lambda,
\qquad |\widehat\Sigma_{a,\lambda}(0)|\le C_1\lambda,
\tag{2.2}
$$
and
$$
\widehat C_{a,\lambda}(\theta)
=\frac{1}{a+\ell(\theta)^s+\widehat\Sigma_{a,\lambda}(\theta)}.
\tag{2.3}
$$
Consequently $A:=a+\widehat\Sigma_{a,\lambda}(0)$ obeys $A\ge a/2$ after shrinking $\lambda_0$ if necessary, and
$$
\widehat\Sigma_{a,\lambda}(\theta)=\widehat\Sigma_{a,\lambda}(0)+O(|\theta|^2).
\tag{2.4}
$$

**Proof.** We use the BKAR/APS decoupling expansion for the two-point function. On a finite torus its graph representation converges absolutely for $\lambda\le\lambda_0(a,s)$ uniformly in the volume. Separating the one-particle-reducible contributions gives the finite-volume Dyson identity
$$
C_\Lambda=G_\Lambda-G_\Lambda*\Sigma_\Lambda*C_\Lambda,
\qquad
\widehat C_\Lambda(\theta)
=\frac{1}{\widehat K_\Lambda(\theta)+\widehat\Sigma_\Lambda(\theta)}.
\tag{2.5}
$$
The kernel $\Sigma_\Lambda$ is a sum over one-particle-irreducible graphs with two external legs, at least one quartic vertex, internal lines $G_{a,\Lambda}$, and symmetry factors. Its first-order term is a local tadpole,
$$
\Sigma^{(1)}(x)=3\lambda\,G_a(0)\,\delta_{x,0},
\tag{2.6}
$$
whose weight factor is finite because $G_a(0)<\infty$ for $a>0$ (the IR is cut off by $a$, while in $d=3$ the high-frequency integrand is $O(|\theta|^{-2s})$, integrable because $2s<3$). The coefficient $3$ is the standard one-loop tadpole multiplicity of the $\lambda\varphi^4/4$ interaction (its sign agrees with the first-order Schwinger–Dyson equation $K_a C_{a,\lambda}+3\lambda G_a(0)C_{a,\lambda}=\delta+O(\lambda^2)$); only its finiteness and its $O(\lambda)$ size are used below.

We need the topology of nonlocal 1PI graphs and a weighted bound. First, at order $\lambda^2$ there are two vertex positions. If the two external legs lie on different vertices, each vertex has three internal half-edges, so the two vertices are joined by **three parallel propagators**: the nonlocal two-vertex 1PI kernel is a numerical multiple of $G_a(x)^3$ (the sunset). If both external legs lie on the same vertex, the internal loop is integrated over the second vertex, producing
$$
\delta_{x,y}\sum_{z\in\mathbb Z^3}G_a(z)^2
$$
up to a numerical factor, i.e. a momentum-independent local term, not a nonlocal $G_a^2$ term; the remaining assignments are one-particle-reducible. More generally, let $\Gamma$ be a 1PI quartic graph with its two external half-edges at distinct vertices. For any vertex subset $U$ containing exactly one of the two external half-edges, the number of edges crossing the cut $\delta U$ satisfies
$$
|\delta U|\equiv 4|U|-1\equiv1\pmod 2.
\tag{2.6a}
$$
A one-particle-reducible graph has a cut of size $1$; hence for a 1PI graph every such cut has size at least $3$. By the edge version of Menger's theorem there are at least three edge-disjoint paths joining the two external vertices. The case of coincident external vertices is local, as above.

To exploit the three paths, write $G_a^{*m}$ for the $m$-fold convolution power on $\mathbb Z^3$. For every $m\ge1$,
$$
G_a^{*m}(x)\le C_{a,s,m}(1+|x|)^{-(3+2s)},\qquad x\in\mathbb Z^3.
\tag{2.7}
$$
For $m=1$ this is (1.2). For the induction step, split $\sum_z G_a^{*m}(z)G_a(x-z)$ according to $|z|\le |x|/2$, $|x-z|\le |x|/2$, or both $>|x|/2$. In the first two regions one factor is bounded by the induction tail and the other summed in $\ell^1$; in the third region both factors are majorized by $C|x|^{-(3+2s)}$ while one of the two sums is bounded by $\|G_a\|_1$. This proves (2.7).

Now fix the three edge-disjoint paths in a nonlocal 1PI graph and release any shared internal vertices (all contributions are nonnegative after taking absolute values, so relaxing equality of shared positions can only increase the sum). Each path is a convolution power $G_a^{*m_j}$ between the external points; by (2.7) their pointwise product is bounded by $C\,G_a(x)^3$. All remaining tree edges are summed using $\|G_a\|_1<\infty$, and all remaining non-tree edges are bounded using $\|G_a\|_\infty=G_a(0)<\infty$. Hence every nonlocal graph kernel has the majorant
$$
|\Sigma_\Gamma(x)|\le C_\Gamma G_a(x)^3,\qquad x\in\mathbb Z^3.
\tag{2.7a}
$$
Let $w(x):=1+|x|^6$. By (2.7),
$$
\sum_{x\in\mathbb Z^3}w(x)G_a(x)^3
\asymp \int_1^\infty r^{d-1+6}r^{-3(d+2s)}\,dr
=\int_1^\infty r^{-1-6s}\,dr<\infty
\qquad\text{for every }s>0.
\tag{2.8}
$$
Thus $G_a^3\in\ell^1_w$ throughout $0<s<1$.

It remains to sum the graph majorants over all orders. The bare Feynman series in $\lambda$ has zero radius of convergence already in finite volume (prior `smy4nezdq/m5`, §2), so the convergence must come from the APS/BKAR resummation. In the BKAR decoupling expansion, local quartic insertions are first resummed into polymer activities and then the polymer gas/Mayer series is summed by the tree-graph bound. The APS estimates of §4.2 (especially the local-factorial bound Lemma 13 and the convergence criterion §4.2.2, culminating in APS09 Theorem 4) bound every graph majorant using only $\|G_a\|_1$, $\|G_a\|_\infty$, and sums over tree edges; after separating one-particle-reducible contributions, the 1PI self-energy has the same convergent majorant. The choice of the three paths introduces at most a polynomial factor in the number $v$ of vertices (bounded by $|E|^3$), which is absorbed into the exponential $C^v$ growth already present in the APS tree estimate. Inserting the spatial weight $w(h)$ at the relative external displacement $h=x-y$ is harmless: by (2.7a),
$$
w(h)|\Sigma_\Gamma(h)|\le C_\Gamma\,w(h)G_a(h)^3,
\qquad
M_{a,s}:=\sum_{h\in\mathbb Z^3}w(h)G_a(h)^3<\infty
\tag{2.8a}
$$
by (2.8), and $M_{a,s}$ is independent of the graph and of the volume. Thus the weighted sum of each graph majorant is obtained from its unweighted majorant by replacing the single constant $\sum_h G_a(h)^3$ by $M_{a,s}$. Absorbing this finite factor into the APS convergence constant (equivalently shrinking $\lambda_0(a,s)$) preserves the small-$\lambda$ convergence criterion. Therefore
$$
\|\Sigma_\Lambda\|_{\ell^1_w}\le C_0\lambda
\tag{2.9}
$$
uniformly in the torus volume, and $\widehat\Sigma_\Lambda(0)=O(\lambda)$. Passing to the unique infinite-volume Gibbs measure (the finite-volume coefficients converge term by term and are dominated by the weighted majorant) gives $\Sigma_{a,\lambda}$ and (2.2). Eq. (2.3) follows from (2.5) by dominated convergence of Fourier series since $(C,G)\in\ell^1$.

Because $\Sigma$ is real and even (the action is even under field parity and coordinate reflections), its Fourier transform is $C^2$ by (2.2) and its gradient vanishes at $\theta=0$, which gives (2.4). Finally, $|\widehat\Sigma(0)|=|\sum_x\Sigma(x)|\le C_1\lambda$, so choosing $\lambda\le a/(2C_1)$ gives $A\ge a/2>0$. $\square$

**Remark 2.2 (real-field and infinite-range adaptations).** The APS theorem is stated for a complex bosonic model with compactly supported $J$. As recorded in prior `smy4nezdq/m5`, the BKAR proof uses only the Gaussian Wick pairings, positivity of $\lambda$, and positivity of the mass gap $J(0)-J_\neq=a/2$; deleting conjugate pairings gives the real-field version with constants depending on $d$, and the infinite-range fractional kernel is handled by the standard summability extension (the tree sums use $\|G_a\|_1$ and the fractional decay). The graph-topological bound (2.7a) applies to the real $\lambda\varphi^4/4$ interaction, where the first nonlocal two-vertex 1PI graph is the sunset $\propto G_a^3$; the only new weighted input is the finite constant $M_{a,s}$ of (2.8a), since $G_a(x)^3$ has a positive pointwise bound.

**Remark 2.3 (large-mass analogue).** The same graph structure and (2.8) are expected to give (2.2)–(2.4) in the APS large-mass regime $a\ge a_*(s,\lambda)$ as well. We state and use only the small-$\lambda$ version, where every hypothesis is explicit.

---

## 3. The algebraic tail of the interacting two-point function

### Lemma 3.1 (one Fourier branch)

Let $d=3$, $0<s<1$, and let $f$ be an even continuous function on $[-\pi,\pi]^3$ which is $C^5$ away from $0$ and satisfies, for small $\theta$,
$$
f(\theta)=\frac1A-\frac{1}{A^2}\ell(\theta)^s+O(|\theta|^2)
+O(|\theta|^{4s})+O(|\theta|^{2+2s}),
\qquad A>0.
\tag{3.1}
$$
Then, with $K_{3,s}$ as in (0.5),
$$
\frac{1}{(2\pi)^3}\int_{[-\pi,\pi]^3}e^{i\theta\cdot x}f(\theta)\,d^3\theta
=\frac{K_{3,s}}{A^2}|x|^{-(3+2s)}+o(|x|^{-(3+2s)}),
\qquad |x|\to\infty.
\tag{3.2}
$$
More quantitatively the error is $O(|x|^{-(3+2s+\delta)})$ for some $\delta>0$ depending only on $s$.

**Proof.** Choose $\chi\in C_c^\infty(\mathbb R^3)$ supported near $0$ and equal to $1$ on a smaller ball. The contribution of $f$ away from $0$ is smooth periodic and decays faster than any inverse power. Near $0$ we write
$$
f(\theta)=\frac1A-\frac{1}{A^2}\chi(\theta)|\theta|^{2s}+g(\theta).
\tag{3.3}
$$
The higher terms in (3.1) are either smooth even terms of order $|\theta|^2$ or homogeneous fractional terms of order at least $|\theta|^{4s}$ (with $4s>0$). Their inverse Fourier transforms decay respectively as $O(|x|^{-(d+2)})$ and $O(|x|^{-(d+4s)})$ (up to lower-order cutoff corrections), both $o(|x|^{-(d+2s)})$ because $2>2s$ and $4s>2s$ for every $s>0$. The first constant produces a local term supported at $x=0$.

It remains to evaluate the inverse Fourier transform of $-\frac{1}{A^2}\chi(\theta)|\theta|^{2s}$. By homogeneity, rescaling $\theta=z/|x|$ shows that its leading term is
$$
-\frac{1}{A^2}\,
\mathcal F^{-1}\bigl(|\theta|^{2s}\bigr)(x)
$$
up to errors of order $|x|^{-(d+2s+2)}$ from the deviation of $\chi$ from $1$. The Riesz formula gives, for $0<2s<d$,
$$
\int_{\mathbb R^d} e^{-ip\cdot x}|x|^{-d-2s}\,dx
=-\frac{\pi^{d/2}\Gamma(s)}{4^s\Gamma(d/2+s)}\,|p|^{2s},
\tag{3.4}
$$
so
$$
\mathcal F^{-1}\bigl(|\theta|^{2s}\bigr)(x)
=-\frac{4^s\Gamma(d/2+s)}{\pi^{d/2}\Gamma(-s)}\,|x|^{-d-2s}
=-K_{d,s}|x|^{-d-2s},
\qquad
K_{d,s}=\frac{4^s s\,\Gamma(d/2+s)}{\pi^{d/2}\Gamma(1-s)}>0,
\tag{3.5}
$$
using $|\Gamma(-s)|=\Gamma(1-s)/s$. Multiplying by $-A^{-2}$ gives the positive coefficient $+K_{3,s}A^{-2}$. This proves (3.2). The finite differentiability of the remainder gives the asserted quantitative rate after taking $\delta<\min(2-2s,4s-2s)$. $\square$

### Theorem 3.1 (algebraic tail persists under interaction)

Fix $0<s<1$, $a>0$, and let $0<\lambda\le\lambda_0(a,s)$ be as in Lemma 2.1. Let $\mu_{a,\lambda}$ be the unique infinite-volume measure (0.2). Then
$$
C_{a,\lambda}(x)=\mathbb E_{\mu_{a,\lambda}}[\varphi_0\varphi_x]
=K_{3,s}\,A^{-2}|x|^{-(3+2s)}
+o\!\left(|x|^{-(3+2s)}\right),
\qquad |x|\to\infty,
\tag{3.6}
$$
where $A=a+\widehat\Sigma_{a,\lambda}(0)\in[a/2,\infty)$ and $K_{3,s}>0$ is given by (0.5). In particular, for large $|x|$ the two-point function is strictly positive and has no exponential upper bound.

**Proof.** By Lemma 2.1,
$$
\widehat C_{a,\lambda}(\theta)
=\frac{1}{A+\ell(\theta)^s+(\widehat\Sigma(\theta)-\widehat\Sigma(0))},
\tag{3.7}
$$
and the parenthesis is $O(|\theta|^2)$ by (2.4). Let $C_0(\theta):=\ell(\theta)^s$ and $R(\theta):=\widehat\Sigma(\theta)-\widehat\Sigma(0)$. Since $C_0=O(|\theta|^{2s})$ and $R=O(|\theta|^2)=o(C_0)$ as $\theta\to0$ (because $2s<2$), the denominator is $A+C_0+R$ with $A>0$. Expand once:
$$
\frac{1}{A+C_0+R}
=\frac1A-\frac{C_0+R}{A^2}
+\frac{(C_0+R)^2}{A^2(A+C_0+R)}.
\tag{3.8}
$$
Near $0$, $C_0+R=\ell(\theta)^s+O(|\theta|^2)$. The squared remainder is $O(|C_0+R|^2)=O(|\theta|^{4s})+O(|\theta|^{2+2s})+O(|\theta|^4)$. Since $4s>2s>0$ and $2+2s>2$, all fractional powers in the remainder have exponent strictly larger than $2s$, while the analytic remainder is $C^5$ and contributes $O(|x|^{-5})$ to the inverse transform. This fits (3.1). Away from $0$, $\widehat C$ is smooth because $\ell(\theta)>0$ and $\widehat\Sigma$ is a convergent Fourier series of a $\ell^1_6$ kernel. Lemma 3.1 applies and yields (3.6). Since $A\ge a/2$ and $K_{3,s}>0$, the coefficient is strictly positive. $\square$

### Corollary 3.2 (fractional exponent and mass renormalization)

In the regime of Theorem 3.1 the leading long-distance power is unchanged from the free covariance: the interaction modifies only the coefficient through the effective mass $A=a+\widehat\Sigma(0)$ and changes the amplitude to $K_{3,s}A^{-2}$. No new smaller-power singularity is generated in the small-$\lambda$ expansion. Since $\widehat\Sigma(0)=O(\lambda)$, one has $A=a+O(\lambda)$ and
$$
C_{a,\lambda}(x)=G_a(x)\bigl(1+O(\lambda)\bigr)
+O\!\left(|x|^{-(3+2s+\delta)}\right)
\tag{3.9}
$$
for every fixed $\delta<\min(2-2s,2s)$ and all sufficiently large $|x|$ (with constants depending on $a,s,\lambda,\delta$). (The $O(\lambda)$ factor comes from $A^{-2}$; the graph bound and the finite Taylor expansion of the denominator give the remainder.)

---

## 4. Clustering, finite susceptibility, and failure of the OS gap

### Corollary 4.1 (clustering without a mass gap in an interacting fractional $\Phi^4$ model)

In the regime of Theorem 3.1, the measure $\mu_{a,\lambda}$ has all of the following properties:

1. It is translation invariant, reflection positive in all coordinate hyperplanes, and spin symmetric.
2. It is mixing: all truncated $n$-point correlations are absolutely summable in the other variables (the APS small-$\lambda$ bound cited in §1). In particular the OS vacuum is simple: $\ker H_{\rm OS}=\mathbb C\Omega$.
3. Its two-point susceptibility is finite:
   $$
   \chi:=\sum_{x\in\mathbb Z^3}C_{a,\lambda}(x)=\widehat C_{a,\lambda}(0)=\frac1A<\infty.
   \tag{4.1}
   $$
   On a finite torus of $N$ sites,
   $$
   0\le\mathbb E_{\mu_{a,\lambda}}[\bar\varphi^2]\le\frac{1}{Na}\to0.
   \tag{4.2}
   $$
4. Nevertheless, the two-point function along every coordinate axis obeys
   $$
   C_{a,\lambda}(n e_1)
   =\frac{K_{3,s}}{A^2}n^{-(3+2s)}\bigl(1+o(1)\bigr),
   \qquad n\to+\infty.
   \tag{4.3}
   $$
   Hence there is no exponential decay in the time coordinate and the OS Hamiltonian has no positive spectral gap above the vacuum:
   $$
   \inf\bigl(\operatorname{spec}(H_{\rm OS})\setminus\{0\}\bigr)=0.
   \tag{4.4}
   $$

**Proof.** Items 1–2 are the prior M-matrix/reflection-positivity and APS results. Item 3 follows from (2.3) at $\theta=0$ and (1.4).

For item 4, take a finitely supported lattice test function $h$ on the two transverse coordinates with $\sum h\neq0$ and define
$$
C_h(n):=\sum_{u,v\in\mathbb Z^2}h(u)h(v)\,C_{a,\lambda}\bigl(ne_1+u-v\bigr).
\tag{4.5}
$$
By (3.6) and dominated convergence (the support of $h$ is finite),
$$
C_h(n)=\frac{K_{3,s}}{A^2}\Bigl(\sum h\Bigr)^2 n^{-(3+2s)}\bigl(1+o(1)\bigr),
\tag{4.6}
$$
which is not exponentially decaying. In the standard bond-centred OS reconstruction with the first coordinate as time, take the vector generated by the time-one field $\varphi_h=\sum h(u)\varphi(1,u)$. Its reflection is supported at time $-1$; therefore the transfer-matrix scalar product $\langle[\varphi_h],T^n[\varphi_h]\rangle$ equals the Euclidean two-point function at time separation $(1+n)-(-1)=n+2$, namely $C_h(n+2)$ (up to the fixed transfer normalization). Similarly $C_h(n+2)\sim K_{3,s}A^{-2}(\sum h)^2 n^{-(3+2s)}$ is not exponentially decaying. Since $\varphi_h$ is orthogonal to the vacuum by spin symmetry, if $H_{\rm OS}$ had a spectral gap $m>0$ above $0$, the spectral theorem would give
$$
|C_h(n+2)|\le \|\varphi_h\|^2e^{-mn}=O(e^{-mn}),
\tag{4.7}
$$
contradicting (4.6). Thus no gap exists. $\square$

**Remark 4.2 (contrast with the zero-mode obstruction).** The prior zero-mode inequality (`smy4nezdq/m2`) detects failure of clustering through an atom of the finite-volume momentum measure at $\theta=0$. In Corollary 4.1 there is no such atom: $\chi<\infty$, $C\in\ell^1$, and the zero-mode variance is $O(1/N)$. The failure of a spectral gap is instead a **branch continuum** $\ell(\theta)^s\sim|\theta|^{2s}$ accumulating at zero. Thus proving that no atom sits at zero (or proving clustering) does not imply a mass gap.

**Remark 4.3 (relation to the DGR cluster expansion).** Prior `smy4nezdq/m5` showed that the APS convex expansion cannot be applied to the DGR renormalized kernel because the one-loop mass counterterm gives $a_\varepsilon=m^2-r_\varepsilon<0$. Corollary 4.1 adds a second, logically independent obstruction: even if the convexity/mass condition were restored (with $a>0$ fixed at lattice scale and the APS expansion convergent), the interacting fractional covariance would still have the $|x|^{-(3+2s)}$ tail and hence no OS gap. A mass-gap proof for a continuum fractional limit therefore needs more than a nonnegative quadratic coefficient and a convergent high-temperature expansion; it must either produce a genuinely analytic infrared pole (lifting the branch at $0$) or use a different discretization/phase.

---

## 5. Sharpness and limitations

### 5.1 The range $0<s<1$

The proof uses three elementary inequalities valid throughout $0<s<1$:

* $2s<2$: the fractional branch $|\theta|^{2s}$ dominates the analytic quadratic term, so it controls the leading tail. At $s=1$ both have order $2$, the symbol is analytic, and the tail is exponential.
* $G_a^3\in\ell^1_6$ for every $s>0$: the leading nonlocal 1PI kernel is cubic in the propagator, and
  $$
  \sum_x(1+|x|^6)G_a(x)^3
  \asymp\int_1^\infty r^{-1-6s}\,dr<\infty
  \qquad(s>0).
  \tag{5.1}
  $$
  This is the weighted regularity needed for (2.2) and (2.4). There is no $s=3/4$ threshold here: the two-vertex nonlocal 1PI graph is the sunset $\propto G_a^3$, whereas the graph with both external legs at one quartic vertex is local. The threshold $s=3/4$ belongs to the $L^2$ Wick-square theory, not to this estimate.
* $5>3+2s$: the analytic remainder $O(|\theta|^2)$ in Fourier space produces an $O(|x|^{-5})$ position-space remainder, faster than the leading $|x|^{-(3+2s)}$ for every $s<1$. Higher fractional powers $O(|\theta|^{4s})$ decay as $O(|x|^{-(3+4s)})$, also faster since $2s>0$.

Thus Lemma 2.1, Theorem 3.1 and Corollary 4.1 hold for every $0<s<1$. No assertion is made at $s=1$, where the algebraic branch is absent, or at $s=0$.

### 5.2 Large $\lambda$

The proof of Lemma 2.1 uses the small-$\lambda$ APS expansion. A large-mass analogue is plausible by the same graph estimate, as is the APS large-$\lambda$ regime, but we do not need or claim it. In the nonconvex regime $a<0$ the kernel $L_s+aI$ is not positive definite, the entrywise domination (1.3) and Brascamp–Lieb bound fail, and the constant mode can condense (prior `smy4nezdq/m2`, complete-graph double-well).

### 5.3 What is not proved for DGR

Nothing in this report proves rotation invariance, uniqueness, clustering, or absence/presence of a gap for the DGR fractional $\Phi^4_3$ accumulation points. In particular, the actual DGR renormalized quadratic coefficient is not fixed positive uniformly in $\varepsilon$.

Formally, if a DGR-scaled family of unit-lattice fields $\psi_\varepsilon$ had an effective $A_\varepsilon\sim c\,\varepsilon^{2s}$ with $c>0$ and a uniform version of (3.6) at $n=X/\varepsilon$ ($X\in\mathbb R^3$ fixed), then the physical covariance would satisfy
$$
\varepsilon^{-(3-2s)}C_\varepsilon(X/\varepsilon)
\longrightarrow K_{3,s}c^{-2}|X|^{-(3+2s)},
\qquad \varepsilon\downarrow0,
\tag{5.2}
$$
because $\varepsilon^{-(3-2s)}A_\varepsilon^{-2}\varepsilon^{3+2s}\to c^{-2}$. This conditional scaling shows why repairing the sign of the quadratic coefficient alone would not produce exponential clustering. We do not claim such uniformity; it requires uniform-in-$\varepsilon$ control of the 1PI expansion and of the mass counterterm. The actual DGR expansion has $a_\varepsilon<0$ at one loop.

The theorem instead proves that the convex repairing of that coefficient alone would leave another spectral obstruction. Whether the nonperturbative DGR measure lies in a phase with an analytic pole, a branch continuum, or a condensed zero mode remains open.

---

## 6. Deterministic verification

The script `verify.py` performs exact symbolic and deterministic numerical checks and writes `verification_output.txt`:

* it verifies the $1$-PI cubic decay inequalities: $\sum_x(1+|x|^6)G_a(x)^3$ has radial exponent $-1-6s<-1$ for every $s>0$, while $2s<2$ and $3+2s<5$ for every $0<s<1$; it also records the parity constraint $|\partial U|\equiv1\pmod2$ and the two-vertex sunset exponent $3$;
* it evaluates $K_{3,s}>0$ and checks the general Riesz coefficient against an independent oscillatory quadrature in $d=1$;
* it computes the free $128^3$ lattice fractional Green function by FFT and confirms the $n^{-(3+2s)}$ tail ratio decreases toward $1$;
* it checks the positivity implication $A\ge a/2$ for small $\lambda$.

All output values are reproduced by `python3 verify.py`.

---

## 7. Provenance and novelty

* The free large-distance coefficient $K_{d,s}a^{-2}|x|^{-d-2s}$ and the absence of a gap in the free fractional Gaussian are prior results (`smy45encj/m1`, `smy4920nh/m1`).
* The APS small-$\lambda$/large-mass cluster expansion and the entrywise covariance domination are prior `smy4nezdq/m5`.
* The constant-mode zero-mode inequality, convex Brascamp–Lieb bound, and clustering/gap spectral criterion are prior `smy4nezdq/m2` and `smy4nezdq/m4`.
* **New in this report:** the weighted 1PI regularity lemma (Lemma 2.1), the interacting algebraic-tail Theorem 3.1, and Corollary 4.1 showing clustering with finite susceptibility and $O(1/N)$ constant-mode variance but no OS mass gap in the convex interacting fractional $\Phi^4$ model. This is distinct from the abstract bounded $\sin(G)$ counterexample of `smy4nezdq/m4`, which was not an interacting fractional $\Phi^4$ measure, and from the free Gaussian calculation.
