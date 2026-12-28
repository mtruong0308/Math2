# Exact cumulant and positivity constraints for reflection-positive fractional measures

**Member:** `m2` (direction `d9`, swarm `smy4re7kw`).

**Deliverables:** this `report.md`, deterministic `verify.py`, saved `verify_output.txt`.

---

## Abstract

This report attacks route (A5): exact algebraic, harmonic and reflection-positivity constraints on fractional Euclidean measures, beyond the archived Gaussian and one-loop analyses. All statements are exact theorems, exact counterexamples, or explicitly scoped consequences; no claim is made of $O(3)$ invariance, uniqueness, clustering, a mass gap or a local interacting stress tensor for the DGR accumulation points.

The new exact results are:

1. **Harmonic null-cone obstruction to smooth homogeneous anisotropic covariances (Theorem 2.3).** Let $0<s<1$ and let $H_{2n}$ be a nonzero $B_3$-invariant spherical harmonic polynomial of even degree $2n\ge4$. For every nonzero $\varepsilon$ for which $1+\varepsilon H_{2n}(\hat p)>0$ on $S^2$, the homogeneous $B_3$-invariant covariance symbol
   $$\widehat C_\varepsilon(p)=|p|^{-2s}\Bigl(1+\varepsilon H_{2n}(\hat p)\Bigr)$$
   fails reflection positivity in every coordinate hyperplane. More generally, no non-constant finite $B_3$-harmonic deformation of $|p|^{-2s}$ is coordinate-reflection positive. The proof uses the complex null cone $p^2=0$ and the sign oscillation of $\operatorname{Im}(z+q)^{-s-\ell}$ for $s+\ell>1$. This extends the archived degree-$4$ marginal no-go of `smy4pcj4c/m5` in two directions: arbitrary even harmonic degree and covariance symbols (rather than inverse kinetic symbols).

2. **Finite-jet rigidity of homogeneous fractional covariances (Corollary 2.4).** If a finite-polynomial family $\widehat C_t(p)=|p|^{-2s}A_t(\hat p)$ of smooth $B_3$-harmonic homogeneous covariances is positive and coordinate-reflection positive for all sufficiently small $t$ and has isotropic limit $A_0=1$, then every coefficient $A_k$ is constant on $S^2$. Smoothness is essential: the non-smooth additive symbol $(|p_1|^{2s}+|p_2|^{2s}+|p_3|^{2s})^{-1}$ is homogeneous of degree $-2s$, $B_3$-invariant, coordinate-reflection positive and anisotropic (Proposition 2.6).

3. **Exact OS quadratic Wick Gram-matrix inequalities (Theorem 3.1).** For every translation-invariant measure on $\mathcal S'(\mathbb R^3)$ that is reflection positive and reflection invariant in $x_1=0$, with finite fourth moments, and every finite collection of real half-space functions $f_i,g_i$ supported in $\{x_1>0\}$, the matrix
   $$G_{ij}=\operatorname{Cov}_\mu\!\bigl(\varphi(\theta_1 f_i)\varphi(\theta_1 g_i),\,\varphi(f_j)\varphi(g_j)\bigr)$$
   is positive semidefinite, with the explicit Wick expansion
   $$G_{ij}=C(\theta_1 f_i,f_j)\,C(\theta_1 g_i,g_j)
     +C(\theta_1 f_i,g_j)\,C(\theta_1 g_i,f_j)
     +\kappa_4(\theta_1 f_i,\theta_1 g_i,f_j,g_j).$$
   For $f_i=g_i=f_i$ and $f\ge0$ supported in a half-space, the scalar case combined with the archived Lebowitz/GHS inequality $\kappa_4\le0$ (`smy4pcj4c/m4`) gives the sharp two-sided bound
   $$-2\,C(\theta_1 f,f)^2\ \le\ 
     \kappa_4(\theta_1 f,\theta_1 f,f,f)\ \le\ 0.$$
   This is inherited by every DGR accumulation point on every shifted coordinate hyperplane. The lower bound is attained by Ising/Rademacher spins and the upper by Gaussian fields.

4. **A sharp reflection-positive GHS/Lebowitz counterexample to abstract $O(3)$ forcing (Theorem 4.1).** Independently of the DGR sequence, define $\phi(x)=\sum_{j=1}^3X_j(x_j)$ with $X_j$ i.i.d. stationary symmetric two-state telegraph processes. Then $\mu=\mathrm{law}(\phi)$ is a bounded scalar measure on $\mathcal S'(\mathbb R^3)$ which is translation- and $B_3$-invariant, reflection positive in every coordinate hyperplane, satisfies the DGR weighted quartic exponential bound for all $a>0,b>3/2,\theta>0$ with explicit constant $e^{144\pi^2\theta}$ at $b=2$, satisfies GHS and Lebowitz for all nonnegative Schwartz test functions, is non-Gaussian ($\kappa_4(\phi(0))=-6$), and is **not** $O(3)$-invariant (its covariance is $\sum_j e^{-2\kappa|x_j|}$). Hence the listed abstract hypotheses do not force $O(3)$. This measure is not claimed to be a DGR accumulation point.

---

## 0. Setting and imported facts

### 0.1 Notation

Let $B_3=O(3)\cap GL(3,\mathbb Z)$ be the hyperoctahedral group of order $48$ (signed permutation matrices). For $p\in\mathbb R^3\setminus\{0\}$ write $\hat p=p/|p|$ and
$$h_4(\hat p)=\sum_{i=1}^3\hat p_i^4-\frac35,\qquad |h_4|\le \frac25,\quad h_4\ge-\frac4{15}.$$
For a translation-invariant centred measure $\mu$ on $\mathcal S'(\mathbb R^3)$ write $C_\mu(f,g)=\int\varphi(f)\varphi(g)\,d\mu$ and, when it exists,
$$\widehat C_\mu(p)=\int_{\mathbb R^3}e^{-ip\cdot x}C_\mu(x)\,dx .$$
For a coordinate reflection $(\theta_j\varphi)(f)=\varphi(f\circ\theta_j)$, with $\theta_j$ the reflection $x_j\mapsto-x_j$, write $\theta_j f=f\circ\theta_j$. For a hyperplane reflection $\theta_H$, write $\theta_H$ for both the spatial map and its action on fields.

### 0.2 Imported established facts (cited, not re-proved)

- **DGR accumulation points.** For $3/4<s\le1$ the DGR lattice measures are tight for suitable mass counterterms; every accumulation point is translation- and $B_3$-invariant, reflection positive and reflection invariant in every coordinate hyperplane, non-Gaussian and has the weighted quartic exponential moment $\int e^{\theta\|A_{a,b}\varphi\|_2^4}d\mu<\infty$ for some $a,b>0,\theta>0$ (indeed the DGR estimates hold uniformly; see `smy4920nh/m3,m7`, `smy4nezdq/m3`, `smy4pcj4c/m7`). Here $A_{a,b}=M_{(1+|\cdot|)^{-b}}(1-\Delta)^{-a}$.
- **Covariance consequence of reflection positivity.** For a translation-invariant centred measure on $\mathcal S'(\mathbb R^d)$ with covariance $C$, reflection positivity in $x_1=0$ forces the centred Gaussian $\gamma_C$ with covariance $C$ to be reflection positive there (`smy4pcj4c/m7`, Lemma 2.2). For a Gaussian with spectral density $\widehat C$, coordinate reflection positivity in $x_1=0$ is equivalent to $z\mapsto\widehat C(\sqrt z,k_\perp)$ being, for a.e. $k_\perp=(p_2,p_3)$, a Stieltjes function on $\mathbb C\setminus(-\infty,0]$ (`smy4pcj4c/m7`, Lemma 2.1; `smy4pcj4c/m5`, Proposition 1.1). In particular a necessary condition is $\operatorname{Im}F(z)\le0$ for all $\operatorname{Im}z>0$.
- **$B_3$ invariant harmonic polynomials.** The $B_3$-invariant harmonic spaces in even degree are nonzero in every even degree $2n\ge4$; explicit representatives are
  $$H_4(p)=\sum_i p_i^4-\frac35|p|^4,\qquad H_6=2e_1^3-21e_1e_2+231e_3,$$
  where $e_1=\sum_i p_i^2$, $e_2=\sum_{i<j}p_i^2p_j^2$, $e_3=p_1^2p_2^2p_3^2$; both are harmonic and $B_3$-invariant (`smy4nezdq/m3`, Section 2). There is no degree-$2$ $B_3$-invariant harmonic polynomial (the only invariant quadratic is a multiple of $|p|^2$, whose Laplacian is $6$).
- **GHS and Lebowitz for DGR.** Every finite-volume DGR measure and every DGR accumulation point satisfies the GHS inequality for external fields $h\ge0$ and the Lebowitz inequality $\kappa_4(\varphi(f_1),\ldots,\varphi(f_4))\le0$ for nonnegative Schwartz $f_i$ (`smy4pcj4c/m4`, Theorems 1.1, 1.4, Corollary 1.2).
- **Wick powers.** In $d=3$, the Wick square $:\!\varphi^2\!:$ exists in $L^2$ for $s>3/4$ (`smy4920nh/m6`), in particular throughout the open DGR window.
- **Prior $h_4$ no-go.** For $K_{s,\alpha}=|p|^{2s}(1+\alpha h_4)$, $0<s<1$, the Gaussian covariance $K_{s,\alpha}^{-1}$ is coordinate-reflection positive iff $\alpha=0$ (`smy4pcj4c/m5`, Theorem 3.1); at $s=1$ the sharp cone is $-5/2<\alpha\le0$.

---

## 1. The covariance Stieltjes constraint

### Lemma 1.1 (necessary Stieltjes condition for arbitrary measures)

Let $\mu$ be a translation-invariant Borel probability measure on $\mathcal S'(\mathbb R^3)$ with finite second moments and covariance kernel $C$. Suppose that $\mu$ is reflection invariant and reflection positive in the hyperplane $x_1=0$, and that $\widehat C(p)$ is an ordinary even function of $p_1$ for fixed transverse momentum $k=(p_2,p_3)\ne0$. Then for almost every $k$, the function
$$F_{\mu,k}(z):=\widehat C(\sqrt z,k),\qquad z\in\mathbb C\setminus(-\infty,0],$$
is a Stieltjes function; in particular it is analytic in $\mathbb C\setminus(-\infty,0]$ and satisfies
$$\operatorname{Im}F_{\mu,k}(z)\le0\qquad(\operatorname{Im}z>0). \tag{1.1}$$

*Proof.* By `smy4pcj4c/m7`, Lemma 2.2, reflection positivity of $\mu$ implies reflection positivity of the centred Gaussian measure $\gamma_C$ with covariance $C$. By `smy4pcj4c/m7`, Lemma 2.1 (equivalently `smy4pcj4c/m5`, Proposition 1.1), Gaussian coordinate reflection positivity is equivalent to the a.e. Stieltjes property of $z\mapsto\widehat C(\sqrt z,k)$. The sign (1.1) is the standard Herglotz/Stieltjes property. $\square$

The point of the lemma is that any negative result about coordinate reflection positivity of a covariance symbol applies to **all** measures with that covariance, not only to Gaussian ones.

---

## 2. Harmonic null-cone obstruction for homogeneous covariance symbols

Throughout this section $0<s<1$, $z=p_1^2$, $q=p_2^2+p_3^2>0$, and $\delta=z+q=p^2$ near the complex null cone $p^2=0$.

### Lemma 2.1 (algebra of a $B_3$-harmonic polynomial on the null cone)

Let $n\ge1$ and let $H_{2n}(p)$ be a nonzero $B_3$-invariant homogeneous harmonic polynomial of degree $2n$. Then:

1. $H_{2n}$ is even in each variable $p_i$, hence is a polynomial of degree at most $n$ in $x_i=p_i^2$; in particular, for fixed real $p_2,p_3$,
   $$R_{p_\perp}(z):=H_{2n}(\sqrt z,p_2,p_3)$$
   is a real polynomial in $z$ of degree at most $n$.
2. For all $(p_2,p_3)$ in a nonempty open subset of $\mathbb R^2\setminus\{(0,0)\}$ (hence for a set of positive measure), $R_{p_\perp}$ vanishes at $z=-q$ to an order $m<n$. Consequently, with $\ell:=n-m\ge1$,
   $$\frac{R_{p_\perp}(z)}{(z+q)^n}
     =c_{p_\perp}\,\delta^{-\ell}+O(\delta^{-(\ell-1)}),
     \qquad c_{p_\perp}\in\mathbb R\setminus\{0\},\quad \delta=z+q . \tag{2.1}$$

*Proof.* $B_3$ contains all sign changes $p_i\mapsto-p_i$, so $H_{2n}$ is even in every $p_i$ and hence lies in $\mathbb R[p_1^2,p_2^2,p_3^2]$. Homogeneity gives degree $n$ in $x_i$.

If $R_{p_\perp}$ vanished to order at least $n$ at $z=-(p_2^2+p_3^2)$ for all $(p_2,p_3)$, then the polynomial $H_{2n}$ in the variables $(x_1,x_2,x_3)=(p_1^2,p_2^2,p_3^2)$ would be divisible by $(x_1+x_2+x_3)^n$. Since $H_{2n}$ is homogeneous of degree $n$ in the $x_i$, this forces
$H_{2n}(p)=c(p_1^2+p_2^2+p_3^2)^n=c|p|^{2n}$ for a constant $c$. But in $d=3$
$$\Delta |p|^{2n}=2n(2n+1)|p|^{2n-2}\ne0\qquad(n\ge1),$$
contradicting $\Delta H_{2n}=0$ unless $c=0$, which is excluded. Thus there is an open set of $(p_2,p_3)$ where the order $m$ is $<n$. The expansion (2.1) follows. $\square$

### Lemma 2.2 (sign oscillation near the null cone)

Let $0<s<1$, $\ell\ge1$, $c\in\mathbb R\setminus\{0\}$, $\varepsilon\in\mathbb C\setminus\{0\}$. Then for every $\eta>0$ there exist $\rho\in(0,\eta)$ and $\theta\in(0,\pi)$ such that
$$F(\delta):=\delta^{-s}\Bigl(1+\varepsilon c\,\delta^{-\ell}+o(\delta^{-\ell})\Bigr),
\qquad \delta=\rho e^{i\theta}, \tag{2.2}$$
satisfies $\operatorname{Im}F(\delta)>0$.

*Proof.* As $\rho\downarrow0$ the term $\varepsilon c\,\delta^{-(s+\ell)}$ dominates all the others because $\ell\ge1$ and $s>0$. Its imaginary part is
$$|\varepsilon c|\,\rho^{-(s+\ell)}\,\bigl(-\sin((s+\ell)\theta+\arg(\varepsilon c))\bigr).$$
Since $s+\ell>1$, the function $\theta\mapsto\sin((s+\ell)\theta+\phi)$ takes both signs on $(0,\pi)$ (equivalently, the arc $(s+\ell)\theta+\phi$ has length $(s+\ell)\pi>\pi$). Choosing $\theta$ at which the sine has the sign opposite to that of $-\arg(\varepsilon c)$ gives $\operatorname{Im}F(\delta)>0$ for all sufficiently small $\rho$. $\square$

### Theorem 2.3 (harmonic null-cone obstruction)

Let $0<s<1$. Let
$$A(\hat p)=\sum_{n=0}^{N}c_n H_{2n}(\hat p)$$
be a finite $B_3$-invariant spherical-harmonic polynomial expansion with $H_0=1$ and with at least one nonzero coefficient $c_n$ for $n\ge2$ (no degree-$2$ term exists), so that $A$ is nonconstant on $S^2$. Assume $\varepsilon\ne0$ is such that $1+\varepsilon A(\hat p)>0$ for every $\hat p\in S^2$. Then the homogeneous positive-definite symbol
$$\widehat C_\varepsilon(p):=|p|^{-2s}\Bigl(1+\varepsilon A(\hat p)\Bigr)
   =|p|^{-2s}\Bigl(1+\varepsilon\frac{P(p_1^2,p_2^2,p_3^2)}{(p_1^2+p_2^2+p_3^2)^N}\Bigr) \tag{2.3}$$
is **not** reflection positive in any coordinate hyperplane. Here $P$ is the homogeneous polynomial of degree $N$ in the variables $x_i=p_i^2$ obtained by putting the harmonic expansion over the common denominator $(x_1+x_2+x_3)^N$. Consequently, by Lemma 1.1, no translation-invariant measure $\mu$ with finite second moments and covariance symbol $\widehat C_\varepsilon$ can be reflection positive in any coordinate hyperplane.

*Proof.* It suffices to treat the hyperplane $x_1=0$; $B_3$ symmetry permutes the three coordinate directions. Put $q=p_2^2+p_3^2$ and $z=p_1^2$, so $p^2=z+q=:\delta$. Choose $N$ so that $A=P(x_1,x_2,x_3)/(x_1+x_2+x_3)^N$ with $P$ homogeneous of degree $N$ in $x$, and $A$ nonconstant means $P$ is not a multiple of $(x_1+x_2+x_3)^N$. For fixed $k=p_\perp\in\mathbb R^2\setminus\{0\}$, define
$$R_k(z):=P(z,k_2^2,k_3^2),\qquad
F_k(z):=\widehat C_\varepsilon(\sqrt z,k)
 =\delta^{-s}\Bigl(1+\varepsilon\frac{R_k(z)}{\delta^N}\Bigr). \tag{2.4}$$
We claim that for all $k$ in a nonempty open subset of $\mathbb R^2\setminus\{0\}$, the polynomial $R_k$ vanishes at $z=-q$ to an order $m<N$. Indeed, if it vanished to order at least $N$ for all $k=(p_2,p_3)$, then $P(x_1,x_2,x_3)$ would be divisible by $(x_1+x_2+x_3)^N$; since $P$ is homogeneous of degree $N$, this would force $P=c(x_1+x_2+x_3)^N$, contradicting that $A$ is nonconstant.

Fix such a $k$ and write $R_k(-q+\delta)=c_k\delta^m+O(\delta^{m+1})$ with $0\le m<N$ and $c_k\ne0$. Then, with $\ell:=N-m\ge1$,
$$F_k(z)=\delta^{-s}\Bigl(1+\varepsilon c_k\,\delta^{-\ell}+O(\delta^{-(\ell-1)})\Bigr)
       \qquad(\delta\to0). \tag{2.5}$$
By Lemma 2.2, for $z=-q+\delta$ with $\delta$ in the upper half-plane arbitrarily close to $0$, one has $\operatorname{Im}F_k(z)>0$. This contradicts the necessary Stieltjes condition (1.1). Since this argument applies on an open set of positive measure in $k$-space, the a.e. Stieltjes condition fails and $\widehat C_\varepsilon$ is not reflection positive in $x_1=0$. $\square$

**Remark 2.3.1.** The proof uses neither positivity of $\varepsilon$ nor smallness of $\varepsilon$; positivity on the sphere is only needed for $\widehat C_\varepsilon$ to be a positive-definite symbol. The obstruction comes from the complex null cone $p^2=0$, where the anisotropic harmonic term dominates the isotropic part. It is distinct from the two mechanisms in `smy4pcj4c/m5` (non-real poles for $\alpha>0$ and wrong boundary sign for $\alpha<0$); here the violation occurs inside the upper half-plane arbitrarily close to the null-cone branch point.

### Corollary 2.4 (finite-jet rigidity of homogeneous fractional covariances)

Let $0<s<1$, let $A_t(\hat p)=\sum_{k=0}^K t^k A_k(\hat p)$ be a finite polynomial in $t$ whose coefficients are finite $B_3$-invariant spherical-harmonic sums, and set $\widehat C_t(p)=|p|^{-2s}A_t(\hat p)$. Suppose that $A_t>0$ on $S^2$ and that $\widehat C_t$ is reflection positive in the coordinate hyperplanes for all sufficiently small real $t$. Then every $A_k(\hat p)$ is constant in $\hat p$ (so every $\widehat C_t$ is radial).

*Proof.* Expand $A_t$ in the $B_3$-harmonic basis. If some anisotropic harmonic coefficient $c_n(t)$ ($n\ge2$) is a nonzero polynomial in $t$, then for every sufficiently small $t$ with $c_n(t)\ne0$ the highest-degree nonzero harmonic term of $A_t$ is anisotropic and Theorem 2.3 contradicts coordinate reflection positivity. Hence all anisotropic coefficients vanish identically in $t$, leaving only the constant coefficient. $\square$

### Corollary 2.5 (the same obstruction for a general measure covariance)

If $\mu$ is a translation-invariant measure on $\mathcal S'(\mathbb R^3)$ with finite second moments whose covariance symbol equals $\widehat C_\varepsilon$ of (2.3), then $\mu$ cannot be reflection positive in any coordinate hyperplane. In particular the obstruction is not a Gaussian artifact: it constrains the two-point function of any reflection-positive theory.

*Proof.* Immediate from Lemma 1.1 and Theorem 2.3. $\square$

### Proposition 2.6 (sharpness: a non-smooth homogeneous anisotropic coordinate-RP symbol)

For $0<s<1$ define
$$\widehat C_{\rm add}(p):=\frac{1}{|p_1|^{2s}+|p_2|^{2s}+|p_3|^{2s}}. \tag{2.6}$$
Then:

1. $\widehat C_{\rm add}$ is homogeneous of degree $-2s$, $B_3$-invariant, nonradial, and satisfies the coordinate reflection-positivity Stieltjes condition in all three coordinate directions.
2. $\widehat C_{\rm add}$ is not smooth on $\mathbb R^3\setminus\{0\}$ (it has singularities along the coordinate axes for $2s<2$).

*Proof.* Fix $k=(p_2,p_3)\ne0$ and put $E=|p_2|^{2s}+|p_3|^{2s}>0$. For $z>0$ or $\operatorname{Im}z>0$,
$$\frac{1}{z^s+E}
 =\frac{\sin(\pi s)}{\pi}\int_0^\infty
   \frac{t^s}{E^2+2Et^s\cos(\pi s)+t^{2s}}\,\frac{dt}{z+t}, \tag{2.7}$$
as follows by Stieltjes inversion from the boundary value $z=-t+i0$: the density is $-\pi^{-1}\operatorname{Im}(E+t^s e^{i\pi s})^{-1}=\pi^{-1}t^s\sin(\pi s)/(E^2+2Et^s\cos\pi s+t^{2s})>0$. Hence $z\mapsto\widehat C_{\rm add}(\sqrt z,k)=1/(z^s+E)$ is Stieltjes for a.e. $k$, and the same holds in the other coordinate directions by symmetry. Nonradiality: at $|p|=1$,
$$\widehat C_{\rm add}(1,0,0)=1,\qquad
\widehat C_{\rm add}(1/\sqrt3,1/\sqrt3,1/\sqrt3)=3^{s-1}\ne1. \tag{2.8}$$
The singularity at coordinate axes is clear from the term $|p_1|^{2s}$ with $1<2s<2$ (in the DGR window $s>3/4$). $\square$

**Remark 2.6.1.** Thus smoothness (or analyticity) is essential in Theorem 2.3: the non-smooth additive symbol is coordinate-reflection positive, homogeneous of degree $-2s$, $B_3$-symmetric and anisotropic. At $s=1$ the additive symbol is rational and smooth; the sharp $s=1$ reflection-positive anisotropic Gaussian cone of `smy4pcj4c/m5` (e.g. $K_{1,-1}$) is a distinct endpoint phenomenon absent for $s<1$.

---

## 3. Exact OS quadratic Wick Gram-matrix inequalities

Let $\mu$ be a translation-invariant Borel probability measure on $\mathcal S'(\mathbb R^3)$ with finite fourth moments, reflection invariant and reflection positive in the hyperplane $x_1=0$. Write $\theta=\theta_1$ and $C(f,g)=C_\mu(f,g)$. The OS inner product on half-space cylinder polynomials is
$$(F,G)_{\rm OS}:=\int_{\mathcal S'(\mathbb R^3)}
  \overline{(\Theta F)(\varphi)}\,G(\varphi)\,d\mu(\varphi),
  \qquad (\Theta F)(\varphi)=F(\theta\varphi). \tag{3.1}$$
Reflection positivity says $(F,F)_{\rm OS}\ge0$ for every $F$ in the half-space algebra generated by $\{\varphi(f):\operatorname{supp}f\subset\{x_1>0\}\}$; this algebra extends to all polynomials in smeared half-space fields (`smy4920nh/m7`, Proposition 4.1, and `smy4pcj4c/m4`).

### Theorem 3.1 (quadratic Wick Gram matrix)

Let $f_1,\ldots,f_N,g_1,\ldots,g_N$ be real Schwartz functions supported in $\{x_1>0\}$. For
$$W_i:=\varphi(f_i)\varphi(g_i)-C(f_i,g_i)$$
define
$$G_{ij}:=\int (\Theta W_i)\,W_j\,d\mu . \tag{3.2}$$
Then:

1. The $N\times N$ real symmetric matrix $G=(G_{ij})$ is positive semidefinite.
2. Its entries have the exact Wick expansion
   $$G_{ij}
   =C(\theta f_i,f_j)\,C(\theta g_i,g_j)
    +C(\theta f_i,g_j)\,C(\theta g_i,f_j)
    +\kappa_4(\theta f_i,\theta g_i,f_j,g_j). \tag{3.3}$$

*Proof.* $W_i$ is a polynomial in half-space fields $\varphi(f_i),\varphi(g_i)$, hence lies in the half-space algebra. Therefore positivity of the OS form gives, for every real vector $c=(c_1,\ldots,c_N)$,
$$\sum_{i,j}c_ic_jG_{ij}
 =\Bigl(\sum_i c_iW_i,\sum_j c_jW_j\Bigr)_{\rm OS}\ge0,$$
which is (1). For (2), set $Y_i=\varphi(\theta f_i)$, $Z_i=\varphi(\theta g_i)$, $X_j=\varphi(f_j)$, $V_j=\varphi(g_j)$. By reflection invariance of $\mu$, $(\Theta W_i)W_j=(Y_iZ_i-C(f_i,g_i))(X_jV_j-C(f_j,g_j))$. All fields have zero mean, so Gaussian/Wick pairing (valid for arbitrary joint cumulants by the definition of connected four-point cumulants) gives
$$\begin{aligned}
&\mathbb E[(Y_iZ_i-C(f_i,g_i))(X_jV_j-C(f_j,g_j))]\\
&\quad=\mathbb E[Y_iZ_iX_jV_j]-C(f_i,g_i)C(f_j,g_j)\\
&\quad=C(Y_i,X_j)C(Z_i,V_j)+C(Y_i,V_j)C(Z_i,X_j)
     +\kappa_4(Y_i,Z_i,X_j,V_j),
\end{aligned}$$
because the first Wick pairing cancels the subtracted product. This is (3.3). $\square$

### Corollary 3.2 (scalar inequality and two-sided Lebowitz/OS bound)

Under the hypotheses of Theorem 3.1:

1. For every real $f$ supported in $\{x_1>0\}$,
   $$\operatorname{Cov}_\mu\bigl(\varphi(\theta f)^2,\varphi(f)^2\bigr)
    =2\,C(\theta f,f)^2+\kappa_4(\theta f,\theta f,f,f)\ \ge0, \tag{3.4}$$
   equivalently
   $$\kappa_4(\theta f,\theta f,f,f)\ \ge\ -2\,C(\theta f,f)^2. \tag{3.5}$$
2. If moreover $\mu$ satisfies the Lebowitz inequality $\kappa_4(\varphi(f_1),\ldots,\varphi(f_4))\le0$ for all $f_i\ge0$, and $f\ge0$, then $\theta f\ge0$ and
   $$-2\,C(\theta f,f)^2\ \le\ \kappa_4(\theta f,\theta f,f,f)\ \le\ 0. \tag{3.6}$$

*Proof.* Item 1 is (3.3) with $f_i=g_i=f$. Item 2 follows because all four test functions $\theta f,\theta f,f,f$ are nonnegative. $\square$

**Remark 3.2.1 (shifted hyperplanes).** If $\mu$ is also translation invariant, reflection positivity in $x_1=0$ propagates to every hyperplane $x_1=a$: since $\theta_a=\tau_{ae_1}\theta_0\tau_{-ae_1}$ and $\mu$ is translation invariant, the same argument applies after translating test functions. Thus (3.6) holds for $f$ supported in either half-space $x_1>a$ or $x_1<a$ with $\theta_{1,a}$ the reflection across $x_1=a$. By $B_3$ symmetry the analogous bounds hold for all three coordinate directions.

### Corollary 3.3 (inheritance by DGR accumulation points)

Let $\nu$ be any DGR accumulation point for $3/4<s\le1$. Then:

1. For every coordinate direction $j\in\{1,2,3\}$, every $a\in\mathbb R$, and every real Schwartz $f$ supported in one side of $\{x_j=a\}$, the matrix-valued inequality of Theorem 3.1 and the scalar bounds (3.5)–(3.6) hold for $\nu$ (with $f_i,g_i$ supported on one side and $\theta_{j,a}$ the reflection across $x_j=a$). In particular, for nonnegative $f$,
   $$-2\,C_\nu(\theta_{j,a}f,f)^2\ \le\ 
     \kappa_4^\nu(\theta_{j,a}f,\theta_{j,a}f,f,f)\ \le\ 0. \tag{3.7}$$
2. For the Wick square $:\!\varphi^2\!:$ (well-defined in $L^2$ for $s>3/4$), its two-point Schwinger function is a reflection-positive covariance: for fixed transverse momentum its partial Fourier transform is Stieltjes in $p_j^2$ a.e. Consequently, if its two-point symbol is exactly homogeneous of the finite-harmonic form (2.3), every anisotropic harmonic coefficient must vanish by Theorem 2.3.

*Proof.* (1) DGR accumulation points have uniform quartic exponential moments, so all joint moments of smeared fields converge along the subsequence to the limit; the Gram matrix entries of Theorem 3.1 are polynomials of degree at most four in smeared fields, hence the PSD inequalities pass to the limit. The Lebowitz inequality passes as in `smy4pcj4c/m4`, Theorem 1.4. Shifted planes follow from translation invariance. (2) $:\!\varphi^2\!:$ exists in $L^2$ for $s>3/4$ (`smy4920nh/m6`), its smeared half-space polynomials lie in the OS Hilbert space, and Lemma 1.1 (applied to the field $:\!\varphi^2\!:$) yields the Stieltjes condition; Theorem 2.3 then excludes nonzero finite-harmonic anisotropic homogeneous parts. $\square$

**Remark 3.3.1 (scope).** Corollary 3.3(2) is a conditional structural statement about a homogeneous finite-harmonic part; it is not a claim that the DGR Wick-square two-point function is homogeneous or that the interacting DGR limit is $O(3)$-invariant. What is unconditional is the family of inequalities (3.7) and the general PSD matrix (3.3) for every DGR accumulation point.

### Proposition 3.4 (sharpness of the two-sided bound)

1. **Upper saturation (Gaussian).** If $\mu$ is centred Gaussian, then $\kappa_4\equiv0$, so the right inequality in (3.6) is an equality, and the OS Gram matrix (3.3) reduces to
   $$G_{ij}=C(\theta f_i,f_j)C(\theta g_i,g_j)+C(\theta f_i,g_j)C(\theta g_i,f_j)\succeq0.$$
2. **Lower saturation (Rademacher/Ising).** Let $\sigma_i\in\{\pm1\}$ be centred Ising spins with $\mathbb E[\sigma_i\sigma_j]=C_{ij}$ and arbitrary joint law (for example any ferromagnetic Ising Gibbs measure). For single-site spins $f=\delta_x$, $g=\delta_y$ (or lattice test functions supported on one spin) one has $\sigma_i^2=1$, so
   $$\kappa_4(\sigma_j,\sigma_j,\sigma_i,\sigma_i)
    =\mathbb E[\sigma_j^2\sigma_i^2]-1-2C_{ij}^2
    =-2C_{ij}^2. \tag{3.8}$$
   Hence the lower bound in (3.5) is attained exactly. Exact finite-volume verifications on the open $2\times2$ Ising square are in `verify.py`; the Gram matrix for smeared half-space quadratic fields is non-zero, PSD, and satisfies (3.3) entry-by-entry.

*Proof.* Gaussian Wick theorem gives $\kappa_4=0$; for Rademacher spins $\sigma^2=1$ and the identity follows from (3.4) with zero variance of the constant square. $\square$

---

## 4. Application: a reflection-positive GHS/Lebowitz measure that is not $O(3)$

The following result is independent of the DGR sequence. It answers negatively the abstract question whether $B_3$ invariance, coordinate reflection positivity, the DGR quartic exponential tail, GHS/Lebowitz and non-Gaussianity force $O(3)$; it is not a statement about DGR accumulation points.

### Theorem 4.1 (bounded telegraph-sum scalar model)

Fix $\kappa>0$. Let $X(t)\in\{-1,+1\}$ be the stationary symmetric two-state Markov (telegraph) process with generator
$$Q=\begin{pmatrix}-\kappa&\kappa\\ \kappa&-\kappa\end{pmatrix},\qquad
\mathbb P(X(t)=y\mid X(0)=x)=\frac12\bigl(1+e^{-2\kappa|t|}xy\bigr),\quad x,y\in\{\pm1\}. \tag{4.1}$$
Let $X_1,X_2,X_3$ be i.i.d. copies and define, for $x=(x_1,x_2,x_3)\in\mathbb R^3$,
$$\varphi(x):=X_1(x_1)+X_2(x_2)+X_3(x_3)\in\{-3,-1,1,3\}. \tag{4.2}$$
Let $\mu$ be the law of $\varphi$ as an element of $\mathcal S'(\mathbb R^3)$ (bounded measurable functions act by integration against Schwartz test functions). Then:

1. $\mu$ is translation invariant and $B_3$-invariant, and is invariant under field parity $\varphi\mapsto-\varphi$.
2. $\mu$ is reflection invariant and reflection positive in every coordinate hyperplane.
3. For every $a>0$, $b>3/2$ and $\theta>0$,
   $$\int_{\mathcal S'(\mathbb R^3)}e^{\theta\|A_{a,b}\varphi\|_2^4}\,d\mu(\varphi)
     \le e^{81\,\theta\, I_b^2}<\infty,\qquad
     I_b:=\int_{\mathbb R^3}(1+|x|)^{-2b}\,dx=4\pi B(3,2b-3). \tag{4.3}$$
   In particular, at $b=2$, $I_2=4\pi/3$ and the bound is $e^{144\pi^2\theta}$; the DGR weighted quartic exponential bound holds with explicit constants.
4. For all nonnegative Schwartz external fields $h$ and test functions $f_1,f_2,f_3,f_4$,
   $$\kappa_3^{\mu_h}\bigl(\varphi(f_1),\varphi(f_2),\varphi(f_3)\bigr)\le0,
   \qquad
   \kappa_4^\mu\bigl(\varphi(f_1),\ldots,\varphi(f_4)\bigr)\le0. \tag{4.4}$$
   Thus $\mu$ satisfies GHS and Lebowitz inequalities for all nonnegative smearings.
5. $\mu$ is non-Gaussian: $\varphi(0)$ has the law of a sum of three independent symmetric Rademacher variables, with $\mathbb E\varphi(0)^2=3$, $\mathbb E\varphi(0)^4=21$, $\kappa_4(\varphi(0))=-6$.
6. $\mu$ is **not** $O(3)$-invariant. Its covariance is
   $$C_\mu(x)=\sum_{j=1}^3e^{-2\kappa|x_j|}, \tag{4.5}$$
   which is not radial: for $t>0$,
   $$C_\mu(t,0,0)=2+e^{-2\kappa t},\qquad
     C_\mu\!\Bigl(\frac t{\sqrt3},\frac t{\sqrt3},\frac t{\sqrt3}\Bigr)
     =3e^{-2\kappa t/\sqrt3}, \tag{4.6}$$
   with distinct limits $2$ and $0$ as $t\to\infty$.

**Scope.** $\mu$ is not claimed to be a DGR accumulation point. It is a bounded non-mixing model (it does not cluster); it shows only that the abstract list of properties in item (1)–(4) plus non-Gaussianity cannot imply $O(3)$.

#### Proof

*(1) Translation and $B_3$ invariance.* The telegraph process is stationary, so $X_j(\cdot+a_j)\stackrel{d}{=}X_j(\cdot)$; independence gives translation invariance. Each $X_j$ is time-reversal invariant since its transition matrix is symmetric; hence the joint law is invariant under sign changes $x_j\mapsto-x_j$ (which replace $X_j(\cdot)$ by $X_j(-\cdot)$), and under permutations of the three i.i.d. coordinates. These generate $B_3$. Field parity is the symmetry $X_j\mapsto-X_j$ of each symmetric process.

*(2) Reflection positivity.* First, the path measure $\nu_\kappa$ of the stationary telegraph process on $\mathbb R$ is reflection positive about $t=0$. Indeed, almost surely $X$ has no jump at $0$. Given $X(0)=x$, the future $(X(t))_{t>0}$ and the past $(X(-t))_{t>0}$ are independent Markov processes starting at $x$; reversibility (symmetry of the transition matrix) implies that the past has the same conditional law as the future. Hence for bounded cylinder functionals $F,G$ supported in $t>0$,
$$\int \overline{F(\theta X)}\,G(X)\,d\nu_\kappa(X)
 =\sum_{x=\pm1}\frac12\,\overline{\mathbb E_x[F]}\,\mathbb E_x[G]\ \ge0.$$
Stationarity gives reflection positivity about every time $a\in\mathbb R$.

Next, let $\nu_j$ be the law on $\mathcal S'(\mathbb R^3)$ of the lifted process $\psi_j(x)=X_j(x_j)$ and let $\nu_{23}$ be the law of $\psi_2+\psi_3$. For every fixed $h$ in the support of $\nu_{23}$, $h$ is independent of $x_1$ pointwise, i.e. $\theta_1h=h$. For cylinder functions $F,G$ supported in a half-space $x_1>0$ define $F_h(\psi):=F(\psi+h)$. Since $F$ depends only on test functions $f_k$ supported in $x_1>0$, $\psi\mapsto\psi(f_k)$ only involves the one-dimensional marginal $f_k^{\rm marg}(t)=\int f_k(t,x_\perp)dx_\perp$ supported in $t>0$, and $F_h$ is a half-space cylinder functional of the lifted $X_1$ (up to constants $h(f_k)$). Moreover
$$\Theta_1F_h(\psi)=F(\theta_1\psi+h)=F(\theta_1(\psi+h))=(\Theta_1F)(\psi+h),$$
because $\theta_1h=h$. Therefore
$$\begin{aligned}
\int \overline{(\Theta_1F)(\varphi)}\,G(\varphi)\,d\mu(\varphi)
&=\int_{\mathcal S'(\mathbb R^3)}\Bigl[
  \int \overline{F_h(\theta_1\psi)}\,G_h(\psi)\,d\nu_1(\psi)\Bigr]d\nu_{23}(h)\\
&\ge0
\end{aligned}$$
by reflection positivity of $\nu_1$ applied to $F_h$ and $G_h$. This proves reflection positivity (and reflection invariance, already clear from stationarity and symmetry) in $x_1=0$; by symmetry in all coordinate hyperplanes.

*(3) Quartic exponential tail.* $|\varphi(x)|\le3$ everywhere. The operator $(1-\Delta)^{-a}$ is convolution by the positive Bessel kernel $K_a\in L^1(\mathbb R^3)$ with $\|K_a\|_1=1$ for every $a>0$, so $\|(1-\Delta)^{-a}\varphi\|_\infty\le\|\varphi\|_\infty\le3$. Hence
$$\|A_{a,b}\varphi\|_2^2
 =\int_{\mathbb R^3}(1+|x|)^{-2b}|(1-\Delta)^{-a}\varphi(x)|^2\,dx
 \le 9\,I_b,$$
and therefore $\|A_{a,b}\varphi\|_2^4\le81 I_b^2$. Integrating $e^{\theta\|A_{a,b}\varphi\|_2^4}\le e^{81\theta I_b^2}$ gives (4.3). The beta integral $I_b=4\pi\int_0^\infty r^2(1+r)^{-2b}dr=4\pi B(3,2b-3)$ is finite for $b>3/2$; at $b=2$, $I_2=4\pi B(3,1)=4\pi/3$.

*(4) GHS and Lebowitz.* We first prove the one-dimensional statement for the telegraph process. Fix $\delta>0$ and sample $\sigma_n:=X(n\delta)$, $n\in\mathbb Z$. This is a stationary Markov chain with uniform stationary law $\frac12$, transition probabilities
$$\mathbb P(X((n+1)\delta)=y\mid X(n\delta)=x)
 =\frac12\bigl(1+r_\delta xy\bigr),\qquad r_\delta:=e^{-2\kappa\delta}.$$
Because $\frac12(1+r_\delta xy)=C_\delta e^{J_\delta xy}$ with
$$J_\delta:=\operatorname{arctanh}(r_\delta)=\frac12\log\frac{1+r_\delta}{1-r_\delta}>0,\qquad C_\delta=\frac12\sqrt{1-r_\delta^2},$$
every finite-window distribution is a ferromagnetic Ising Gibbs measure $\propto\exp(J_\delta\sum\sigma_n\sigma_{n+1}+\sum h_n\sigma_n)$ with $J_\delta>0$. The classical GHS and Lebowitz inequalities hold for every finite ferromagnetic Ising model (Griffiths–Hurst–Sherman; Lebowitz; see also `smy4pcj4c/m4` for the continuum smeared form). For nonnegative smooth compactly supported $g_1,\ldots,g_4$ and $h$ on $\mathbb R$, set $w_{i,n}=\delta g_i(n\delta)\ge0$, $h_n=\delta h(n\delta)\ge0$, and $S_i=\sum_n w_{i,n}\sigma_n$. Multilinearity of cumulants gives
$$\kappa_3^{\delta,h}(S_1,S_2,S_3)\le0,\qquad \kappa_4^\delta(S_1,\ldots,S_4)\le0.$$
As $\delta\downarrow0$, $S_i\to\int g_i(t)X(t)\,dt$ almost surely by bounded Riemann summability (the sample paths are bounded and piecewise constant); all variables are uniformly bounded by $\|g_i\|_1$, so all joint moments and hence cumulants converge. Therefore the one-dimensional stationary telegraph path measure satisfies GHS and Lebowitz for all nonnegative Schwartz smearings (extend from compactly supported to Schwartz by $L^1$ continuity of the bounded functionals).

Now for $\varphi(x)=\sum_jX_j(x_j)$ and nonnegative Schwartz $h,f_i$ on $\mathbb R^3$, define the marginals
$h_j(t):=\int_{\mathbb R^2}h(t,y)\,dy\ge0$, $f_{i,j}(t):=\int_{\mathbb R^2}f_i(t,y)\,dy\ge0$. Then
$$\varphi(h)=\sum_{j=1}^3X_j(h_j),\qquad \varphi(f_i)=\sum_{j=1}^3X_j(f_{i,j}).$$
Under the tilt by $h$ the three components remain independent, with $X_j$ tilted by the nonnegative field $h_j$. Hence joint cumulants of the independent sum equal sums of component cumulants:
$$\kappa_3^{\mu_h}(\varphi(f_1),\varphi(f_2),\varphi(f_3))
 =\sum_{j=1}^3\kappa_3^{\nu_{\kappa,h_j}}\bigl(X(f_{1,j}),X(f_{2,j}),X(f_{3,j})\bigr)\le0,$$
and similarly at $h=0$ for $\kappa_4$. This proves (4.4).

*(5) Non-Gaussianity.* At $x=0$ the three variables $X_j(0)$ are independent symmetric Rademacher variables, so $\mathbb P(\varphi(0)=\pm3)=1/8$ and $\mathbb P(\varphi(0)=\pm1)=3/8$. Thus $\mathbb E\varphi(0)^2=3$, $\mathbb E\varphi(0)^4=81/4+3/4=21$, and $\kappa_4(\varphi(0))=21-3\cdot9=-6\ne0$. A Gaussian field has fourth cumulant zero, so $\mu$ is non-Gaussian.

*(6) Non-$O(3)$.* From (4.1),
$$\mathbb E[X_j(t)X_j(0)]
 =\mathbb P(\text{same at }0,t)-\mathbb P(\text{different})
 =e^{-2\kappa|t|},$$
so $C_\mu(x)=\sum_j e^{-2\kappa|x_j|}$. The comparison (4.6) of two vectors with equal Euclidean norm $t$ shows that $C_\mu$ is not $O(3)$-invariant for large $t$ (limits $2$ versus $0$); an $O(3)$-invariant measure has an $O(3)$-invariant covariance. $\square$

### Proposition 4.2 (a concrete extra condition that does force $O(3)$)

Let $\mu$ be a $B_3$-invariant probability measure on $\mathcal S'(\mathbb R^3)$ which is invariant under the reflection $\theta_H$ across a hyperplane $H$ with unit normal $n$. If $\theta_H\notin B_3$, then $\mu$ is $O(3)$-invariant. The reflections belonging to $B_3$ are exactly the nine reflections with normals
$$e_1,e_2,e_3,\qquad \frac{e_i\pm e_j}{\sqrt2}\quad(1\le i<j\le3). \tag{4.7}$$
In particular, for a DGR accumulation point, reflection positivity and reflection invariance in one hyperplane whose normal is not proportional to any vector in (4.7) would imply full $O(3)$ invariance.

*Proof.* The closed subgroup generated by $B_3$ and $\theta_H$ is a closed subgroup of $O(3)$ containing $B_3$, hence by the maximality theorem (`smy4nezdq/m3`, Theorem 1.1) it is either $B_3$ or $O(3)$. If it were $B_3$, then $\theta_H\in B_3$, contradicting the hypothesis. Thus it is $O(3)$ and $\mu$ is invariant under the generated subgroup, hence under its closure $O(3)$. The list (4.7) is checked by enumerating the $48$ signed permutation matrices: $B_3$ contains exactly nine reflections (order-$2$, determinant $-1$, eigenvalue $-1$ of multiplicity one), with the displayed normals. $\square$

---

## 5. What is proved, what is not, and relation to the DGR problem

### 5.1 Proved in this report

1. Theorem 2.3 and Corollaries 2.4–2.5: no smooth homogeneous finite-harmonic $B_3$-anisotropic deformation of the fractional covariance $|p|^{-2s}$ ($0<s<1$) can be reflection positive in the coordinate hyperplanes; finite-jet isotropic rigidity; the obstruction constrains the covariance of any measure.
2. Proposition 2.6: sharpness of the smoothness hypothesis via the non-smooth additive homogeneous coordinate-RP symbol $(|p_1|^{2s}+|p_2|^{2s}+|p_3|^{2s})^{-1}$.
3. Theorem 3.1 and Corollaries 3.2–3.3: exact PSD Gram-matrix constraints on connected four-point cumulants of any reflection-positive measure; the two-sided bound $-2C(\theta f,f)^2\le\kappa_4(\theta f,\theta f,f,f)\le0$ for nonnegative half-space $f$; inheritance by every DGR accumulation point on every shifted coordinate hyperplane; a conditional Stieltjes constraint for the Wick square.
4. Proposition 3.4: Gaussian and Rademacher sharpness of the two-sided bound.
5. Theorem 4.1: an explicit bounded scalar measure satisfying translation/$B_3$/parity invariance, coordinate-hyperplane reflection positivity, the DGR weighted quartic exponential tail with explicit constants, GHS and Lebowitz inequalities for nonnegative smearings, and non-Gaussianity, but not $O(3)$-invariance. Proposition 4.2: an exact extra-hyperplane condition that forces $O(3)$.

### 5.2 What is not proved

- No claim is made that DGR accumulation points fail $O(3)$ invariance. Theorem 4.1 is an abstract counterexample outside the DGR sequence; the DGR family has additional specific kinetic and scaling structure not used in Theorem 4.1.
- No claim is made that DGR accumulation points satisfy clustering, uniqueness, or a mass gap. The measure of Theorem 4.1 does not cluster.
- No claim is made that the DGR Wick-square two-point function is homogeneous; Corollary 3.3(2) is conditional on an exact homogeneous finite-harmonic part.
- We do not prove a full classification of all smooth homogeneous coordinate-reflection-positive covariance symbols (only finite-harmonic expansions and finite-jet deformation rigidity). The non-smooth additive example shows that without smoothness the class is larger.

### 5.3 Interpretation

The Stieltjes/OS condition is surprisingly rigid on smooth homogeneous fractional symbols: any nonconstant finite harmonic anisotropy, of any even degree $\ge4$, produces an upper-half-plane violation of the Stieltjes sign near the complex null cone. At the same time, for general non-Gaussian measures, reflection positivity does not constrain the covariance alone; it produces exact PSD constraints on the quadratic Wick fields, which for DGR accumulation points yield the two-sided bound (3.7) on the connected four-point cumulant across every coordinate hyperplane. Theorem 4.1 shows that even combining all the abstract DGR hypotheses plus GHS/Lebowitz does not by itself force $O(3)$; extra input (such as reflection positivity in one non-$B_3$ hyperplane, specific DGR renormalization, or uniform control of anisotropic couplings) is genuinely necessary.

---

## 6. Verification summary

The deterministic script `verify.py` (output saved in `verify_output.txt`) checks:

1. $\Delta H_4=0$, $\Delta H_6=0$, $B_3$ invariance of $H_4,H_6$ over all 48 signed permutations, the values $H_4(e_1)=2/5$, $H_4(\text{diag})=-4/15$, $H_6(e_1)=2$, $H_6(\text{diag})=32/9$, and absence of a degree-$2$ $B_3$ harmonic.
2. The null-cone expansions $R_{p_\perp}(-q+\delta)$ for $H_4,H_6$ at $p_\perp=(1,0),(1,1)$: exact zero orders $m<n$, exact leading coefficients ($2,6,21,-462$) and exponents $\ell=n-m$ ($2,2,2,3$).
3. Numerical Herglotz-violation witnesses $\operatorname{Im}F_k(-q+\rho e^{i\theta})>0$ for $H_4$ and $H_6$ at $s=4/5$ for both signs of $\varepsilon$ (quoted values in `verify_output.txt`).
4. The additive non-smooth symbol: $\operatorname{Im}(z^s+E)^{-1}<0$ at sample upper-half-plane points and nonradial values at axis and body diagonal.
5. Exact finite-volume $2\times2$ Ising enumeration: single-site identity $\kappa_4(\sigma_j,\sigma_j,\sigma_i,\sigma_i)=-2C_{ij}^2$; nonzero PSD OS Gram matrices for smeared half-space quadratic fields, entry-by-entry agreement with $2R_{ij}^2+\kappa_4(\theta f_i,\theta f_i,f_j,f_j)$; general bilinear quadratic Gram matrix PSD; GHS values negative under a nonnegative external field.
6. Telegraph model: exact transition matrix $\exp(Qt)$ and autocorrelation $e^{-2\kappa|t|}$; sampled coupling $J_\delta=\operatorname{arctanh}(e^{-2\kappa\delta})>0$; nonradial covariance values at $t=5$; Rademacher moments $E_2=3,E_4=21,\kappa_4=-6$; tail integral $I_b=4\pi B(3,2b-3)$, $I_2=4\pi/3$, $81I_2^2=144\pi^2$; positive definiteness of sample Hankel covariance matrix.
7. Enumeration of the nine reflection elements of $B_3$ and their normals (Proposition 4.2).

---

## References

### Archived repository reports (imported facts)

- `results/fractional_qft_string_findings/README.md`, archived `swarm_smy45encj_m1,m8`: sharp reflection-positivity threshold $0<s\le1$ for fractional Gaussian covariance and Stieltjes/Källén–Lehmann representation.
- `results/fractional_interacting_qft_findings/README.md`, archived `swarm_smy4920nh_m3,m4,m6,m7`: DGR $B_3$ symmetry, finite-cycle positivity, Wick-power $L^2$ thresholds, quartic-moment-to-OS reduction, RSOS/OS0 estimates.
- `results/fractional_open_qft_findings/README.md`, archived `swarm_smy4nezdq_m3`: maximality of $B_3$ among closed subgroups of $O(3)$, all-degree harmonic ladder, explicit $H_4,H_6$.
- `results/fractional_open_qft_ii_findings/README.md`, archived:
  - `swarm_smy4pcj4c_m4`: GHS for all mass counterterms, pointwise $\kappa_4\le0$ and Lebowitz inequalities, inheritance by DGR accumulation points, Gaussian non-$O(3)$ witness;
  - `swarm_smy4pcj4c_m5`: Stieltjes criterion and no-go for homogeneous marginal $K_{s,\alpha}=|p|^{2s}(1+\alpha h_4)$ for $0<s<1$, sharp $s=1$ exception;
  - `swarm_smy4pcj4c_m6`: free all-order Ward no-go, Wick-power thresholds;
  - `swarm_smy4pcj4c_m7`: Lemmas 2.1–2.2 (Stieltjes criterion; covariance consequence of reflection positivity), Haar symmetrization and sharp $h_4$ bounds;
  - `swarm_smy4pcj4c_m8`: weighted norms and rotation generator.

### Standard analysis and probability references

- D. V. Widder, *The Laplace Transform*, Princeton University Press, 1941 (Bernstein–Widder and Stieltjes functions).
- R. S. Ellis, J. L. Monroe and C. M. Newman, *The GHS inequality for ferromagnetic lattice measures*, Comm. Math. Phys. **46** (1976) 167–182; J. L. Lebowitz, *GHS and other inequalities*, Comm. Math. Phys. **35** (1974) 87–92.
- P. Duch, M. Gubinelli, P. Rinaldi, *Parabolic stochastic quantisation of the fractional $\Phi^4_3$ model in the full subcritical regime*, arXiv:2303.18112v5, J. Eur. Math. Soc. (2026).
