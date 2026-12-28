# Sharp invariant-theoretic and functional-analytic obstructions to $O(3)$ rotation invariance of fractional $\Phi^4_3$ accumulation points

**Member:** `m3` (direction `d1`, swarm `smy4nezdq`)  
**Deliverables:** this `report.md`, deterministic `verify.py`, saved `verify_output.txt`.

---

## Abstract

We study route (A), continuous $O(3)$ rotation invariance of accumulation points of the Duch--Gubinelli--Rinaldi (DGR) fractional $\Phi^4_3$ lattice measures. The prior volume `smy4920nh` already proved the exact $B_3$ symmetry, the existence of degree-4 anisotropic invariants, the $B_3$/$O(3)$ moment and uniqueness criteria, and finite-torus/product-counterexample obstructions. We sharpen that picture with five exact results and one explicit numerical witness; none of them is claimed to prove rotation invariance of the DGR accumulation points.

1. **Group maximality (Theorem 1.1).** Every closed subgroup of $O(3)$ containing the order-$48$ hyperoctahedral group $B_3$ is either $B_3$ itself or the whole of $O(3)$. Consequently, a $B_3$-invariant measure is either $O(3)$-invariant or has exact isotropy group $B_3$, and invariance under **any single** $g\in O(3)\setminus B_3$ already implies full $O(3)$ invariance. This improves the previous irrational-angle sufficient condition: e.g. a $45^\circ$ rotation about a coordinate axis suffices.

2. **Complete harmonic ladder (Theorem 2.1).** The $B_3$-invariant harmonic polynomials on $\mathbb R^3$ have nonzero multiplicity in **every** even degree $2m\ge 4$ (and zero in degree $2$). Explicit degree-$4$ and degree-$6$ harmonics are constructed and checked. Thus there is no finite invariant-theory reason to stop at degree $4$; anisotropic channels exist in all even degrees.

3. **Arbitrary finite-jet invisibility on finite tori (Theorem 3.1).** For every finite set of Fourier modes and every desired even harmonic degree $2m\ge4$, there is a finite-torus probability measure that is translation- and $B_3$-invariant, reflection positive in all three coordinate hyperplanes, has exactly the free two-point function everywhere, restricts **exactly** to the free Gaussian on every prescribed finite set of low Fourier modes (all Schwinger functions and moments), yet has a nonzero anisotropic fourth cumulant at high modes. An explicit $N=6$, $s=4/5$ witness is verified with exact bond-OS eigenvalues and exact harmonic values. This shows that no argument based on finitely many low-momentum Schwinger functions or finitely many moments can establish $O(3)$ invariance.

4. **A fixed-sign obstruction for product-exponential mixtures (Theorem 4.1).** For every permutation-invariant mixture of product Poisson/exponential covariances
   $C_\mu(x)=\int\prod_{j=1}^3e^{-m_j|x_j|}\,d\mu(m)$,
   the degree-$4$ Taylor coefficient of $\widehat C_\mu$ at $p=0$ is
   $A\sum_jp_j^4+B\sum_{i<j}p_i^2p_j^2$ with $B\le A$, whereas $O(3)$ isotropy requires $B=2A$. Hence every non-degenerate such mixture has a strictly positive $h_4$-coefficient $A-B/2>0$; no tuning can make it isotropic even to fourth order. This strengthens the fixed-$m$ product-Gaussian example of the prior volume.

5. **Failure of weighted Sobolev control of rotation generators (Theorem 5.2).** For every $a,b>0$, the DGR weighted norm
   $N_{a,b}(\varphi)=\|(1+|x|)^{-b}(1-\Delta)^{-a}\varphi\|_2$
   has a unit ball that is not preserved by the infinitesimal rotation $L_{12}=x_1\partial_2-x_2\partial_1$ acting on field distributions: an explicit smooth sequence $\varphi_R$ satisfies $N_{a,b}(\varphi_R)\asymp R^{-2a}$ and
   $N_{a,b}(L_{12}\varphi_R)\asymp R^{1-2a}$. After normalizing $N_{a,b}=1$, the generator norm grows linearly in $R$. We also state precisely the dual-test-function caveat: fixed Schwartz tests remain controlled.

The exact remaining gap for the DGR accumulation points is unchanged: one needs either one new rotational symmetry/orientational universality, or a quantitative DGR-tail-assisted control of all anisotropic cumulants uniformly in the lattice spacing. The present results show which finite-order and norm-only routes cannot close it.

---

## 0. Setting and relation to prior accepted results

Let $B_3\subset O(3)$ be the group of $3\times3$ signed permutation matrices. It has order $3!\,2^3=48$, is exactly $O(3)\cap GL(3,\mathbb Z)$, and contains $-I$ and the order-$24$ octahedral rotation group
$O:=B_3\cap SO(3)$.

For the DGR lattice torus $\mathbb T^3_{\varepsilon,M}$ and spectral fractional Laplacian symbol $q_\varepsilon(k)^{2s}$ ($s\in(3/4,1]$), the established facts used here without re-proof are:

- the finite lattice measure $\nu_{\varepsilon,M}$ is translation- and $B_3$-invariant, and reflection positive in every coordinate hyperplane for $0<s\le1$;
- any accumulation point $\nu$ on $\mathcal S'(\mathbb R^3)$ is non-Gaussian, translation/B$_3$ invariant, reflection positive, and satisfies the quartic weighted bound (DGR)
  $$\int e^{\theta\|(1+|x|)^{-b}(1-\Delta)^{-a}\varphi\|_{L^2}^4}\,\nu(d\varphi)<\infty \tag{0.1}$$
  for some $a,b>0$, $\theta>0$;
- the prior `smy4920nh/m3` report proved the moment-determinacy and $O(3)$/uniqueness criteria, the degree-$4$ invariant $h_4$ and dimensions $(1,5,15)$, the fixed product-Gaussian and $\sin$-pushforward counterexamples, the low-degree invariant table, and the finite-torus $N=4$ Gaussian-mixture example.

We cite these as prior results. The present report adds Theorems 1.1, 2.1, 3.1, 4.1 and 5.2, together with the explicit degree-$6$ harmonic and the $N=6$ high-shell witness.

---

## 1. Group-theoretic maximality of $B_3$

### Theorem 1.1 (closed overgroups of $B_3$)

Let $G\le O(3)$ be a closed subgroup with $B_3\subseteq G$. Then $G=B_3$ or $G=O(3)$.

#### Proof

Put $H:=G\cap SO(3)$. Then $H$ is a closed subgroup of $SO(3)$ containing the octahedral rotation group $O$, of order $24$.

Recall the standard classification of closed subgroups of $SO(3)$: $H$ is either finite (cyclic, dihedral, tetrahedral $A_4$ of order $12$, octahedral $S_4$ of order $24$, or icosahedral $A_5$ of order $60$), or has identity component $SO(2)$ (an $O(2)$-type subgroup preserving a line), or $H=SO(3)$.

- If $H$ is finite and contains $O$ of order $24$, then $|H|$ is a multiple of $24$. Cyclic and dihedral groups cannot contain the three $90^\circ$ rotations of $O$ about orthogonal axes (in a dihedral group only rotations about one axis can have order $>2$); tetrahedral $A_4$ has order $12<24$; icosahedral $A_5$ has order $60$, which is not divisible by $24$; the remaining finite subgroup of order divisible by $24$ is the octahedral group of order $24$, so $H=O$.
- If $H$ has identity component $SO(2)$, then $H$ is contained in the normalizer of $SO(2)$ in $SO(3)$, namely the $O(2)$ subgroup preserving the rotation axis. But $O$ contains $90^\circ$ rotations about three orthogonal axes, so no single line is invariant under $O$. This case is impossible.
- Hence $H=SO(3)$ or $H=O$.

If $H=SO(3)$, then $G$ contains all orientation-preserving orthogonal maps; since $B_3$ contains orientation-reversing elements (e.g. a reflection), $G=O(3)$.

If $H=O$, take $g\in G$. If $\det g=1$, then $g\in O$. If $\det g=-1$, then $(-I)g\in SO(3)$ and lies in $H=O$, so $g\in(-I)O$. Since $B_3=O\cup(-I)O$, this gives $G\subseteq B_3$, hence $G=B_3$. $\square$

### Corollary 1.2 (symmetry dichotomy and one-extra-element test)

1. For any Borel probability measure $\nu$ on a space with a continuous $O(3)$-action, its isotropy group
   $G_\nu=\{g\in O(3):g_*\nu=\nu\}$
   is closed. If $\nu$ is $B_3$-invariant, then either $G_\nu=B_3$ or $G_\nu=O(3)$; there is no intermediate closed orthogonal symmetry group.
2. If $\nu$ is $B_3$-invariant and is invariant under **one** element $g\in O(3)\setminus B_3$, then $\nu$ is $O(3)$-invariant.
3. In particular, invariance under a $45^\circ$ rotation about any coordinate axis implies full $O(3)$ invariance. (Prior work used an irrational angle; irrationality is sufficient but not necessary.)

#### Proof

$G_\nu$ is closed by weak continuity of the action. Apply Theorem 1.1. The $45^\circ$ rotation is not in $B_3$ because its entries are irrational. $\square$

### Consequence for DGR

Every DGR accumulation point is $B_3$-invariant. If it is not $O(3)$-invariant, its exact orthogonal symmetry group is precisely $B_3$. To prove $O(3)$ invariance it suffices to establish invariance under any single non-$B_3$ rotation; no special irrational angle is needed.

---

## 2. The complete $B_3$ harmonic ladder

Write $p=(p_1,p_2,p_3)$ and let $e_1,e_2,e_3$ be the elementary symmetric functions of $(p_1^2,p_2^2,p_3^2)$:
$$e_1=p_1^2+p_2^2+p_3^2=|p|^2,\qquad
e_2=p_1^2p_2^2+p_2^2p_3^2+p_3^2p_1^2,\qquad
e_3=p_1^2p_2^2p_3^2. \tag{2.1}$$
They have degrees $2,4,6$ in $p$.

### Theorem 2.1 (invariant ring and harmonic dimensions)

1. The algebra of $B_3$-invariant polynomials in $p$ is
   $\mathbb R[p]^{B_3}=\mathbb R[e_1,e_2,e_3]$, with Hilbert series
   $$H_{B_3}(t)=\frac{1}{(1-t^2)(1-t^4)(1-t^6)}. \tag{2.2}$$
   The $O(3)$-invariant polynomial algebra is $\mathbb R[e_1]$ with Hilbert series $H_{O(3)}(t)=(1-t^2)^{-1}$.
2. Let $a_{2n}=[t^{2n}]H_{B_3}(t)$ (the number of partitions of $n$ into parts $1,2,3$). The space $\mathcal H_{2n}^{B_3}$ of $B_3$-invariant harmonic homogeneous polynomials of degree $2n$ has dimension
   $$h_{2n}:=a_{2n}-a_{2n-2}\qquad(n\ge1). \tag{2.3}$$
3. $h_2=0$, and $h_{2n}\ge1$ for every $n\ge2$. In particular, there is an anisotropic $B_3$-invariant harmonic polynomial in every even degree $2m\ge4$.

#### Proof

A signed permutation sends $p_i$ to $\pm p_{\pi(i)}$. Invariants are therefore symmetric polynomials in the three squares $p_i^2$, which are generated by $e_1,e_2,e_3$; the degrees give (2.2). For the harmonic decomposition, every homogeneous polynomial of degree $d$ is uniquely a sum of $|p|^{2j}H_{d-2j}$ with $H_{d-2j}$ harmonic. Since $|p|^2=e_1$ is $B_3$-invariant, taking $B_3$ invariants gives $a_{2n}=\sum_{j=0}^nh_{2n-2j}$, hence (2.3).

For the strict monotonicity $a_{2n}>a_{2n-2}$ ($n\ge2$): $a_{2n}=p_{\le3}(n)$ counts partitions of $n$ into parts at most $3$. Adding a part $1$ injects partitions of $n-1$ into those of $n$, and for every $n\ge2$ there is a partition of $n$ without a part $1$ (take all $2$'s if $n$ is even, and one $3$ plus $2$'s if $n\ge3$ is odd). Hence the inclusion is strict. $\square$

The first dimensions are
$$a_{0},a_{2},\ldots,a_{18}=1,1,2,3,4,5,7,8,10,12,$$
$$h_0,h_2,\ldots,h_{18}=1,0,1,1,1,1,2,1,2,2. \tag{2.4}$$
Thus degree $12$ has two independent invariant harmonic channels; all even degrees $\ge4$ have at least one.

### Explicit low harmonics

Set
$$h_4(p):=p_1^4+p_2^4+p_3^4-\frac35|p|^4
=2\left(\frac15e_1^2-e_2\right). \tag{2.5}$$
The prior report already used $h_4$; its sign/relation here is
$$H_4:=e_2-\frac15e_1^2=-\frac12 h_4,\qquad \Delta H_4=0. \tag{2.6}$$
At degree $6$ define
$$H_6:=2e_1^3-21e_1e_2+231e_3. \tag{2.7}$$
A direct computation gives $\Delta H_6=0$. Both are anisotropic: on the unit coordinate axis and the unit diagonal direction,
$$h_4(1,0,0)=\frac25,\qquad h_4\left(\frac1{\sqrt3},\frac1{\sqrt3},\frac1{\sqrt3}\right)=-\frac4{15}; \tag{2.8}$$
$$H_6(1,0,0)=2,\qquad H_6\left(\frac1{\sqrt3},\frac1{\sqrt3},\frac1{\sqrt3}\right)=\frac{32}{9}. \tag{2.9}$$
Equations (2.6)--(2.9) are checked symbolically in `verify.py`.

The prior volume recorded the degree-$4$ invariant $h_4$ and the dimensions at low degree; the all-degree statement (2.3)--(2.4) and explicit $H_6$ are new here.

---

## 3. Arbitrary finite-jet invisibility on finite tori

The following finite-dimensional theorem shows that no proof based on a fixed finite set of low-momentum Schwinger functions, or on a fixed finite truncation of the invariant ring, can force $O(3)$ invariance. It is an exact obstruction at finite torus, not a counterexample in the DGR quartic-tail class; the distinction is stated explicitly below.

### 3.1 The finite-torus construction

Let $N$ be even and $\Lambda_N=(\mathbb Z/N\mathbb Z)^3$. For $k=(k_1,k_2,k_3)\in\Lambda_N$, put
$$\lambda_j(k):=2-2\cos\frac{2\pi k_j}{N},\qquad L(k):=\sum_{j=1}^3\lambda_j(k), \tag{3.1}$$
and let $q_k\in(-\pi,\pi]^3$ be the reduced wave vector $q_{k,j}=2\pi k_j/N$ reduced mod $2\pi$. Fix $0<s<1$ and $m^2>0$. Define the free lattice symbol
$$\widehat C_0(k):=\frac{1}{L(k)^s+m^2}>0. \tag{3.2}$$

For any even degree $2r\ge4$, let $H_{2r}\in\mathcal H_{2r}^{B_3}$ be a nonzero $B_3$-invariant harmonic polynomial from Theorem 2.1 (for example $H_4$ or $H_6$). Let $\eta$ be a $B_3$-invariant cutoff on the finite set $\Lambda_N$, vanishing on a prescribed low-momentum subset. For concreteness one may take
$$\eta_R(k):=\mathbf 1_{\{L(k)>R\}} \tag{3.3}$$
for some $R>0$; this is $B_3$-invariant because $L$ is. Put
$$\widehat D_r(k):=\eta_R(k)\,H_{2r}(q_k). \tag{3.4}$$
Then $\widehat D_r$ is real, even, and $B_3$-invariant.

Choose $\delta>0$ so small that
$$\widehat C_\pm(k):=\widehat C_0(k)\pm\delta\widehat D_r(k)>0\quad\text{for all }k, \tag{3.5}$$
and also so small that both covariance matrices remain reflection positive in every coordinate hyperplane. Such $\delta$ exists: the finite set of values is finite for positivity, and for $0<s<1$ the bond-reflection OS matrices of $C_0$ are strictly positive definite (the finite-cycle Hausdorff theorem of `smy45encj/m1`), so their minimum eigenvalue over finitely many transverse modes is positive. Reflection positivity in coordinate $1$ is preserved by small perturbations; $B_3$ invariance gives coordinates $2,3$.

Let $\gamma_\pm$ be the centred Gaussian measures on $\mathbb R^{\Lambda_N}$ with covariance symbols $\widehat C_\pm$, and define the mixture
$$\mu:=\frac12(\gamma_++\gamma_-). \tag{3.6}$$

### Theorem 3.1 (finite-jet invisibility and high-mode anisotropy)

Under the above choices:

1. **Symmetries and positivity.** $\mu$ is translation invariant, $B_3$-invariant, and reflection positive across every bond coordinate hyperplane.
2. **Exact free two-point function.** The two-point function of $\mu$ is exactly that of the free lattice Gaussian $\gamma_0$:
   $$\mathbb E_\mu[\varphi(x)\varphi(y)]=C_0(x-y)\quad\text{for all }x,y\in\Lambda_N. \tag{3.7}$$
3. **Exact invisibility on any low shell.** On every Fourier mode $k$ where $\widehat D_r(k)=0$, the restrictions of $\gamma_+$ and $\gamma_-$ coincide with $\gamma_0$. Hence the restriction of $\mu$ to any prescribed finite set $K_0$ of modes with $\eta_R=0$ on $K_0$ and on the bilinear pairings of its test functions is exactly the free Gaussian law: all Schwinger functions and all moments with Fourier support in $K_0$ agree with $\gamma_0$.
4. **Nonzero anisotropic fourth cumulant at high modes.** For test functions $f_1,\dots,f_4$, writing
   $D(f,g):=\sum_k\widehat D_r(k)\widehat f(k)\widehat g(-k)$ (up to the standard torus normalization), the connected four-point cumulant is
   $$\kappa_4^\mu(f_1,f_2,f_3,f_4)
   =\delta^2\bigl[D(f_1,f_2)D(f_3,f_4)+D(f_1,f_3)D(f_2,f_4)+D(f_1,f_4)D(f_2,f_3)\bigr]. \tag{3.8}$$
   In particular, for a single Fourier mode $k$ it is $3\delta^2\widehat D_r(k)^2$ (more precisely, the corresponding pairing-channel symbol is $\delta^2\widehat D_r(k)\widehat D_r(k')$).
   If there are equal-Euclidean-norm modes $k,k'$ not related by $B_3$ with
   $\widehat D_r(k)\ne\widehat D_r(k')$, then this fourth cumulant is not rotationally isotropic.
5. **Non-Gaussianity.** If $\widehat D_r\not\equiv0$, then $\mu$ is non-Gaussian.

#### Proof

1: translation invariance and $B_3$ are built into $\widehat C_\pm$; RP follows from small perturbation of the strictly positive OS forms of $C_0$ and convexity. 2: $\frac12(\widehat C_++\widehat C_-)=\widehat C_0$. 3: if $\widehat D_r(k)=0$ on all modes appearing in the Fourier supports and in their pairwise sums, then the restricted covariances of $\gamma_\pm$ are identical; a finite-dimensional Gaussian is determined by its covariance. 4: under a Gaussian with covariance $C_s=C_0+s\delta D$, Wick's theorem gives the sum of three products; averaging $s=\pm1$ kills the linear terms and leaves $\delta^2$ times products of $D$'s, then subtracting the products of the two-point function of $\mu$ yields (3.8). 5 follows from a nonzero fourth cumulant. $\square$

**Exact zero-order consistency.** For a real-zero-sum tuple $k,-k,\ell,-\ell$ with $k\ne\pm\ell$, only the pairing $(k,-k)(\ell,-\ell)$ contributes in (3.8), giving
$$\kappa_4(k,-k,\ell,-\ell)=\delta^2\widehat D_r(k)\widehat D_r(\ell). \tag{3.9}$$

### 3.2 Explicit verified $N=6$ witness

Take $N=6$, $s=4/5$, $m^2=1$, cutoff $L(k)>2.5$ in (3.3), and in (3.4) use the scalar multiple $h_4=-2H_4$ of the degree-$4$ harmonic (a nonzero constant multiple does not change positivity or the ratio test), with $\delta=10^{-8}$. The computation in `verify.py` gives:

- $\min_k\widehat C_0(k)=0.120476526549\ldots$;
- $\max_k|\widehat D_2(k)|=233.781818\ldots$;
- $\widehat C_\pm(k)>0$ for all $216$ modes, with minima $0.120474188731\ldots$ and $0.120478864367\ldots$;
- the minimum bond-reflection OS eigenvalue (over all transverse modes) is
  $$5.694003336133\times10^{-6}\quad(C_0),\qquad
  5.826659184334\times10^{-6}\quad(C_+),\qquad
  5.561337953009\times10^{-6}\quad(C_-), \tag{3.10}$$
  all strictly positive;
- $197$ modes have $\widehat D_2\ne0$, and all $19$ modes with $L(k)\le2.5$ have $\widehat D_2=0$.

The two integer wave vectors $n=(3,0,0)$ and $n'=(2,2,1)$ have equal Euclidean norm, $|q_n|^2=|q_{n'}|^2=\pi^2$, and are not related by $B_3$. With $q=\pi n/3$,
$$h_4(q_n)=\frac25\pi^4,\qquad h_4(q_{n'})=-\frac{26}{135}\pi^4,\qquad
\frac{h_4(q_n)}{h_4(q_{n'})}=-\frac{27}{13}. \tag{3.11}$$
Thus the fourth-cumulant symbol at these equal-norm modes (equivalently a single real mode at the self-dual mode $n=(3,0,0)$, or the pairing-channel symbol for $n'$) has ratio $(27/13)^2=4.313609\ldots$, while the two-point function is exactly the free $C_0$ everywhere and every mode with $L\le2.5$ is indistinguishable from free at all orders.

### 3.3 Scope and limitation of Theorem 3.1

The measure $\mu$ is a finite-dimensional Gaussian mixture. By the prior volume's Gaussian-tail lemma, every nondegenerate Gaussian or Gaussian mixture violates the quartic exponential bound (0.1). Thus Theorem 3.1 is **not** a counterexample satisfying the full DGR list; it is an exact finite-dimensional obstruction to finite-jet/low-mode methods. Indeed, (0.1) implies moment determinacy, so a measure satisfying (0.1) cannot have an exact nondegenerate Gaussian marginal at all orders (the exponential tail excludes Gaussian growth). Any proof inside the DGR class must use the uniform tail quantitatively, not just finitely many Schwinger functions in a fixed low momentum region. The prior `smy4920nh/m3` and `m7` bounded $\sin$-pushforward examples already show that even the full DGR list plus clustering does not force $O(3)$.

---

## 4. A fixed-sign fourth-order obstruction for product-exponential mixtures

We now give a continuum theorem sharpening the prior fixed-$m$ product-Gaussian example to all exchangeable mixtures, with a strict sign fixed by Cauchy--Schwarz.

### Theorem 4.1 (product-Poisson mixtures cannot be isotropic at degree $4$)

Let $\mu$ be a probability measure on $(0,\infty)^3$ invariant under permutations of the coordinates. Define
$$C_\mu(x):=\int_{(0,\infty)^3}\prod_{j=1}^3e^{-m_j|x_j|}\,d\mu(m),\qquad x\in\mathbb R^3. \tag{4.1}$$
Assume
$$\int_{(0,\infty)^3}\frac{1}{m_1m_2m_3}\left(1+\sum_{j=1}^3\frac1{m_j^4}\right)d\mu(m)<\infty. \tag{4.2}$$
Then:

1. $C_\mu$ is a bounded continuous positive-definite function, $C_\mu(0)=1$, giving the covariance of a centred translation-invariant Gaussian field on $\mathcal S'(\mathbb R^3)$. The measure is $B_3$-invariant and reflection positive in every coordinate hyperplane.
2. Its Fourier transform $\widehat C_\mu(p)=\int\prod_{j=1}^3\frac{2m_j}{p_j^2+m_j^2}\,d\mu(m)$ has the small-$p$ expansion
   $$\widehat C_\mu(p)=\widehat C_\mu(0)-\kappa_2\sum_{j=1}^3p_j^2
   +A\sum_{j=1}^3p_j^4+B\sum_{1\le j<k\le3}p_j^2p_k^2+o(|p|^4), \tag{4.3}$$
   with
   $$A=\int y_1^2\,d\nu(y)>0,\qquad B=\int y_1y_2\,d\nu(y),\qquad
   y_j:=m_j^{-2},\quad d\nu(y):=8\sqrt{y_1y_2y_3}\,\mu(dm).
   $$
   (Here $\kappa_2=\int y_1\,d\nu(y)>0$ is permutation-symmetric and does not affect the $O(3)$ question.)
3. $B\le A<2A$. Decomposing the degree-$4$ part as
   $$A\sum_jp_j^4+B\sum_{j<k}p_j^2p_k^2
   =a|p|^4+d\,h_4(p), \tag{4.4}$$
   one has
   $$d=A-\frac B2\ge\frac A2>0. \tag{4.5}$$
   Thus the coefficient of the anisotropic harmonic $h_4$ is strictly positive for every non-degenerate such mixture; in particular the covariance is never $O(3)$-invariant, even at fourth order. ($O(3)$ isotropy would require $B=2A$, i.e. $d=0$.)

#### Proof

1: each factor $C_m(x)=\prod_j e^{-m_j|x_j|}$ has Fourier transform $\prod_j2m_j/(p_j^2+m_j^2)>0$ and is therefore positive definite; dominated convergence gives continuity at $0$ (since $C_m(x)\to1$ as $x\to0$ and $|C_m|\le1$). Integral preservation gives positive definiteness. Reflection positivity: for $f$ supported in $\{x_1\ge0\}$,
$$\langle f,C_m\theta f\rangle
=\iint F(x_\perp)F(y_\perp)K_\perp(x_\perp-y_\perp)\,dx_\perp dy_\perp\ge0, \tag{4.6}$$
where $F(x_\perp)=\int_0^\infty f(x_1,x_\perp)e^{-m_1x_1}\,dx_1$ and
$K_\perp(z)=e^{-m_2|z_2|}e^{-m_3|z_3|}$ is positive definite. Integrating over $\mu$ preserves nonnegativity. The other coordinate directions are identical; exchangeability gives $B_3$.

2: for fixed $m$, set $y_j=m_j^{-2}$ and factor
$$\prod_{j=1}^3\frac{2m_j}{p_j^2+m_j^2}
=8\sqrt{y_1y_2y_3}\prod_{j=1}^3(1+y_jp_j^2)^{-1}.$$
Expanding to second order in $y_jp_j^2$ gives the stated coefficients after integration; assumption (4.2) justifies dominated convergence. All coefficients for the three variables are equal by symmetry.

3: by exchangeability and Cauchy--Schwarz in $L^2(\nu)$,
$$B=\int y_1y_2\,d\nu\le\left(\int y_1^2\,d\nu\right)^{1/2}\left(\int y_2^2\,d\nu\right)^{1/2}=A. \tag{4.7}$$
Strict positivity $A>0$ follows because $\mu$ is a probability measure on $(0,\infty)^3$ and the weight is positive with finite mass. Hence $B\le A<2A$, so $d=A-B/2\ge A/2>0$.

To check (4.4), note $h_4=\sum_jp_j^4-\frac35|p|^4$ has coefficients $2/5$ on $p_j^4$ and $-6/5$ on $p_j^2p_k^2$. Setting $a=\frac35A+\frac15B$ and $d=A-\frac B2$ gives exactly (4.4). $\square$

### Corollary 4.2 (bounded pushforwards)

If additionally $0<m_0\le m_j\le M_0<\infty$ for all $j$, then $C_\mu(x)\to0$ exponentially in every coordinate. The Gaussian field with covariance $C_\mu$ admits a continuous modification (uniformly Lipschitz covariance), and the pointwise pushforward $\phi=\sin(G)$ is bounded, translation/B$_3$ invariant, reflection positive, mixing, satisfies the DGR quartic bound (0.1) for every $a>0,b>3/2$ and every $\theta>0$, and has two-point function $e^{-1}\sinh(C_\mu(x))$. By (4.5), $C_\mu$ is not $O(3)$-invariant, hence neither is $\phi$ nor its law. Thus every such mixture yields another full-DGR-list clustering counterexample to implication “DGR properties $\Rightarrow O(3)$.” This generalizes the fixed-$m$ construction of the prior volume; no new novelty is claimed for the existence statement itself.

---

## 5. The DGR weighted Sobolev norm does not control the rotation generator

Let
$$w_b(x):=(1+|x|)^{-b},\qquad
N_{a,b}(\varphi):=\|w_b(1-\Delta)^{-a}\varphi\|_{L^2(\mathbb R^3)},\qquad a,b>0. \tag{5.1}$$
This is exactly the weighted smoothing norm appearing in (0.1). Let
$$L_{12}:=x_1\partial_2-x_2\partial_1 \tag{5.2}$$
be the infinitesimal generator of rotations in the $(x_1,x_2)$ plane.

### Lemma 5.1 (oscillatory Bessel-potential asymptotic)

Let $\chi\in C_c^\infty(\mathbb R^3;\mathbb R)$ be supported in $\{x_2>0\}$, and set
$$\varphi_R(x):=\chi(x)\cos(Rx_1),\qquad R>0. \tag{5.3}$$
Then for every $a,b>0$,
$$N_{a,b}(\varphi_R)\asymp_{a,b,\chi} R^{-2a},\qquad
N_{a,b}(L_{12}\varphi_R)\asymp_{a,b,\chi} R^{1-2a}\quad(R\to\infty). \tag{5.4}$$

#### Proof

First consider the complex wave packet $\psi_R(x)=\chi(x)e^{iRx_1}$. Its Fourier transform is $\widehat\psi_R(\xi)=\widehat\chi(\xi-Re_1)$. Therefore
$$\widehat{(1-\Delta)^{-a}\psi_R}(\xi)
=(1+|\xi|^2)^{-a}\widehat\chi(\xi-Re_1).$$
Put $\xi=\eta+Re_1$. Then
$$(1+|\eta+Re_1|^2)^{-a}
=R^{-2a}\left(1+\frac{2\eta_1}{R}+\frac{1+|\eta|^2}{R^2}\right)^{-a}
=R^{-2a}\left(1-\frac{2a\eta_1}{R}+O\!\left(\frac{1+|\eta|^2}{R^2}\right)\right) \tag{5.5}$$
on $|\eta|\le R/2$, and the region $|\eta|>R/2$ is negligible after multiplication by the Schwartz function $\widehat\chi$ (by splitting and using rapid decay in $\eta+Re_1$). By Plancherel,
$$\|(1-\Delta)^{-a}\psi_R-R^{-2a}e^{iRx_1}\chi\|_2\le C\,R^{-2a-1}. \tag{5.6}$$
Unweighted, this gives $\|(1-\Delta)^{-a}\psi_R\|_2=R^{-2a}\|\chi\|_2(1+O(R^{-1}))$. Using $w_b\le1$ gives the upper bound for $N_{a,b}$. For the lower bound, on a fixed compact ball containing $\operatorname{supp}\chi$ the weight $w_b$ is bounded below, and the real part of the leading term is $R^{-2a}\chi(x)\cos(Rx_1)$, whose $L^2$ norm squared tends to $\frac12R^{-4a}\|\chi\|_2^2$ by the Riemann--Lebesgue lemma for the compactly supported amplitude $\chi$. The error in (5.6) is $O(R^{-2a-1})$, so the lower bound follows. This proves the first asymptotic for $\varphi_R=\operatorname{Re}\psi_R$.

Next compute
$$L_{12}\varphi_R
=(x_1\chi_{x_2}-x_2\chi_{x_1})\cos(Rx_1)+R\,x_2\chi\sin(Rx_1). \tag{5.7}$$
Both coefficient functions $\chi_0=x_1\chi_{x_2}-x_2\chi_{x_1}$ and $\chi_1=x_2\chi$ are real, smooth, compactly supported, and $\chi_1$ does not vanish identically because $\chi$ is supported in $x_2>0$. Applying the same asymptotic to the real/imaginary parts of $\chi_0e^{iRx_1}$ and $\chi_1e^{iRx_1}$ gives a main term of size $R\cdot R^{-2a}=R^{1-2a}$ from the second term and error $O(R^{-2a})$. Hence $N_{a,b}(L_{12}\varphi_R)\asymp R^{1-2a}$. $\square$

### Theorem 5.2 (unbounded generator on $N_{a,b}$-balls)

For every $a,b>0$, the linear operator $L_{12}$ is unbounded on the weighted space defined by $N_{a,b}$. More precisely, put
$$\widetilde\varphi_R:=\frac{\varphi_R}{N_{a,b}(\varphi_R)}.$$
Then
$$N_{a,b}(\widetilde\varphi_R)=1,\qquad
N_{a,b}(L_{12}\widetilde\varphi_R)\asymp R\longrightarrow\infty. \tag{5.8}$$

#### Proof

Immediate from Lemma 5.1. $\square$

### Interpretation and caveat

Theorem 5.2 says the $N_{a,b}$-ball is not invariant under the infinitesimal rotation generator acting on **field distributions**. No estimate of the form $N_{a,b}(L_{12}\varphi)\le C N_{a,b}(\varphi)$ can hold, and therefore one cannot control a would-be anisotropic quadratic counterterm or stress-tensor generator acting on fields by the same norm alone.

This does **not** say that fixed Schwartz test functions are uncontrolled by (0.1). For fixed $f\in\mathcal S(\mathbb R^3)$, $L_{12}f$ is again Schwartz and
$$|\varphi(L_{12}f)|\le \|w_b^{-1}(1-\Delta)^aL_{12}f\|_2\,N_{a,b}(\varphi)<\infty.$$
Thus each fixed rotation derivative of each limiting Schwinger function is finite and the map $R\mapsto\int\varphi(f\circ R)\,d\nu$ is smooth. The failure is uniformity in the same $N_{a,b}$ order when the generator acts on fields/counterterms; and smooth $B_3$-invariant nonradial functions (e.g. $h_4$ itself) show that derivative control alone does not force constancy in the rotation angle. The non-$O(3)$ bounded $\sin$-pushforward measures of the prior volume give analytic probabilistic examples.

---

## 6. What is and is not closed about cluster (A)

Combining the present results with the prior repository:

**Proved exact reductions.**

- Every DGR accumulation point is either $O(3)$-invariant or has exact orthogonal symmetry $B_3$ (Theorem 1.1). Invariance under any one $g\notin B_3$ suffices.
- Anisotropic $B_3$-invariant harmonic channels exist in every even degree $\ge4$ (Theorem 2.1); degree $4$ is only the first.
- No finite collection of low-momentum Schwinger functions/moments can determine isotropy among reflection-positive $B_3$-invariant measures (Theorem 3.1), although within the DGR quartic-tail class the full moment sequence determines the measure (prior Lemma 3.1 of `smy4920nh/m3`).
- For the natural product-exponential reflection-positive family, fourth-order isotropy fails with a fixed sign for every exchangeable mixture (Theorem 4.1).
- The DGR weighted Sobolev norm cannot control the rotation generator on fields (Theorem 5.2).

**What would still prove $O(3)$ for the actual DGR accumulation points.** At least one of the following genuinely new inputs is required:

1. invariance of the DGR limit under one rotation $g\notin B_3$ (equivalently orientational universality for rotated cubic lattices in the sense of prior Proposition 3.4);
2. a uniform estimate showing the renormalized coefficients of all anisotropic harmonic operators/cumulants vanish as $\varepsilon\to0$ (not merely tree-level $O(\varepsilon^2)$ irrelevance);
3. a rotation-covariant continuum construction with a unique invariant measure (e.g. a fractional analogue of the high-temperature uniqueness result for local $\Phi^4_3$).

**What is not proved.** We do not prove that any DGR accumulation point is $O(3)$-invariant, nor that the lattice anisotropic degree-$4$ coupling vanishes, nor uniqueness of accumulation points. The counterexamples in Theorem 3.1 fail the quartic exponential tail; the product-mixture Gaussian measures of Theorem 4.1 also fail that tail (though their bounded $\sin$ pushforwards satisfy it and are non-$O(3)$ by Corollary 4.2, as already the fixed-$m$ case). No contradiction with moment determinacy or with DGR's theorem is implied.

---

## 7. Deterministic verification

`verify.py` is self-contained (SymPy and NumPy) and writes `verify_output.txt`. It checks:

1. **B$_3$ group data:** order $48$, rotation subgroup order $24$, containment of $-I$, exact decomposition $B_3=O\cup(-I)O$, and that a $45^\circ$ rotation about the $z$-axis is outside $B_3$.
2. **Invariant ring/harmonic ladder:** exact Hilbert coefficients from $(1-t^2)^{-1}(1-t^4)^{-1}(1-t^6)^{-1}$, harmonic dimensions $h_{2n}$, strict positivity for every tested even degree $\ge4$; symbolic Laplacian checks $\Delta H_4=\Delta H_6=0$, identity $H_4=-h_4/2$, and anisotropy evaluations (2.8)--(2.9).
3. **Product-exponential mixtures:** symbolic small-momentum expansion through degree $4$, exact coefficients $A_j,B_{jk}$, the decomposition $d=A-B/2$, and the exact rational exchangeable example $m$ uniform over permutations of $(1,2,3)$ with $A=1393/2916$, $B=14/81$, $d=1141/2916>0$.
4. **Finite-torus witness:** $N=6$, $s=4/5$, $m^2=1$, $L(k)>2.5$, $\delta=10^{-8}$; checks $C_\pm>0$, all bond-reflection OS block minima positive, $D=0$ on all low modes, exact equal-norm identity and exact $h_4$ ratio $-27/13$, and nonzero unequal high-mode fourth-cumulant symbols.
5. **Mixture cumulant generating function:** symbolic verification $\kappa_4=3\delta^2D^2$, $\kappa_6=0$, $\kappa_8=-210\delta^4D^4$.
6. **Weighted Sobolev generator:** symbolic expansion of the Bessel multiplier to order $R^{-2a-1}$, and symbolic identity (5.7).

The saved output ends with `ALL CHECKS PASSED`. All floating-point eigenvalues quoted in (3.10) are from the same deterministic script and have a comfortable margin above zero.

---

## 8. Novelty, primary sources, and limitations

**Relative to the repository.** The prior `smy4920nh/m3` volume already established the exact $B_3$ symmetry, the finite-torus $N=4$ Gaussian mixture with isotropic two-point function and anisotropic four-point function, the fixed product-Gaussian and $\sin$-pushforward counterexamples, moment determinacy, and the degree-$4$ invariant dimensions. The new content here is: maximality of $B_3$ among closed subgroups of $O(3)$ and the one-extra-element strengthening; the all-degree harmonic ladder and explicit $H_6$; the arbitrary finite-low-mode invisibility construction with the verified $N=6$ high-shell witness; the fixed-sign Cauchy inequality for all product-exponential mixtures; and the explicit functional-analytic failure of same-order generator control in the DGR weighted norm.

**Primary-source checks.** The DGR construction and its proved properties are from P. Duch, M. Gubinelli, P. Rinaldi, *Parabolic stochastic quantisation of the fractional $\Phi^4_3$ model in the full subcritical regime*, arXiv:2303.18112, J. Eur. Math. Soc. (2026), DOI 10.4171/JEMS/1816; its published abstract/version states translation invariance, reflection positivity and quartic exponential tails, and does not claim rotation invariance or clustering. We do not claim novelty for DGR's measure or its listed properties. The finite-cycle reflection positivity is from `smy45encj/m1` (with prior literature Gubinelli--Hofmanová); the Gaussian fractional RP threshold is from `smy45encj/m8`. The group classification of closed subgroups of $SO(3)$ and the Hilbert-series computation for signed permutations are standard mathematics. A primary-source web check on 26 December 2026 found no paper claiming $O(3)$ invariance, uniqueness or clustering for the fractional $\Phi^4_3$ lattice construction; the claims of novelty above are relative to that literature and the repository.

**Limitations.** Theorem 3.1 is finite-dimensional and its measure is not in the DGR quartic-tail class; it is a sharp obstruction to finite-jet/low-mode arguments, not a counterexample to DGR's theorem. Theorem 4.1 concerns Gaussian covariances (and their bounded pushforwards); it does not classify all reflection-positive non-product covariances (the prior finite-torus perturbation with the opposite sign is not a product-exponential mixture and has no such continuum product-covariance interpretation). Theorem 5.2 gives unboundedness of the generator in the weighted field norm, not a failure of dual control on fixed smooth test functions, as stated in the caveat. The actual $O(3)$ invariance of DGR accumulation points remains open.

---

### References

[DGR] P. Duch, M. Gubinelli, P. Rinaldi, *Parabolic stochastic quantisation of the fractional $\Phi^4_3$ model in the full subcritical regime*, arXiv:2303.18112, J. Eur. Math. Soc. (2026), DOI:10.4171/JEMS/1816.

[Prior1] Swarm `smy45encj` synthesis and archives, `results/fractional_qft_string_findings/README.md`, especially `swarm_smy45encj_m1` and `m8`.

[Prior2] Swarm `smy4920nh` synthesis and archives, `results/fractional_interacting_qft_findings/README.md`, especially `swarm_smy4920nh_m3`, `m4`, `m7`, `m8`.
