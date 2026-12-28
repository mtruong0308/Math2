# Perturbative RG irrelevance of cubic anisotropy in fractional $\Phi^4_3$

**Member:** `m8` (direction `d6`, swarm `smy4nezdq`)  
**Date:** 26 December 2026  
**Deliverables:** this report, `verify.py`, `verify_output.txt` (all symbolic, rational and numerical claims below are checked deterministically there).

---

## Abstract

This report attacks the rotation-invariance problem for the DGR fractional $\Phi^4_3$ lattice measures from the perturbative renormalization-group (RG) side. The question addressed is whether the cubic ($B_3$-) invariant anisotropy visible at finite lattice spacing is **relevant**, which would obstruct $O(3)$ invariance without fine-tuning, or **irrelevant**, so that the RG flows toward $O(3)$-invariance in the continuum limit. No nonperturbative proof of $O(3)$ invariance is claimed.

1. **Exact scaling/invariant classification (Theorem 1.2 and Proposition 1.4).** For $d=3$ and $3/4<s\le1$, the free fractional scaling has $[\varphi]=(3-2s)/2$. Every even $B_3$-invariant local operator with scaling dimension $\le3$ (relevant or marginal) is automatically $O(3)$-invariant: the only such operators are $\varphi^2$, $\varphi^4$ (and, at the endpoint $s=1$, $\varphi^6$), the isotropic kinetic term $(- \Delta)^s$, and at $s=1$ also $(\partial\varphi)^2$. Every non-total-derivative ($E\ge2$) anisotropic local operator is strictly irrelevant, with scaling dimension $\Delta\ge7-2s\ge5$ and RG weight at most $2s-4\le-2$; formal $E=0$ total-derivative/vacuum monomials with $M\ge4$ have $\Delta\ge4$ and weight at most $-1$, and do not affect the measure. For the actual DGR lattice symbol, the leading anisotropic term is not a local degree-$4$ polynomial but the nonlocal fractional symbol $|p|^{2s+2}h_4(\hat p)$; its coefficient has engineering dimension $-2$ and RG weight exactly $-2$ (sharper than the weight $2s-4$ of the local operator $\sum_i\partial_i^4$). Quartic derivative anisotropy first appears at degree $4$ and has weight $4s-7\le-3$.

2. **Exact one-loop renormalization (Lemmas 2.1–2.2, Theorems 2.3–2.4).** In the canonical normalization $\int[\frac12\varphi(|p|^{2s}+m^2)\varphi+\frac{u}{4!}\varphi^4]$, the one-loop self-energy is momentum-independent, $\Sigma(p)=\frac u2 C(0)$, for any propagator. Hence **no quadratic anisotropic operator (local or nonlocal) is generated at one loop**; only the mass counterterm is renormalized. The one-loop bubble is $I(q)=c(s)|q|^{3-4s}$ with the exact Gamma-function constant
   $$c(s)=\frac{\Gamma(\frac32-s)^2\,\Gamma(2s-\frac32)}{(4\pi)^{3/2}\,\Gamma(s)^2\,\Gamma(3-2s)},\qquad c(1)=\frac18,\qquad c(s)\sim\frac{1}{2\pi^2(4s-3)}\quad(s\downarrow\tfrac34).$$
   The one-loop quartic beta function is $\beta_\tau(g)=\delta g-C g^2$, $\delta=4s-3$, $C=\frac32\delta c(s)$, with infrared-stable Wilson–Fisher fixed point $g_*=2/(3c(s))$. At the fixed point the linearized RG matrix on $(g,h_{\rm lat},k_{Q_4})$ is triangular with exact eigenvalues
   $$\lambda_g=-\delta,\qquad \lambda_{h_{\rm lat}}=-2,\qquad \lambda_{k_{Q_4}}=-(7-4s)\le-3,$$
   independent of the off-diagonal mixing coefficient. A local quadratic $h_4(p)$ operator, if present, has eigenvalue $-(4-2s)\le-2$. Thus every anisotropic direction is linearly irrelevant at one loop.

3. **Exact finite-dimensional truncated RG witness (Proposition 2.5).** The truncated flow
   $$\dot g=\delta g-Cg^2,\qquad \dot h=-2h,\qquad \dot k=-(7-4s)k+Bgh$$
   has the explicit solution $g(\tau)\to g_*$, $h(\tau)=h_0e^{-2\tau}$, $k(\tau)\to0$ for every $g_0,h_0,k_0$ with $g_0>0$. This is an exact finite-dimensional ODE statement, not a QFT theorem.

4. **Precise obstruction/caveat: marginal nonlocal anisotropic symbols (Section 3).** $B_3$ symmetry and positivity alone allow anisotropic kinetic symbols of *any* homogeneity $\rho>0$: $K_{\rho,\alpha}(p)=|p|^\rho(1+\alpha h_4(\hat p))$ is positive for $|\alpha|<5/2$, $B_3$-invariant, not $O(3)$-invariant, and has RG weight $2s-\rho$ (relevant for $\rho<2s$, marginal at $\rho=2s$). The exact DGR lattice symbol expansion has isotropic leading term $|p|^{2s}$ and first anisotropic term $O(\epsilon^2)|p|^{2s+2}h_4$, so it contains **no** marginal anisotropic term at tree level, and the one-loop tadpole does not generate one. Whether such terms are generated at higher loops, and whether the irrelevant couplings converge uniformly, remains open. This isolates exactly what a perturbative RG argument can and cannot establish.

---

## 0. Setting, notation, and relation to prior results

### 0.1 The DGR lattice family

Let $d=3$, $\epsilon\in2^{-\mathbb N_0}$, $M\in\mathbb N_+$, and $s\in(3/4,1]$. The DGR lattice measure on $\mathbb T^3_{\epsilon,M}=(\epsilon\mathbb Z)^3/(M\mathbb Z)^3$ is
$$\nu_{\epsilon,M}(d\varphi)=\frac{e^{-S_{\epsilon,M}(\varphi)}}{Z_{\epsilon,M}}\prod_x d\varphi(x),$$
$$S_{\epsilon,M}(\varphi)=2\epsilon^3\sum_x\Big[\frac12\varphi(x)(-\Delta_\epsilon)^s\varphi(x)+\frac{m^2}{2}\varphi(x)^2+\frac{\lambda}{4}\varphi(x)^4-\frac{r_{\epsilon,M}}2\varphi(x)^2\Big],$$
with $m>0$, $\lambda>0$, $r_{\epsilon,M}\in\mathbb R$ (DGR's choice makes the family tight on $\mathcal S'(\mathbb R^3)$; DGR, arXiv:2303.18112v5). The lattice Laplacian has symbol
$$q_\epsilon(k)^2=\frac{2}{\epsilon^2}\sum_{i=1}^3(1-\cos\epsilon k_i)=\sum_i k_i^2-\frac{\epsilon^2}{12}\sum_i k_i^4+O(\epsilon^4|k|^6). \tag{0.1}$$
We write $A=(-\Delta_\epsilon)^s+m^2$ in the quadratic part. Set
$$S^{\rm norm}:=\frac12 S_{\rm DGR}=\epsilon^3\sum_x\Big[\frac12\varphi A\varphi+\frac{\lambda}{4}\varphi^4-\frac{r_{\epsilon,M}}2\varphi^2\Big]. \tag{0.2}$$
The DGR measure is $Z^{-1}e^{-2S^{\rm norm}}$. Thus, in the canonical continuum notation
$$S_{\rm can}=\int d^3x\Big[\frac12\varphi K\varphi+\frac{u}{4!}\varphi^4\Big],\qquad C=K^{-1}, \tag{0.3}$$
the DGR measure corresponds to $u=12\lambda$ and Gaussian covariance $C_{\rm DGR}=\frac12 C_\epsilon$, where $C_\epsilon$ is the covariance of $S^{\rm norm}$; this reproduces $C_{\rm DGR}(x,x)=G_\epsilon(0)/2$ of prior members `smy4920nh/m6,m8`. We use this only as a check in §2.2; the RG calculation is done in the canonical normalization (0.3), where $u$ has its standard mass dimension.

### 0.2 Prior repository results used, not reproved

- **DGR theorem and its OS consequences:** the DGR measures are tight for a suitable $r_{\epsilon,M}$; accumulation points are non-Gaussian, translation and $B_3$-invariant, reflection positive in every coordinate hyperplane, and satisfy the weighted quartic exponential bound. The only missing OS inputs are continuous $O(3)$ rotation invariance and clustering (`smy4920nh/m3,m7`; synthesis).
- **Lattice symbol and free Gaussian orientational universality:** the exact expansion (0.1), the anisotropic harmonic $h_4(\hat p)=\sum_i\hat p_i^4-\frac35$, the angular norm $\int_{S^2}h_4^2\,d\Omega=64\pi/525$, and the fact that the free Gaussian covariance anisotropy is $O(\epsilon^2)$ and vanishes in the continuum limit are proved in `smy4920nh/m3` (Propositions 1.4, 1.5 and (1.9)). In particular, any $O(3)$ failure must be generated by the interaction/renormalization or by failure of convergence of the lattice family, not by the free Gaussian kinetic term alone.
- **Power counting and counterterm normalization:** the superficial degree $D=d-\frac{d-2s}{2}E-(4s-d)V$; the fact that in $d=3$, $s\in(3/4,1]$ only mass and vacuum counterterms diverge and there is no UV wavefunction or coupling renormalization; the one-loop mass counterterm $r_{\epsilon,M}\sim\frac{3\lambda}{2}A_{3,s}\epsilon^{2s-3}$; and $r=3\lambda C_{\rm DGR}$ are in `smy4920nh/m6,m8`. Our calculation is consistent with these and adds the finite one-loop four-point/anisotropic RG data that power counting alone does not provide.
- **The precise gap:** `smy4920nh/m3` §3.5 identified the lack of uniform control on rotation generators and on the degree-$4$ anisotropic operator/counterterm; concurrent direction `d1` (`m3` of the present swarm) proves that the DGR weighted Sobolev norm does not control rotation generators (`d1` finding f3). The present report supplies the RG/scaling side of this gap but does not close it.

### 0.3 Scaling convention

In momentum units ($[m]=1$), the free fractional kinetic term assigns
$$[\varphi]=\frac{d-2s}{2}=\frac{3-2s}{2}\quad(d=3), \tag{0.4}$$
so that $\int\varphi(-\Delta)^s\varphi$ has coefficient dimension $0$. A local operator with $E$ fields and $M$ ordinary derivatives has scaling dimension
$$\Delta(E,M)=E\,\frac{3-2s}{2}+M. \tag{0.5}$$
If such an operator $\mathcal O$ is added to the Euclidean action as $\int c\,\mathcal O\,d^3x$, then $c$ has mass dimension
$$w:=d-\Delta(E,M)=3-\Delta(E,M). \tag{0.6}$$
Under the infrared RG flow $\tau=\ln(\Lambda/\mu)$ (lowering the momentum scale $\mu$ from a UV cutoff $\Lambda$), a dimensionless coupling $g=c\,\mu^{-w}$ with $c$ not running satisfies $dg/d\tau=wg$ at tree level. Thus $w>0$ is relevant (grows in the IR), $w=0$ marginal, and $w<0$ irrelevant (decays in the IR). A nonlocal quadratic symbol homogeneous of degree $\rho$ (i.e. $K(p)=c\,|p|^\rho\times$ angular function) has quadratic action term of dimension $(3-2s)+\rho$, so $w=3-\big(3-2s+\rho\big)=2s-\rho$.

---

## 1. Exact scaling and invariant-theory classification

### 1.1 Degree-$\le2$ invariants of $B_3$ are $O(3)$-invariants

Let $B_3\subset O(3)$ be the hyperoctahedral group of order $48$ of signed permutation matrices, the full orthogonal symmetry group of the cubic lattice.

**Lemma 1.1.** Let $p_1,\dots,p_n\in\mathbb R^3$ be momentum variables, with the diagonal action of $B_3$ on coordinates. Every $B_3$-invariant polynomial in $p_1,\dots,p_n$ of total degree $\le2$ is $O(3)$-invariant; explicitly it is a polynomial of degree $\le1$ in the Gram products $p_a\cdot p_b$.

*Proof.* A degree-$1$ invariant linear form $\sum_{a,i}\alpha_{a,i}p_{a,i}$ must vanish because for each coordinate $i$ the sign change $p_{a,i}\mapsto-p_{a,i}$ (all $a$ simultaneously) is in $B_3$. A degree-$2$ invariant can be written
$$Q=\sum_{a\le b}\sum_{i,j=1}^3 c^{ab}_{ij}\,p_{a,i}p_{b,j}.$$
Invariance under the sign flip of coordinate $i$ alone forces $c^{ab}_{ij}=0$ for $i\ne j$ (the terms with $i\ne j$ change sign and no other monomial has the same multidegree). Invariance under permutations of coordinates then forces $c^{ab}_{ii}=c^{ab}$ independent of $i$. Therefore
$$Q=\sum_{a\le b}c^{ab}\sum_{i=1}^3p_{a,i}p_{b,i}=\sum_{a\le b}c^{ab}\,p_a\cdot p_b,$$
which is $O(3)$-invariant. $\square$

The case of a quadratic kernel in one momentum $p$ (with the other momentum $-p$) is the $n=1$ case: the only $B_3$-invariant quadratic symbol is $c|p|^2$. The first anisotropic $B_3$-invariant polynomial in one momentum is the degree-$4$ harmonic $h_4(p)=\sum_i p_i^4-\frac35|p|^4$, in agreement with the invariant-ring count $1$ at degree $4$ in the $2$-point sector of `smy4920nh/m3`.

### 1.2 All relevant and marginal local even operators are $O(3)$-invariant

**Theorem 1.2 (scaling/invariant classification).** Let $d=3$ and $3/4<s\le1$. Consider even local operators built from $\varphi$ and finitely many ordinary derivatives, invariant under $B_3$ and under the field parity $\varphi\mapsto-\varphi$. Then:

1. Every anisotropic such operator with $E\ge2$ (i.e. a non-total-derivative operator affecting the action; total derivatives and vacuum terms are modded out) has scaling dimension $\Delta\ge7-2s\ge5$ and RG weight
   $$w=3-\Delta\le2s-4\le-2.$$
   In particular, **every anisotropic local operator affecting the action is strictly irrelevant**. Formal $E=0$ total-derivative monomials with $M\ge4$ have $\Delta\ge4$ and $w=3-\Delta\le-1$; being total derivatives/vacuum terms, they do not affect the measure.
2. Every such operator with $\Delta\le3$ (i.e. relevant or marginal, $w\ge0$) is $O(3)$-invariant. The complete list (up to total derivatives and operators vanishing by the free equations of motion in the massive theory) is:
   - $E=0$: the identity (vacuum energy);
   - $E=2$: $\varphi^2$ ($\Delta=3-2s$, $w=2s>0$); and at $s=1$ also the local kinetic term $(\partial\varphi)^2$ ($\Delta=3$, $w=0$);
   - $E=4$: $\varphi^4$ ($\Delta=6-4s$, $w=4s-3>0$ for $s>3/4$; marginal at $s=3/4$);
   - $E=6$: $\varphi^6$ only at the endpoint $s=1$ ($\Delta=3$, $w=0$); for $s<1$ it has $\Delta=9-6s>3$.
   In addition, the nonlocal fractional kinetic operator with symbol $|p|^{2s}$ is scalar and $O(3)$-invariant, with $\Delta=3$, $w=0$.

*Proof.* Write a local monomial as $\varphi^E$ times a momentum polynomial of total degree $M$ (symmetrized over the $E$ external momenta). Its scaling dimension is (0.5). By Lemma 1.1, a $B_3$-invariant polynomial of degree $M\le2$ is $O(3)$-invariant, and $B_3$ contains $-I$, so $B_3$-invariant homogeneous polynomials of odd degree vanish. Thus every anisotropic invariant has $M\ge4$.

If $E=2$ and $M\ge4$, then $\Delta=2\cdot\frac{3-2s}{2}+M\ge3-2s+4=7-2s\ge5$. If $E\ge4$ (and even) and $M\ge4$, then $\Delta\ge4\cdot\frac{3-2s}{2}+4=10-4s\ge6$. Thus every anisotropic operator with $E\ge2$ has $\Delta\ge7-2s$ and $w\le2s-4\le-2$. The formal case $E=0$ with $M\ge4$ consists of total derivatives/vacuum monomials; it has $\Delta=M\ge4$ and $w=3-\Delta\le-1$, still strictly irrelevant, and does not affect the measure. This proves (1).

For (2), the same argument shows that a relevant/marginal operator must have $M\le2$ (if $M\ge4$ it is already strictly irrelevant for any $E\ge0$; for $E=0$ total derivatives do not count), and $M$ even. We list the possibilities. For $E=2$: $M=0$ gives $\varphi^2$, $\Delta=3-2s<3$; $M=2$ gives the unique $O(3)$-invariant $(\partial\varphi)^2$ with $\Delta=5-2s$, which is $>3$ for $s<1$ and $=3$ at $s=1$. For $E=4$: $M=0$ gives $\varphi^4$, $\Delta=6-4s<3$ for $s>3/4$; $M=2$ is $B_3$-invariant/O(3)-invariant by Lemma 1.1 and has $\Delta=8-4s\ge4>3$. For $E=6$: $M=0$ gives $\varphi^6$, $\Delta=9-6s$, which is $=3$ at $s=1$ and $>3$ for $s<1$; $M\ge2$ gives $\Delta\ge11-6s>3$ for $s\le1$. For $E\ge8$: $\Delta\ge E(3-2s)/2\ge8\cdot\frac12=4>3$ (using $s\le1$), and adding derivatives only increases it. All listed relevant/marginal operators are scalar functions of $|p|^2$ and $\varphi^2$, hence $O(3)$-invariant. $\square$

At the boundary $s=3/4$ the quartic coupling is marginal ($w=0$), and at $s=1$ the endpoint has the additional marginal isotropic operators $(\partial\varphi)^2$ and $\varphi^6$; neither is anisotropic, and the DGR action does not include $\varphi^6$ at tree level. The theorem is about local polynomial operators; the fractional/nonlocal class requires the separate discussion of §1.3 and §3.

### 1.3 The actual lattice anisotropy: weight exactly $-2$, and quartic anisotropy weight $\le-3$

The DGR lattice symbol is not a polynomial; expanding (0.1) gives
$$q_\epsilon(k)^2=|k|^2-\frac{\epsilon^2}{12}\sum_i k_i^4+O(\epsilon^4|k|^6),\qquad |k|^2:=\sum_i k_i^2,$$
and hence, for fixed physical $k$ and $\epsilon\to0$ (with $|k|>0$ fixed),
$$q_\epsilon(k)^{2s}=|k|^{2s}-\frac{s\epsilon^2}{12}|k|^{2s+2}\Big(\frac35+h_4(\hat k)\Big)+O(\epsilon^4|k|^{2s+4}). \tag{1.1}$$
Equivalently, restored to the form in `smy4920nh/m3` (1.2),
$$q_\epsilon(k)^{2s}=|k|^{2s}-\frac{s\epsilon^2}{12}|k|^{2s-2}\sum_i k_i^4+O(\epsilon^4|k|^{2s+2}),\qquad \sum_i k_i^4=|k|^4\Big(\frac35+h_4(\hat k)\Big). \tag{1.1'}$$
The anisotropic term is therefore the nonlocal homogeneous symbol
$$P_h(p):=|p|^{2s+2}h_4(\hat p), \tag{1.2}$$
not the local polynomial $\sum_i p_i^4$. (At $s=1$ they coincide up to the isotropic part; for $s<1$ they have different homogeneity.)

**Proposition 1.4 (DGR lattice anisotropic class).** Let $3/4<s\le1$ and consider the parity- and $B_3$-invariant anisotropic operators generated by the small-$\epsilon$ expansion of the DGR lattice action together with local quartic derivatives.

1. The leading quadratic anisotropic operator $P_h$ has homogeneity $\rho=2s+2$ and $E=2$, hence scaling dimension $\Delta=2\cdot\frac{3-2s}{2}+(2s+2)=5$ and RG weight
   $$w=3-5=-2.$$
   This is independent of $s$. The $n$-th anisotropic term in the analytic expansion of $q_\epsilon(k)^{2s}$ has the form $\epsilon^{2n}|p|^{2s+2n}$ times a $B_3$-invariant angular polynomial; its coefficient has weight $-2n$.
2. A local quartic operator with $4$ derivatives and $E=4$ has $\Delta=4\cdot\frac{3-2s}{2}+4=10-4s$ and weight
   $$w=3-(10-4s)=4s-7\le-3\qquad(3/4<s\le1).$$
   Higher quartic derivative anisotropies have even lower weight.
3. Consequently, for the DGR lattice class no anisotropic operator of weight $\ge0$ exists. The **leading** anisotropic direction has weight exactly $-2$, while the local polynomial $\sum_i\partial_i^4$ discussed in `smy4920nh/m3` §3.5 has weight $2s-4\le-2$ (equal at $s=1$, more negative for $s<1$). Both are irrelevant; the actual lattice anisotropy is the less irrelevant one.

*Proof.* Item 1 follows from (1.1) and the homogeneous-symbol weight formula $w=2s-\rho$ of §0.3. Item 2 follows from (0.5); the first anisotropic $B_3$ invariant quartic structure requires momentum degree $4$ by Lemma 1.1 (the quartic kernel at degree $4$ includes the $B_3$-invariant anisotropic invariant $Q_4(p_1,\dots,p_4)=\sum_a h_4(p_a)$ of `smy4920nh/m3` (3.6)). Item 3 is immediate. $\square$

**Remark 1.5 (consistency with the free Gaussian rate).** Proposition 1.4 explains why the free covariance anisotropy in `smy4920nh/m3` (1.9) is $O(\epsilon^2)$: the coefficient of $P_h$ in (1.1) is $-\frac{s}{12}\epsilon^2$, so at fixed physical momentum $p$ the correction is literally $\epsilon^2|p|^{2s+2}h_4(\hat p)$, which is $O(\epsilon^2)$ as stated there. Equivalently, the dimensionless coefficient at a physical scale $\mu$ flows as $\mu^2/\Lambda^2\sim\epsilon^2$ under the RG weight $-2$. The local $\sum_i\partial_i^4$ operator, if one had added it directly, would have weight $2s-4\le-2$ and would be even more suppressed for $s<1$; the actual DGR symbol is the least irrelevant case.

---

## 2. Exact one-loop renormalization and RG eigenvalues

Throughout this section we work in the canonical continuum normalization (0.3) with real scalar field, massive propagator $C(p)=(|p|^{2s}+m^2)^{-1}$, and interaction $S_{\rm int}=\frac{u}{4!}\int\varphi^4$ (for the DGR family $u=12\lambda$ at the lattice cutoff; see §2.2). The statements are one-loop perturbative calculations; the only nonperturbative statements are the scaling/invariant classification of §1 and the finite-dimensional ODE of §2.5.

### 2.1 The one-loop two-point function is momentum-independent

**Lemma 2.1 (tadpole).** In the canonical normalization, the connected two-point function at order $u$ is, for any translation-invariant propagator $C$ (isotropic or lattice),
$$G(p)=C(p)-\frac{u}{2}C(0)\,C(p)^2+O(u^2)=\frac{1}{K(p)+\frac{u}{2}C(0)}+O(u^2). \tag{2.1}$$
The one-loop self-energy $\Sigma(p)=\frac u2C(0)$ is independent of the external momentum $p$. Consequently, at one loop no quadratic operator of positive homogeneity (in particular no anisotropic $h_4(p)$ or $|p|^{2s}h_4(\hat p)$ or $|p|^{2s+2}h_4(\hat p)$) is generated or renormalized; only a momentum-independent mass shift is produced.

*Proof.* Expand $e^{-\frac{u}{4!}\int\varphi^4}$ to first order. There are $4\cdot3=12$ Wick contractions of the two external fields with the four fields at the vertex; the remaining two vertex fields contract to $C(0)$. The coefficient is $-\frac{u}{4!}\cdot12=-\frac u2$, multiplying $C(p)^2C(0)$ in Fourier space. $\square$

**DGR normalization check.** For the DGR measure $u=12\lambda$ and $C=C_{\rm DGR}=G_\epsilon(0)/2$ at the cutoff, (2.1) gives $\delta K=\frac{u}{2}C_{\rm DGR}(0)=6\lambda\cdot \frac{G_\epsilon(0)}2=3\lambda G_\epsilon(0)$. Since the DGR quadratic kernel is $K_{\rm DGR}=2A$ and $A=(-\Delta_\epsilon)^s+m^2-r$, the induced shift in $A$ is $\delta A=\delta K/2=\frac32\lambda G_\epsilon(0)=3\lambda C_{\rm DGR}$. Cancelling it requires $r=3\lambda C_{\rm DGR}$, exactly the formula of `smy4920nh/m6,m8`. (The test is recorded in `verify.py` §9.)

### 2.2 The one-loop bubble and its exact constant

**Lemma 2.2 (one-loop four-point function).** In the canonical normalization, the one-loop 1PI four-point function is
$$\Gamma^{(4)}(p_1,p_2,p_3,p_4)=-u+\frac{u^2}{2}\Big[I(p_1+p_2)+I(p_1+p_3)+I(p_1+p_4)\Big]+O(u^3), \tag{2.2}$$
where
$$I(q)=\int_{\mathbb R^3}\frac{d^3p}{(2\pi)^3}\,\frac{1}{(|p|^{2s}+m^2)(|p+q|^{2s}+m^2)}. \tag{2.3}$$
The coefficient $1/2$ per channel comes from the bubble symmetry factor and the three pairings of four external legs into two pairs (an exact Wick count gives $1728$ contractions divided by $2!\,(4!)^2=1152$, i.e. $3/2$ total at zero momentum; see `verify.py` §4).

For $m=0$ and $q\ne0$, the integral converges precisely when $3/4<s<3/2$ and equals
$$I(q)=c(s)\,|q|^{3-4s},\qquad
c(s)=\frac{\Gamma(\frac32-s)^2\,\Gamma(2s-\frac32)}{(4\pi)^{3/2}\,\Gamma(s)^2\,\Gamma(3-2s)}>0. \tag{2.4}$$
In particular, for the DGR window $3/4<s\le1$:
$$c(1)=\frac18,\qquad c(s)\sim\frac{1}{2\pi^2(4s-3)}\quad(s\downarrow\tfrac34). \tag{2.5}$$

*Proof.* The combinatorial count is the standard one-loop $\varphi^4$ bubble. Formula (2.4) follows from the Feynman-parameter identity
$$\int\frac{d^dp}{(2\pi)^d}\frac{1}{|p|^{2a}|p+q|^{2b}}
=(4\pi)^{-d/2}\frac{\Gamma(\frac d2-a)\Gamma(\frac d2-b)\Gamma(a+b-\frac d2)}{\Gamma(a)\Gamma(b)\Gamma(d-a-b)}\,|q|^{d-2a-2b},$$
valid for $a,b>0$, $a+b>d/2$, $a+b<d$, $a,b<d/2$; at $d=3$, $a=b=s$ these conditions are $2s>3/2$ and $s<3/2$, giving (2.4). The special value $c(1)=1/8$ is the classical $3$d bubble $I(q)=1/(8|q|)$. Near $s=3/4$, $\Gamma(2s-3/2)=\Gamma((4s-3)/2)\sim 2/(4s-3)$ and the remaining factors at $s=3/4$ equal $(4\pi)^{-3/2}\Gamma(3/4)^2/[\Gamma(3/4)^2\Gamma(3/2)]=1/(4\pi^2)$, giving (2.5). $\square$

**Primary-source cross-check.** In general dimension the same formula gives, as $d\uparrow4s$ (write $d=4s-\eta$),
$$c_{d,s}\sim\frac{2(4\pi)^{-2s}}{\Gamma(2s)\,\eta}. \tag{2.6}$$
For $s=1$ this is $c_{4-\eta,1}\sim1/(8\pi^2\eta)$, and $C=\frac32\eta c\to3/(16\pi^2)$, so the beta function below becomes $\beta(g)=-\eta g+\frac{3}{16\pi^2}g^2$, the standard one-loop $4-\eta$ $\varphi^4$ flow with fixed point $g_*=16\pi^2\eta/3$. The upper critical dimension $d_c=4s$ agrees with the long-range $O(n)$ model of Slade, arXiv:1611.06169 (interaction $r^{-(d+\alpha)}$ with $\alpha=2s$, $d_c=2\alpha=4s$), where the one-loop exponents were proved rigorously near $d_c$. Our calculation is the $d=3$ specialization needed here; the exact constant (2.4) is checked symbolically and numerically in `verify.py` §5.

### 2.3 One-loop beta function and Wilson–Fisher fixed point

Let $\delta:=4s-3>0$. The quartic coupling $u$ has mass dimension $\delta$ by (0.6), so define the dimensionless coupling at scale $\mu$ by
$$g(\mu):=u(\mu)\,\mu^{-\delta}. \tag{2.7}$$
Using (2.2) with external momentum of order $\mu$ in the massless off-shell scheme, $u(\mu)=u_0-\frac32c(s)u_0^2\mu^{-\delta}+O(u_0^3)$ (since $I(\mu)=c\,\mu^{-\delta}$). Differentiating with respect to $\ln\mu$ gives
$$\frac{dg}{d\ln\mu}=-\delta g+\frac32 c(s)\delta\,g^2+O(g^3). \tag{2.8}$$
Equivalently, with the infrared RG time $\tau=\ln(\Lambda/\mu)$ (so $d/d\tau=-d/d\ln\mu$), and $C:=C(s)=\frac32\delta\,c(s)$,
$$\frac{dg}{d\tau}=\delta g-C(s)\,g^2+O(g^3). \tag{2.9}$$
**Theorem 2.3 (one-loop beta function and fixed point).** The one-loop flow (2.8)–(2.9) has the nonzero fixed point and infrared stability
$$g_*=\frac{\delta}{C(s)}=\frac{2}{3c(s)},\qquad
\left.\frac{\partial}{\partial g}\big(\delta g-Cg^2\big)\right|_{g=g_*}=-\delta<0. \tag{2.10}$$
Near $s\downarrow3/4$, $g_*\sim\frac{4\pi^2}{3}\delta\to0$ (perturbation theory is controlled there); at $s=1$, $g_*=16/3$ (the formal one-loop $3$d value, where the expansion is not controlled quantitatively). For $s=1,g_*=16/3$ and the relevant mass operator has tree weight $2s=2$; we do not need its one-loop anomalous dimension for the anisotropy eigenvalues below.

### 2.4 Linearized RG eigenvalues of anisotropic operators

We now list the dimensionless anisotropic couplings and their one-loop flow. The engineering weights are from §1; the one-loop loop corrections are constrained by Lemma 2.1 (the tadpole is momentum-independent).

1. **Lattice quadratic anisotropy** $h_{\rm lat}$, coefficient of $\frac12\varphi P_h(-i\nabla)\varphi$ with $P_h$ of homogeneity $2s+2$ from (1.2). Its coefficient has weight $-2$; define dimensionless $h=h_{\rm phys}\mu^2$. At one loop the two-point self-energy is momentum-independent, so there is no correction to $h$:
   $$\frac{dh}{d\tau}=-2h+O(u^2h,u h^2). \tag{2.11}$$
2. **Local quadratic anisotropy** $h_{\rm loc}$, coefficient of $\frac12\int\varphi\,\big(\sum_i\partial_i^4-\frac35(-\Delta)^2\big)\varphi$. Its weight is $2s-4$; Lemma 2.1 again forbids a one-loop correction:
   $$\frac{dh_{\rm loc}}{d\tau}=-(4-2s)h_{\rm loc}+O(u^2h_{\rm loc}). \tag{2.12}$$
3. **Quartic derivative anisotropy** $k$, coefficient of a $B_3$-invariant anisotropic four-field operator of momentum degree $4$ (the $Q_4$ channel). Its weight is $4s-7$; the isotropic one-loop bubble is $O(3)$-invariant and therefore cannot generate $Q_4$, while the lattice propagator anisotropy can generate it linearly in $h$:
   $$\frac{dk}{d\tau}=-(7-4s)k+B\,g\,h+O(k^2,kh,g^2h^2), \tag{2.13}$$
   with $B$ a finite dimensionless coefficient (its explicit value is not needed for the eigenvalues).
4. **Marginal nonlocal quadratic anisotropy** $m$, coefficient of $|p|^{2s}h_4(\hat p)$. Its weight is $0$; it is absent from the DGR lattice symbol at tree level and not generated at one loop by Lemma 2.1, so at one loop $\dot m=0$; this is the caveat of §3.

**Theorem 2.4 (one-loop anisotropic RG eigenvalues).** At the Wilson–Fisher fixed point $g=g_*$ of (2.10), the linearization of the truncated system on $(g,h_{\rm lat},k)$ is triangular:
$$J_{\rm WF}=
\begin{pmatrix}
-\delta&0&0\\
0&-2&0\\
0&B g_*&-(7-4s)
\end{pmatrix}+O(g_*^2). \tag{2.14}$$
with eigenvalues
$$\lambda_g=-\delta<0,\qquad \lambda_{h_{\rm lat}}=-2<0,\qquad \lambda_{k_{Q_4}}=-(7-4s)\le-3<0. \tag{2.15}$$
If the local $h_{\rm loc}$ coupling is included, its eigenvalue is $-(4-2s)\le-2$. All eigenvalues are independent of $B$ and strictly negative in the infrared time $\tau$ for every $3/4<s\le1$. Numerically, at $s=1$ they are $\{-1,-2,-3\}$ (and $-2$ for $h_{\rm loc}$); at $s=4/5$, $\{-1/5,-2,-19/5\}$ (and $-12/5$ for $h_{\rm loc}$); at $s=9/10$, $\{-3/5,-2,-17/5\}$ (and $-11/5$ for $h_{\rm loc}$).

*Proof.* The entries follow from (2.9), (2.11), (2.13) and the fact that the massless bubble with an isotropic propagator is $O(3)$-invariant. The Jacobian is lower triangular because $h$ does not depend on $k$ or $g$ at one loop (Lemma 2.1), so its eigenvalues are its diagonal entries, independent of $B$. $\square$

The theorem says that **within the one-loop perturbative RG, anisotropy is strictly irrelevant for every $s\in(3/4,1]$; there is no anisotropic relevant or marginal direction in the local/lattice-analytic class.** The dangerous marginal direction $m$ is absent from the lattice kinetic symbol at tree level and not generated at one loop; see §3.

### 2.5 Exact finite-dimensional truncated RG witness

To separate the rigorous finite-dimensional algebra from the perturbative-QFT interpretation, consider the truncated ODE for $(g,h,k)$ (with $C=C(s)>0$, $\delta=4s-3>0$, $\theta:=7-4s\ge3>2$):
$$\dot g=\delta g-Cg^2,\qquad \dot h=-2h,\qquad \dot k=-\theta k+Bgh. \tag{2.16}$$

**Proposition 2.5.** For every $g_0>0$, $h_0,k_0\in\mathbb R$ and $B\in\mathbb R$, the solution of (2.16) is
$$g(\tau)=\frac{g_*g_0e^{\delta\tau}}{g_*+g_0(e^{\delta\tau}-1)},\qquad
h(\tau)=h_0e^{-2\tau},$$
$$k(\tau)=e^{-\theta\tau}k_0+B h_0\int_0^\tau e^{-\theta(\tau-v)}g(v)e^{-2v}\,dv, \tag{2.17}$$
and satisfies
$$\lim_{\tau\to\infty}\big(g(\tau),h(\tau),k(\tau)\big)=(g_*,0,0),\qquad g_*=\frac{\delta}{C}=\frac{2}{3c(s)}. \tag{2.18}$$
The linearization at $(g_*,0,0)$ is triangular with eigenvalues $-\delta,-2,-\theta$.

*Proof.* The logistic equation is solved by (2.17); the denominator is positive and $g(\tau)\to g_*$. The $h$ equation is explicit. For $k$, variation of constants is (2.17). Since $g(v)$ is bounded on $[0,\infty)$ and $\theta>2$,
$$\left|\int_0^\tau e^{-\theta(\tau-v)}g(v)e^{-2v}dv\right|
\le C'\int_0^\tau e^{-\theta(\tau-v)}e^{-2v}dv
=C'\,\frac{e^{-2\tau}-e^{-\theta\tau}}{\theta-2}\longrightarrow0,$$
while $e^{-\theta\tau}k_0\to0$. The Jacobian is triangular with the stated diagonal. $\square$

This is a complete rigorous finite-dimensional statement; it is the exact content of the "RG stability" at the level of the truncated one-loop system, not a nonperturbative theorem about the DGR measure.

---

## 3. The marginal nonlocal anisotropic symbol: precise obstruction boundary

The positivity/symmetry classification of §1 was restricted to local polynomial or lattice-analytic operators. Without that restriction, $B_3$ symmetry and positivity alone allow anisotropic quadratic symbols of **any** homogeneity, including relevant and marginal ones.

**Proposition 3.1 (anisotropic homogeneous quadratic symbols).** For every $\rho>0$ and $|\alpha|<5/2$, define
$$K_{\rho,\alpha}(p):=|p|^\rho\big(1+\alpha h_4(\hat p)\big),\qquad p\in\mathbb R^3\setminus\{0\}. \tag{3.1}$$
Then:
1. $K_{\rho,\alpha}>0$ and homogeneous of degree $\rho$; it is $B_3$-invariant;
2. it is not $O(3)$-invariant for $\alpha\ne0$: e.g. at equal length,
   $$K_{\rho,\alpha}(1,0,0)-K_{\rho,\alpha}\big(\tfrac1{\sqrt3},\tfrac1{\sqrt3},\tfrac1{\sqrt3}\big)=|p|^\rho\,\frac{2\alpha}{3}\ne0; \tag{3.2}$$
3. its quadratic-action RG weight in $d=3$ is $w=2s-\rho$: it is relevant for $0<\rho<2s$, marginal for $\rho=2s$, and irrelevant for $\rho>2s$.

*Proof.* On the unit sphere let $u_i=\hat p_i^2\ge0$, $\sum u_i=1$. Then $h_4(\hat p)=\sum_i u_i^2-\frac35$. Since $1/3\le\sum u_i^2\le1$ by Cauchy-Schwarz and $\sum u_i=1$ (minimum at $u_i=1/3$; maximum at a vertex), $h_4\in[-\frac4{15},\frac25]$. Thus $1+\alpha h_4>0$ whenever $-5/2<\alpha<15/4$; in particular for $|\alpha|<5/2$. $B_3$ invariance is immediate from the definition of $h_4$; (3.2) uses $h_4(1,0,0)=2/5$ and $h_4(1/\sqrt3,1/\sqrt3,1/\sqrt3)=-4/15$. The weight statement is §0.3. $\square$

For any $\alpha\ne0$, (3.1) defines a positive, tempered, scale-invariant Gaussian kinetic symbol (the covariance $K_{\rho,\alpha}^{-1}$ is locally integrable near $0$ if $\rho<3$ and tempered at infinity), i.e. a Gaussian RG fixed point in the nonlocal homogeneous class. It is anisotropic; for $\rho=2s$ it is marginal and would be a genuine obstruction to $O(3)$ restoration if generated. We make no reflection-positivity claim for this Gaussian symbol (prior `smy4920nh/m3` already provides reflection-positive non-$O(3)$ counterexamples to weaker implications).

**Proposition 3.2 (what the DGR symbol excludes at tree level and one loop).**
1. The small-$\epsilon$ expansion (1.1) of the DGR kinetic symbol has isotropic leading term $|p|^{2s}$ and first anisotropic term $-\frac{s}{12}\epsilon^2|p|^{2s+2}h_4(\hat p)$; all anisotropic terms have homogeneity $2s+2n$ with $n\ge1$, coefficient weight $-2n$. In particular the coefficient of a marginal anisotropic symbol $|p|^{2s}h_4(\hat p)$ is **zero to all orders in $\epsilon$** in the lattice kinetic term.
2. At one loop, no marginal anisotropic quadratic operator is generated, because the self-energy is momentum-independent (Lemma 2.1).
3. The one-loop boundedness statements do not control higher-loop generation of $|p|^{2s}h_4$, nor the uniformity/uniqueness of the DGR accumulation points.

*Proof.* Item 1 follows from expanding the analytic function $q_\epsilon(k)^2$ in even powers of $\epsilon|k|$; every anisotropic factor is accompanied by $\epsilon^{2n}|k|^{2n}$, $n\ge1$. Item 2 is Lemma 2.1. Item 3 is an honest statement of what has not been computed; the prior `smy4920nh/m3` and present `d1` show that the abstract DGR bounds do not control rotation generators/harmonics. $\square$

### 3.1 What has and has not been proved for $O(3)$

Combining §1–§3:

- **No RG obstruction from local or lattice-analytic anisotropy.** Every anisotropic operator allowed by $B_3$ and field parity in the local polynomial or DGR lattice-analytic class is strictly irrelevant; at one loop all anisotropic linearized eigenvalues are negative: $-2$ (lattice quadratic), $-(4-2s)$ (local quadratic), $-(7-4s)$ (quartic derivative). There is no need to fine-tune an anisotropic relevant coupling. In this sense the RG **supports** $O(3)$ restoration in the continuum limit.
- **What a proof still needs.** The irrelevance conclusion is perturbative. A nonperturbative proof needs either (i) uniform control of the irrelevant anisotropic couplings as $\epsilon\to0$ (equivalently orientational universality/uniqueness of the DGR accumulation point, as formulated in `smy4920nh/m3` Proposition 3.4), or (ii) a rotation-covariant continuum construction with a unique invariant measure. It must also rule out the nonlocal marginal/relevant anisotropic directions of Proposition 3.1, which are not forbidden by symmetry or positivity and are absent from the DGR symbol only at tree level/one loop.
- **We do not claim** $O(3)$ invariance, uniqueness, clustering, or any nonperturbative control of the DGR accumulation points. The result is a precise classification of the relevance of cubic anisotropy and an exact one-loop RG stability computation, plus a sharp statement of the remaining obstruction.

---

## 4. Deterministic verification

`verify.py` (Python 3, SymPy 1.14, mpmath 1.3, 50-digit precision) reproduces every quantitative assertion in `verify_output.txt`. Its sections are:

1. **Symbol expansion:** exact series of $2(1-\cos\epsilon k)/\epsilon^2$ and of $q_\epsilon(k)^{2s}$ to order $\epsilon^2$; identity $\sum k_i^4=|k|^4(3/5+h_4)$; angular integral $\int_{S^2}h_4^2=64\pi/525$.
2. **Invariant theory:** explicit $48$-element $B_3$ average on quadratic monomials in two momenta; nullspace dimension $3$, equal to the $O(3)$ Gram span $\{|p|^2,|q|^2,p\cdot q\}$.
3. **Scaling table:** exact weights $2s$, $2s-2$, $2s-4$, $4s-3$, $4s-5$, $4s-7$, $6s-6$, $-2$, $0$; checks at $s=3/4,4/5,9/10,1$.
4. **Wick combinatorics:** exact counts $12$ (tadpole $\to1/2$) and $1728$ (bubble $\to3/2$) by brute-force enumeration.
5. **Bubble constant:** symbolic $c(s)$; $c(1)=1/8$; limit $(4s-3)c(s)\to1/(2\pi^2)$; numerical $c,g_*$ at $s=4/5,9/10,1$; general-$d$ limit $2(4\pi)^{-2s}/\Gamma(2s)$ and $s=1$ value $1/(8\pi^2\eta)$.
6. **Beta function and Jacobian:** $g_*=2/(3c)$, eigenvalues at sample $s$, triangular charpoly $(\lambda+\delta)(\lambda+2)(\lambda+\theta)$ independent of $B$, exact $s=1$ eigenvalues $\{-1,-2,-3\}$.
7. **Truncated ODE:** exact logistic solution, limit $g\to g_*$, $h$ solution, and RK4 numerical check at $s=4/5$, $\tau=80$ (errors $<10^{-5}$ for $g$, $<10^{-10}$ for $h,k$).
8. **Marginal symbol:** extrema of $h_4$ on $S^2$, positivity for $|\alpha|<5/2$, anisotropy difference $2\alpha/3$ at equal-length axis/diagonal, scale invariance/homogeneity, and symbol direction-dependence at orders $\epsilon^0$/$\epsilon^2$.
9. **DGR normalization:** $u=12\lambda$, $C_{\rm DGR}=G_\epsilon(0)/2$, and $r=3\lambda C_{\rm DGR}$ consistency.

The transcript ends with `ALL CHECKS PASSED` and exit code $0$.

---

## 5. Primary sources, novelty, and limitations

### 5.1 Primary sources checked

- P. Duch, M. Gubinelli, P. Rinaldi, *Parabolic stochastic quantisation of the fractional $\Phi^4_3$ model in the full subcritical regime*, arXiv:2303.18112v5, J. Eur. Math. Soc. (2026), DOI:10.4171/JEMS/1816. (DGR lattice measure, tightness, properties of accumulation points, open rotation invariance/uniqueness.)
- G. Slade, *Critical exponents for long-range $O(n)$ models below the upper critical dimension*, arXiv:1611.06169v4, Comm. Math. Phys. (2018), DOI:10.1007/s00220-017-3024-5. (Long-range interaction $r^{-(d+\alpha)}$, upper critical dimension $d_c=2\alpha$; with $\alpha=2s$, $d_c=4s$; rigorous one-loop critical exponents near $d_c$. Used only as a consistency check of our general-$d$ bubble limit (2.6); our $d=3$ formulas are independent.)
- Z. Davoudi, M. J. Savage, *Restoration of rotational symmetry in the continuum limit of lattice field theories*, Phys. Rev. D 86 (2012) 054505, arXiv:1204.4146. (In local lattice $\varphi^4$ and smeared QCD operators, rotation-violating contributions occur at tree level suppressed by $O(a^2)$ and one-loop corrections do not modify this; the fractional case has a different operator weight and fixed-point structure, computed here.)
- Prior repository reports: `smy4920nh/m3` (lattice symbol, $h_4$, invariant ring, free covariance universality, gap), `smy4920nh/m6` (fractional power counting, tadpole), `smy4920nh/m8` (counterterm normalization), and the synthesis `results/fractional_interacting_qft_findings/README.md`. These are cited and used, not reproved.

### 5.2 Novelty (to our knowledge, checked 26 December 2026)

- The exact scaling/invariant classification of Theorem 1.2 and Proposition 1.4, including the observation that the actual DGR lattice anisotropy $|p|^{2s+2}h_4$ has RG weight exactly $-2$ (rather than the weight $2s-4$ of the local $\sum\partial_i^4$ operator), is new relative to the repository's prior accepted reports and to the checked literature.
- The exact one-loop constant $c(s)$ in (2.4), its limit (2.5), the one-loop beta function and Wilson–Fisher fixed point (2.9)–(2.10), and the anisotropic linearized eigenvalues (2.15) for the fractional DGR model appear not to have been recorded in this form; the general-$d$ limit (2.6) recovers the standard one-loop $4-\eta$ bubble coefficient and fixed point as a check.
- The truncated finite-dimensional RG witness (Proposition 2.5) and the marginal nonlocal counterexample family (3.1) are new explicit statements. The latter sharpens the "what could still obstruct $O(3)$" question: symmetry and positivity alone do not exclude anisotropic relevant/marginal kinetic symbols; the specific analytic DGR symbol and the one-loop tadpole exclude them at tree level/one loop only.
- Standard ingredients (Wick combinatorics, the Feynman-parameter bubble integral, the invariant theory of $B_3$, the local lattice observation of Davoudi–Savage) are not claimed as new.

### 5.3 Limitations

- **Perturbative scope.** The one-loop beta function and eigenvalue statements are formal perturbative calculations in the massive canonical normalization (or massless off-shell scheme for the bubble). They are not nonperturbative estimates for the DGR measure; in particular, at $s=1$, $g_*=16/3$ is not a small expansion parameter and the truncated ODE is only a model of the linearized flow, not the full QFT.
- **No proof of $O(3)$ or uniqueness.** The report proves absence of a relevant/marginal anisotropic local/lattice-analytic obstruction and one-loop stability, not convergence of the DGR family or $O(3)$ invariance of its accumulation points.
- **Marginal nonlocal operators at higher loops.** Whether a term $|p|^{2s}h_4$ (or a relevant anisotropic homogeneous symbol) is generated at two or more loops in the DGR lattice theory is not computed; by Proposition 3.1 such a term would not be damped by the one-loop RG and would require a separate argument. This is the sharpest remaining RG caveat.
- **Reflection positivity/OS.** We make no new reflection-positivity claims; the marginal Gaussian symbol (3.1) is used only as an RG/kinetic counterexample and is not claimed to satisfy OS reflection positivity.

---

### Appendix A. Exact one-loop formulas at a glance

With $\delta=4s-3$, $c(s)$ as in (2.4), $C=\frac32\delta c(s)$, $g_*=2/(3c)$:

| quantity | formula | $s=1$ |
|---|---|---|
| field dimension $[\varphi]$ | $(3-2s)/2$ | $1/2$ |
| mass weight | $2s$ | $2$ |
| quartic weight | $\delta=4s-3$ | $1$ |
| lattice anisotropy weight | $-2$ | $-2$ |
| local $h_4(p)$ weight | $2s-4$ | $-2$ |
| quartic derivative anisotropy weight | $4s-7$ | $-3$ |
| marginal $|p|^{2s}h_4$ weight | $0$ | $0$ |
| $c(s)$ | $\dfrac{\Gamma(\frac32-s)^2\Gamma(2s-\frac32)}{(4\pi)^{3/2}\Gamma(s)^2\Gamma(3-2s)}$ | $1/8$ |
| $g_*$ | $2/(3c(s))$ | $16/3$ |
| WF anisotropic eigenvalues | $-\delta,-2,-(7-4s),-(4-2s)$ | $-1,-2,-3,-2$ |

All entries are checked in `verify_output.txt`.
