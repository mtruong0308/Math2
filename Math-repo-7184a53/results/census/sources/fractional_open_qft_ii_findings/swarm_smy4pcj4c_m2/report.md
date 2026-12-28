# Two-loop anisotropic mixing and all-order linear UV finiteness in fractional $\Phi^4_3$

**Member:** `m2` (direction `d6`, swarm `smy4pcj4c`)
**Scope:** perturbative RG of $B_3$-invariant quadratic anisotropy around the fractional Gaussian fixed point $K_0(p)=|p|^{2s}$ in $d=3$, $3/4<s\le1$, with exact harmonic-convolution coefficients.

---

## Abstract

The previous volume (`smy4nezdq/m8`) classified $B_3$-invariant anisotropic operators and proved their irrelevance at tree level and at one loop; it explicitly left open what happens at two or more loops, in particular whether the marginal nonlocal anisotropy $|p|^{2s}h_4(\hat p)$ can be generated. This report computes the exact **two-loop linearized anisotropic self-energy** in the fractional $\Phi^4_3$ theory.

1. **Exact harmonic Fourier calculus (Lemma 1).** For $H_4(p)=\sum_i p_i^4-\frac35|p|^4$ and $s\in(3/4,1)$, the resolvent-insertion kernel $C_0^2P_\rho$ with $P_\rho(p)=|p|^\rho h_4(\hat p)=|p|^{\rho-4}H_4(p)$ and the convolution with two massless propagators are computed in closed form.
2. **Exact two-loop linearized mixing operator (Theorem 2).** At order $u^2h$ in the Euclidean 1PI two-point function,
   $$\Sigma^{(2)}_{P_\rho}(p)=\frac{u^2}{2}\,K(\rho,s)\,|p|^{\rho-2\delta}h_4(\hat p),\qquad \delta=4s-3,$$
   with the explicit Gamma-function coefficient
   $$K(\rho,s)=\frac{\Gamma(\frac32-s)^2\,\Gamma(4s-1-\frac\rho2)\,\Gamma(\frac\rho2-2s+\frac72)}
   {64\pi^3\,\Gamma(s)^2\,\Gamma(2s+2-\frac\rho2)\,\Gamma(\frac\rho2-4s+\frac{13}{2})}.$$
   The double-scoop topology has zero anisotropic derivative; the sunset combinatorics gives the factor $u^2/2$. For the three relevant prototype operators $\rho=2s+2$ (DGR lattice harmonic), $\rho=4$ (local $H_4(p)$), and $\rho=2s$ (marginal nonlocal $|p|^{2s}h_4$), $K$ is strictly positive on $3/4<s\le1$ and is written in manifestly positive Gamma form (Corollary 2.3). At $s=1$, $K(4,1)=1/(224\pi^2)\ne0$.
3. **All-order linear UV finiteness (Theorem 3).** In a 1PI two-point graph with $V$ quartic vertices and one insertion $C_0^2P_\rho$, the superficial degree is $D_V=\rho-V\delta$, and the graph lies in the pure $\ell=4$ harmonic sector. Since a local $\ell=4$ polynomial has degree at least $4$, every such graph with $D_V<4$ has **no anisotropic local counterterm**. For the lattice harmonic $\rho=2s+2$ and the local $\rho=4$, one has $D_V<4$ for every $V\ge1$ and every $s\in(3/4,1]$; hence, to all orders linear in the anisotropy $h$, there is no anisotropic UV counterterm and no multiplicative renormalization of the anisotropy coefficient. The same linear order produces only finite nonlocal homogeneous kernels.
4. **Sharp all-order scaling selection (Corollary 3.3).** A single lattice-harmonic insertion $P_h$ and $V$ quartic vertices generate homogeneity
   $$\rho_V=2s+2-V\delta,\qquad w_V=2s-\rho_V=-2+V\delta.$$
   Thus $w_V<0$ for $V<2/\delta$, and the generated kernel is marginal exactly at
   $$V\delta=2\quad\Longleftrightarrow\quad s=s_V:=\frac34+\frac1{2V}.$$
   For $V=2$, $s_V=1$; for $V=3$, $s_V=11/12$; for $V=4$, $s_V=7/8$, etc. At $s=1$ the two-loop coefficient $K(4,1)\ne0$ proves that the marginal nonlocal operator $|p|^2h_4$ **is** generated from the irrelevant local $H_4$ anisotropy at two loops. For $V\ge3$ the corresponding coefficients are not computed; nonzero is expected but left explicitly conditional.
5. **The marginal anisotropic line is not closed (Corollary 2.4).** A marginal input $P_{2s}(p)=|p|^{2s}h_4$ is mapped at two loops to homogeneity $2s-2\delta=6-6s$ with strictly positive weight $2\delta=8s-6>0$ and $K(2s,s)>0$. Hence the one-loop marginal family $K_{\rho,\alpha}$ at $\rho=2s$ is not a fixed line at two loops: quartic fluctuations generate a more IR-singular anisotropic quadratic kernel. Any perturbative anisotropic fixed point can only be a sum of an infinite downward tower of homogeneities, not a single power.
6. **Exact finite-dimensional RG witness (Proposition 4).** A truncated linear ODE system $\dot g=\delta g-Cg^2$, $\dot h=w_{\rm in}h$, $\dot m=w_{\rm out}m+Bg^2h$ with $w_{\rm out}=w_{\rm in}+2\delta$ shows exactly the two qualitatively different cases: for $w_{\rm out}<0$ (the lattice $h$ at $s<1$) both $h,m\to0$; at $s=1$ ($w_{\rm out}=0$) the irrelevant $h$ accumulates a finite nonzero marginal $m$; a marginal $h$ ($w_{\rm in}=0$) drives a relevant output ($w_{\rm out}=2\delta>0$).

No nonperturbative proof of $O(3)$ invariance or uniqueness of DGR accumulation points is claimed. The results are exact two-loop perturbative/distributional identities, an all-order linear power-counting theorem, and a finite-dimensional RG witness.

---

## 0. Setting and prior results used

Let $d=3$, $3/4<s\le1$, $\delta:=4s-3\in(0,1]$. In the canonical normalization used in `smy4nezdq/m8`,
$$S_{\rm can}(\varphi)=\int_{\mathbb R^3}\Big[\frac12\varphi K_0(-i\nabla)\varphi+\frac{u}{4!}\varphi^4\Big]\,dx,\qquad K_0(p)=|p|^{2s}. \tag{0.1}$$
For the DGR lattice family the identification is $u=12\lambda$ and the Gaussian covariance is $C_{\rm DGR}=\frac12C_\varepsilon$ (`smy4nezdq/m8` §0.1); the present calculation is done in the canonical normalization.

We use the Fourier convention
$$\widehat f(\xi)=\int_{\mathbb R^3}e^{-ix\cdot\xi}f(x)\,dx,\qquad
f(x)=\int_{\mathbb R^3}\frac{d\xi}{(2\pi)^3}e^{ix\cdot\xi}\widehat f(\xi). \tag{0.2}$$
Let
$$H_4(\xi):=\sum_{i=1}^3\xi_i^4-\frac35|\xi|^4=| \xi|^4h_4(\hat\xi),\qquad
h_4(\hat\xi)=\sum_{i=1}^3\hat\xi_i^4-\frac35. \tag{0.3}$$
Recall from prior accepted reports, cited not reproved:

- $H_4$ is harmonic, $B_3$-invariant, not $O(3)$-invariant; it is the first anisotropic invariant (`smy4nezdq/m3`).
- In the DGR lattice kinetic symbol the leading anisotropic term is
  $$-\frac{s\varepsilon^2}{12}|p|^{2s+2}h_4(\hat p)+O(\varepsilon^4|p|^{2s+4})$$
  (`smy4nezdq/m8` (1.1), Proposition 1.4), and its engineering RG weight is $-2$.
- At one loop the self-energy is momentum-independent, so no anisotropic quadratic operator is generated or renormalized (`smy4nezdq/m8` Lemma 2.1). The one-loop quartic beta function and Wilson–Fisher point are $\delta g-C(s)g^2$, $g_*=2/(3c(s))$, and all local/lattice-analytic anisotropic directions have negative one-loop eigenvalues (`smy4nezdq/m8` Theorem 2.4).
- The marginal anisotropic family $K_{\rho,\alpha}(p)=|p|^\rho(1+\alpha h_4(\hat p))$ is positive for $|\alpha|<5/2$, $B_3$-invariant and has engineering weight $2s-\rho$; its status at higher loops was left open (`smy4nezdq/m8` §3).

Throughout, all homogeneous distributions are understood by analytic continuation in the homogeneity exponent (equivalently, as tempered distributions defined by the standard Riesz formulas), away from the finite set of exceptional exponents where Gamma poles occur. The physical exponents below are not poles unless explicitly stated.

---

## 1. Harmonic Fourier calculus

### Lemma 1.1 (quartic harmonic derivative identity)
For every $\gamma\in\mathbb C$ and $x\in\mathbb R^3\setminus\{0\}$,
$$H_4(\partial_x)\big(|x|^\gamma\big)=D(\gamma)\,H_4(x)\,|x|^{\gamma-8},
\qquad D(\gamma):=\gamma(\gamma-2)(\gamma-4)(\gamma-6). \tag{1.1}$$
Here $H_4(\partial_x)=\sum_i\partial_{x_i}^4-\frac35(\sum_i\partial_{x_i}^2)^2$.

**Proof.** Both sides are homogeneous of degree $\gamma-4$ and are quartic polynomials in $x$ times $|x|^{\gamma-8}$; hence their difference is a quartic polynomial in $x$ times $|x|^{\gamma-8}$. Direct expansion of the fourth derivatives shows that this polynomial vanishes identically for all $x_1,x_2,x_3,\gamma$ (this is the symbolic computation of `verify.py` §1; evaluating at $x=(1,0,0)$ already gives the normalization $D(\gamma)\cdot\frac25=\frac25\gamma(\gamma-2)(\gamma-4)(\gamma-6)$). $\square$

### Lemma 1.2 (harmonic Fourier transform)
For $\alpha\in\mathbb C$ away from poles, define
$$c_3(\alpha):=\pi^{3/2}\,2^{3-\alpha}\,\frac{\Gamma\big(\frac{3-\alpha}{2}\big)}{\Gamma\big(\frac\alpha2\big)}. \tag{1.2}$$
Then in $\mathcal S'(\mathbb R^3)$
$$\mathcal F^{-1}\big(|\xi|^{-\alpha}\big)(x)=\frac{1}{(2\pi)^3}\,c_3(\alpha)\,|x|^{\alpha-3}, \tag{1.3}$$
and
$$\mathcal F^{-1}\big(|\xi|^{-\alpha}H_4(\xi)\big)(x)
=\frac{1}{(2\pi)^3}\,c_3(\alpha)\,D(\alpha-3)\,H_4(x)\,|x|^{\alpha-11}. \tag{1.4}$$
Equivalently, for $\beta\in\mathbb C$,
$$\mathcal F\big(H_4(x)|x|^{-\beta}\big)(\xi)
=c_3(\beta)\,D(\beta-3)\,H_4(\xi)\,|\xi|^{\beta-11}. \tag{1.5}$$

**Proof.** Formula (1.3) is the standard Riesz Fourier transform in $d=3$, valid initially for $0<\alpha<3$ and extended by analytic continuation. To obtain (1.5), write the Fourier transform of $H_4(x)|x|^{-\alpha}$ as $H_4(i\partial_\xi)\widehat{|x|^{-\alpha}}(\xi)=H_4(i\partial_\xi)\big(c_3(\alpha)|\xi|^{\alpha-3}\big)$. Since $i^4=1$ and $H_4(\partial_\xi)|\xi|^\gamma=D(\gamma)H_4(\xi)|\xi|^{\gamma-8}$ by Lemma 1.1, (1.5) follows with $\gamma=\alpha-3$. Because every function involved is even, $\mathcal F^{-1}g=(2\pi)^{-3}\mathcal Fg$, which gives (1.4). One checks algebraically that the two formulas invert each other:
$(2\pi)^{-3}c_3(\alpha)D(\alpha-3)c_3(11-\alpha)D(8-\alpha)=1$; this identity is checked symbolically in `verify.py` §2. $\square$

### Corollary 1.3 (massless propagator and bubble check)
For $s\in(3/4,1)$,
$$\mathcal F^{-1}[|p|^{-2s}](x)=c_{3,s}|x|^{2s-3},\qquad
c_{3,s}=\frac{\Gamma(\frac32-s)}{4^s\pi^{3/2}\Gamma(s)}, \tag{1.6}$$
which is the Riesz constant of `smy4920nh/m6` Lemma 1.1. As a consistency check of normalization, the one-loop bubble obtained from (1.3),
$$\int_{\mathbb R^3}\frac{d^3k}{(2\pi)^3}\frac{1}{|k|^{2s}|q-k|^{2s}}
=c_{3,s}^2c_3(6-4s)\,|q|^{3-4s}, \tag{1.7}$$
reproduces exactly the prior constant
$c(s)=\Gamma(\frac32-s)^2\Gamma(2s-\frac32)/[(4\pi)^{3/2}\Gamma(s)^2\Gamma(3-2s)]$
(`smy4nezdq/m8` Lemma 2.2). This is checked in `verify.py` §3. $\square$

---

## 2. Exact two-loop linearized anisotropic self-energy

We consider a small quadratic anisotropy perturbation of the kinetic kernel,
$$K(p)=|p|^{2s}+hP_\rho(p),\qquad P_\rho(p):=|p|^\rho h_4(\hat p)=|p|^{\rho-4}H_4(p), \tag{2.1}$$
with real coupling $h$. The free covariance is $C_K=(K_0+hP_\rho)^{-1}$; to first order in $h$,
$$\delta C_h(p)=-h\,C_0(p)^2P_\rho(p),\qquad C_0(p)=|p|^{-2s}. \tag{2.2}$$
We work in the Euclidean 1PI expansion $\Gamma^{(2)}(p)=K(p)+\Sigma(p)$ with action (0.1).

### Lemma 2.1 (two-loop combinatorics and double-scoop vanishing)
At order $u^2$ the 1PI two-point function has two topologies:

1. **Sunset:** the two external legs attach to different vertices; the two vertices are joined by three internal propagators. Its symmetry factor is $1/6$, and its contribution to $\Sigma$ is
   $$-\frac{u^2}{6}\int_{\mathbb R^3}\frac{d^3k}{(2\pi)^3}\frac{d^3\ell}{(2\pi)^3}\,C(k)C(\ell)C(p-k-\ell). \tag{2.3}$$
   Varying one of the three internal propagators via (2.2) gives three identical integrals, hence the linear-in-$h$ sunset contribution
   $$\Sigma^{(2)}_{P_\rho}(p)=\frac{u^2}{2}\,J_{P_\rho}(p), \tag{2.4}$$
   $$J_{P_\rho}(p):=\int_{\mathbb R^3}\frac{d^3k\,d^3\ell}{(2\pi)^6}\,
   \frac{P_\rho(k)}{|k|^{4s}\,|\ell|^{2s}\,|p-k-\ell|^{2s}}. \tag{2.5}$$
   The sign in (2.4) is $(-u^2/6)\cdot3\cdot(-1)=+u^2/2$, because $\delta C_h=-C_0^2P_\rho$.

2. **Double-scoop:** both external legs attach to the same vertex; the external momentum does not flow through the internal loops. Its contribution to $\Sigma$ is momentum-independent (a mass term). Its linear-in-$h$ derivative is the angular integral of $H_4$ against radial functions, which vanishes:
   $$\int_{S^2}H_4(\hat k)\,d\Omega(\hat k)=0. \tag{2.6}$$
   Hence the double-scoop has zero anisotropic $\ell=4$ derivative.

**Proof.** The sunset contrast is the standard $\varphi^4$ self-energy count: $4\cdot3\cdot4\cdot3!=288$ contractions per vertex ordering divided by $2!(4!)^2=1152$ gives $288/1152=1/4$ for the double-scoop; the sunset count $4\cdot4\cdot3!=96$ times two external-to-vertex assignments gives $192/1152=1/6$. The relative sign in $\Gamma^{(2)}$ is negative at two loops, as checked in the zero-dimensional model in `verify.py` §4. The formula (2.6) follows from the identity $\int_{S^2}H_4(\hat k)d\Omega=0$ since $H_4$ is a nonzero harmonic of degree $4$. $\square$

### Theorem 2.2 (exact two-loop linearized anisotropic kernel)
Let $s\in(3/4,1)$ and $\rho$ such that the Gamma arguments below are not poles. In the sense of tempered distributions (analytic continuation from convergent exponents), the convolution (2.5) equals
$$J_{P_\rho}(p)=K(\rho,s)\,H_4(p)\,|p|^{\rho+2-8s}
=K(\rho,s)\,|p|^{\rho-2\delta}h_4(\hat p), \tag{2.7}$$
with $K(\rho,s)$ given by
$$K(\rho,s)=\frac{1}{(2\pi)^3}\,c_{3,s}^2\,c_3(\alpha)D(\alpha-3)\,c_3(\beta)D(\beta-3), \tag{2.8}$$
where
$$\alpha=4s+4-\rho,\qquad \beta=13+\rho-8s,\qquad \delta=4s-3. \tag{2.9}$$
Equivalently,
$$K(\rho,s)=\frac{\Gamma(\frac32-s)^2\,\Gamma(4s-1-\frac\rho2)\,\Gamma(\frac\rho2-2s+\frac72)}
{64\pi^3\,\Gamma(s)^2\,\Gamma(2s+2-\frac\rho2)\,\Gamma(\frac\rho2-4s+\frac{13}{2})}. \tag{2.10}$$
Consequently,
$$\Sigma^{(2)}_{P_\rho}(p)=\frac{u^2}{2}\,K(\rho,s)\,|p|^{\rho-2\delta}h_4(\hat p). \tag{2.11}$$

**Proof.** Since $P_\rho(k)=|k|^{\rho-4}H_4(k)$,
$$C_0^2P_\rho(k)=|k|^{-4s+\rho-4}H_4(k)
=|k|^{-\alpha}H_4(k),\qquad \alpha=4s+4-\rho. \tag{2.12}$$
By (1.4), its inverse Fourier transform is
$$\mathcal F^{-1}[C_0^2P_\rho](x)
=\frac{c_3(\alpha)}{(2\pi)^3}D(\alpha-3)\,H_4(x)|x|^{\alpha-11}
=\frac{c_3(\alpha)}{(2\pi)^3}D(\alpha-3)\,H_4(x)|x|^{4s-\rho-7}. \tag{2.13}$$
The two other propagators have inverse Fourier transforms $c_{3,s}|x|^{2s-3}$ by (1.6). Using the convolution identity
$$\int\frac{d^3k\,d^3\ell}{(2\pi)^6}\widehat F(k)\widehat G(\ell)\widehat H(p-k-\ell)
=\mathcal F[FGH](p), \tag{2.14}$$
which follows by inserting the inverse Fourier representations and integrating $k,\ell$, the product in (2.5) corresponds to
$$F(x)=\frac{c_{3,s}^2c_3(\alpha)}{(2\pi)^3}D(\alpha-3)\,H_4(x)|x|^{8s-\rho-13}
=:\widetilde K\,H_4(x)|x|^{-\beta}, \tag{2.15}$$
with $\beta=13+\rho-8s$. Applying (1.5) gives
$$J_{P_\rho}(p)=\widetilde K\,c_3(\beta)D(\beta-3)\,H_4(p)|p|^{\beta-11}, \tag{2.16}$$
and $\beta-11=\rho+2-8s$, while $4+(\rho+2-8s)=\rho+6-8s=\rho-2\delta$ because $2\delta=8s-6$. Thus (2.7)–(2.9). Simplification of (2.8) by Gamma-function identities gives (2.10), checked symbolically in `verify.py` §5. $\square$

### Corollary 2.3 (three prototype operators; positivity and exact values)
For $s\in(3/4,1]$, define
$$P_h:=P_{2s+2}=|p|^{2s+2}h_4(\hat p),\qquad
P_{\rm loc}:=P_4=H_4(p),\qquad
P_{\rm m}:=P_{2s}=|p|^{2s}h_4(\hat p). \tag{2.17}$$
Then $K(\rho,s)$ is strictly positive for $\rho\in\{2s+2,4,2s\}$ and has the manifestly positive representations
$$\begin{aligned}
K(2s+2,s)&=\frac{\Gamma(\frac32-s)^2\,\Gamma(\frac92-s)\,\Gamma(3s+1)}
{192\pi^3(3s-2)(3s-1)\Gamma(s)\Gamma(\frac{15}2-3s)\Gamma(s+1)^2}, \tag{2.18}\\[1ex]
K(4,s)&=\frac{\Gamma(\frac32-s)^2\,\Gamma(4s-3)\,\Gamma(\frac{11}2-2s)}
{64\pi^3\,\Gamma(s)^2\,\Gamma(2s)\,\Gamma(\frac{17}2-4s)}, \tag{2.19}\\[1ex]
K(2s,s)&=\frac{\Gamma(\frac32-s)^2\,\Gamma(3s-1)\,\Gamma(\frac72-s)}
{64\pi^3\,\Gamma(s)^2\,\Gamma(s+2)\,\Gamma(\frac{13}2-3s)}. \tag{2.20}
\end{aligned}$$
All Gamma arguments are strictly positive on $3/4<s\le1$. At the endpoint $s=1$,
$$K(4,1)=K(2s+2,s)\big|_{s=1}=\frac{1}{224\pi^2}\ne0,
\qquad K(2s,s)\big|_{s=1}=\frac{1}{320\pi^2}\ne0. \tag{2.21}$$
At the lower boundary $s=3/4$, $K(2s+2,\frac34)=77/(9945\pi^3)$ and $K(2s,s)\big|_{s=3/4}=1/(585\pi^3)$, while $K(4,s)\sim (4s-3)^{-1}$ as $s\downarrow3/4$ from the pole of $\Gamma(4s-3)$.

**Proof.** Substituting $\rho$ into (2.10) and using $\Gamma(z+1)=z\Gamma(z)$ produces (2.18)–(2.20). The signs are immediate from the Gamma arguments listed; numerical checks at $s=4/5,9/10,1$ and symbolic equalities are in `verify.py` §5–6. The endpoint values are exact rational multiples of $\pi^{-2}$ or $\pi^{-3}$, verified symbolically. $\square$

### Corollary 2.4 (two-loop mixing table and failure of the pure marginal line)
Let $w(\rho)=2s-\rho$ be the engineering weight of a quadratic anisotropy $P_\rho$. At two loops and first order in the anisotropy,
$$\begin{array}{c|c|c|c}
\text{input} & \rho_{\rm in} & w_{\rm in} & \text{output homogeneity }\rho_{\rm out}=\rho_{\rm in}-2\delta\ \text{ with weight }w_{\rm out}=w_{\rm in}+2\delta\\ \hline
P_h & 2s+2 & -2 & 8-6s,\quad w_{\rm out}=8s-8<0\quad(s<1),\quad w_{\rm out}=0\quad(s=1)\\
P_{\rm loc} & 4 & 2s-4 & 10-8s,\quad w_{\rm out}=10s-10<0\quad(s<1),\quad w_{\rm out}=0\quad(s=1)\\
P_{\rm m} & 2s & 0 & 6-6s,\quad w_{\rm out}=2\delta=8s-6>0 .
\end{array} \tag{2.22}$$
Every coefficient is strictly positive by Corollary 2.3. In particular:

1. The lattice harmonic $P_h$ still generates a strictly irrelevant nonlocal anisotropic kernel at two loops for $s<1$ ($w_{\rm out}=8s-8<0$); at $s=1$ it generates the marginal kernel $|p|^2h_4$ with nonzero coefficient $u^2h/(448\pi^2)$.
2. A marginal nonlocal anisotropy $P_{\rm m}$ is not closed: it generates a more IR-singular exponent $6-6s$ with positive weight $2\delta>0$ and nonzero coefficient $u^2 K(2s,s)/2>0$. Thus the one-loop family $K_{2s,\alpha}$ is not a two-loop fixed line in the anisotropy sector; an anomalous-dimension/fixed-point eigenoperator must contain a full downward tower of homogeneities.

**Proof.** Insert $\rho$ into (2.7) and simplify the exponents; positivity is Corollary 2.3. $\square$

### Remark 2.5 (isotropic two-loop self-energy)
For completeness, the isotropic two-loop sunset convolution without insertion is
$$\int\frac{d^3k\,d^3\ell}{(2\pi)^6}\,|k|^{-2s}|\ell|^{-2s}|p-k-\ell|^{-2s}
=\frac{\Gamma(\frac32-s)^3\Gamma(3s+1)}
{576\pi^3(s-1)(3s-2)(3s-1)\Gamma(s)^2\Gamma(\frac92-3s)\Gamma(s+1)}
\,|p|^{6-6s}. \tag{2.23}$$
For $3/4<s<1$ the coefficient is strictly negative, and it has a pole at $s=1$ with residue $1/(96\pi^2)$, corresponding to the logarithmic two-loop mass divergence of the local $\varphi^4_3$ endpoint. Formula (2.23) is $O(3)$-invariant (radial), so it cannot generate $h_4$ by itself. This is checked in `verify.py` §4. $\square$

---

## 3. All-order linear UV finiteness and the marginality sequence

The two-loop calculation extends to arbitrary order in the quartic coupling at first order in the anisotropy $h$.

### Theorem 3.1 (superficial degree and harmonic selection)
Consider a massless 1PI two-point graph with $V\ge1$ quartic vertices, $E=2$ external legs, built from $C_0$ propagators and exactly one resolvent insertion $C_0^2P_\rho$. Then:

1. The number of internal lines is $I=2V-1$ and the number of loops is $L=V$.
2. Its superficial UV degree equals its external homogeneity:
   $$D_V(\rho)=\rho-V\delta,\qquad \delta=4s-3. \tag{3.1}$$
3. Its external momentum dependence lies in the pure $\ell=4$ harmonic sector:
   $$I_G(p)=H_4(p)\,A_G(|p|). \tag{3.2}$$
4. If $D_V(\rho)<4$, the graph has no local $\ell=4$ counterterm. The UV-renormalized distribution is the homogeneous kernel
   $$I_G(p)=c_G\,H_4(p)\,|p|^{D_V(\rho)-4} \tag{3.3}$$
   (away from exceptional Gamma poles), with no additive local polynomial in the $\ell=4$ sector.

**Proof.** (1) For $E=2$ and quartic vertices, $E+2I=4V$, so $I=2V-1$; $L=I-V+1=V$.
(2) At large loop momenta, each normal propagator contributes homogeneity $-2s$, the insertion contributes $-4s+\rho$, and the $3L=3V$ loop measures contribute $3V$:
$D_V=3V+(2V-2)(-2s)+(-4s+\rho)=\rho-V\delta$.
(3) $H_4$ is an irreducible $\ell=4$ harmonic tensor; every other ingredient (propagators, vertices, measures) is $O(3)$-invariant. By Schur's lemma, the resulting scalar under $O(3)$ contractions linear in $H_4$ is a multiple of $H_4(p)$ times a function of $|p|$.
(4) By Weinberg's power-counting theorem the UV divergent part of a graph of superficial degree $D$ is a polynomial in external momenta of degree at most $\lfloor D\rfloor$. By (3), it must lie in the $\ell=4$ harmonic sector. Every nonzero harmonic polynomial of degree $\ell=4$ has homogeneous degree at least $4$ (indeed $H_4(p)$ itself has degree $4$). If $D<4$, no such polynomial exists, so the divergent part vanishes; the remaining homogeneous distribution is (3.3). $\square$

### Corollary 3.2 (no anisotropic UV counterterm to all orders linear in $h$)
For $s\in(3/4,1]$:

1. For the lattice harmonic $\rho=2s+2$,
   $$D_V(2s+2)=2s+2-V\delta\le 8-6s<4\qquad(V\ge2), \tag{3.4}$$
   and $D_1(2s+2)=5-2s<4$ (indeed the $V=1$ tadpole insertion vanishes by angular integration). Hence every 1PI two-point graph linear in the lattice anisotropy has $D_V<4$ and **no anisotropic local counterterm** at any loop order.
2. For the local harmonic $\rho=4$,
   $$D_V(4)=4-V\delta\le 4-\delta=7-4s<4\qquad(s>3/4,\ V\ge1), \tag{3.5}$$
   with equality only at the excluded boundary $s=3/4$. Again no anisotropic local counterterm occurs at linear order.
3. For the marginal input $\rho=2s$,
   $$D_V(2s)=2s-V\delta<4 \qquad(V\ge1). \tag{3.6}$$

In particular, at linear order in $h$ there is no multiplicative renormalization of the anisotropy coefficient and no anisotropic UV counterterm; all loop corrections are finite nonlocal homogeneous kernels. Subdivergences in the pure quartic sector are the usual mass/vacuum counterterms and carry no $\ell=4$ harmonic.

**Proof.** Apply Theorem 3.1 and the inequalities $s\in(3/4,1]$, $\delta>0$. For $V=1$, the only topology is a tadpole with loop momentum independent of $p$; its insertion angular average is $\int_{S^2}H_4=0$, so its $\ell=4$ coefficient vanishes. For possible proper subgraphs with $E'$ external legs and $V'$ vertices, the same scaling gives $D'=-\!V'\delta+E'(s-\frac32)+(3-2s+\rho)$; in the present window the coefficient $s-\frac32$ is negative, so among $E'\ge2$ the maximum is at $E'=2$, where $D'=\rho-V'\delta<4$. Subgraphs with $E'=0$ carry one angular $H_4$ insertion against purely radial loop integrands and vanish by spherical averaging. Hence no $\ell=4$ subdivergence occurs either. $\square$

### Corollary 3.3 (all-order linear response and marginality sequence)
Let $P_h$ be inserted once and let $V$ quartic vertices be present. The generated homogeneous kernel has external homogeneity
$$\rho_V=2s+2-V\delta,\qquad w_V=2s-\rho_V=V\delta-2. \tag{3.7}$$
For $V\ge2$ (the first nontrivial order), $\rho_V>0$ as long as $V<(2s+2)/\delta$; within this range the massless graph is IR-convergent and the UV distribution is well defined. The generated term is:

- strictly irrelevant ($w_V<0$) iff $V\delta<2$, i.e. $s<\frac34+\frac1{2V}$;
- marginal ($w_V=0$) iff $V\delta=2$, i.e.
  $$s=s_V:=\frac34+\frac1{2V},\qquad V=2,3,4,\dots; \tag{3.8}$$
- relevant ($w_V>0$) iff $s>s_V$.

The first values are
$$s_2=1,\qquad s_3=\frac{11}{12},\qquad s_4=\frac78,\qquad s_5=\frac{17}{20},\qquad s_V\downarrow\frac34. \tag{3.9}$$
At $V=2$, $s_2=1$, Theorem 2.2 gives the explicit nonzero coefficient $K(4,1)=1/(224\pi^2)$: **the marginal nonlocal operator $|p|^2h_4(\hat p)$ is generated at two loops from the local $H_4$ anisotropy.** Thus "no marginal anisotropic operator is generated" is false beyond one loop at $s=1$.

For $V\ge3$ and $s=s_V$, the coefficient $I_V(s_V)$ of the homogeneous kernel is not computed here. If $I_V(s_V)\ne0$ (the generic case), the $V$-loop linear response generates the marginal nonlocal anisotropy at $s_V$; if $I_V(s_V)=0$, a cancellation would occur. This remains an explicit finite-dimensional/open perturbative question. Independently of coefficients, the scaling law (3.7) shows that at $V>2/\delta$ the generated kernel has positive engineering weight; those terms are finite loop corrections (not counterterms) and must be resummed in any nonperturbative fixed-point analysis.

**Proof.** Combine (2.7) with the all-order scaling (3.1): with $\rho=2s+2$, $D_V=\rho-V\delta=2s+2-V\delta$; the weight is $2s-D_V=V\delta-2$. Positivity of $K(2s+2,1)$ at $s=1$ gives the last assertion. $\square$

### Remark 3.4 (comparison with the DGR lattice coefficient)
In the actual DGR lattice symbol the coefficient of $P_h$ is $h_{\rm lat}=-\frac{s\varepsilon^2}{12}$ (`smy4nezdq/m8` (1.1)). Therefore the two-loop generated kernel of Corollary 2.4 carries a factor $\varepsilon^2$; for $s<1$ it has weight $8s-8<0$, and at $s=1$ it is a marginal coefficient of order $\varepsilon^2u^2\to0$ as $\varepsilon\to0$. Thus this mechanism does not by itself produce a nonzero continuum anisotropy from the DGR lattice family; it identifies precisely the perturbative structural mixing that any uniform-in-$\varepsilon$ RG proof must control.

---

## 4. Exact finite-dimensional RG witness

The following is an exact finite-dimensional ODE statement, not a theorem about the full QFT. It illustrates the difference between the two cases $w_{\rm out}<0$ and $w_{\rm out}=0$ isolated in Corollary 2.4.

**Proposition 4.1.** Let $\delta>0$, $C>0$, $B\in\mathbb R$, and let $w_{\rm in}<0$, $w_{\rm out}=w_{\rm in}+2\delta$. Consider
$$\dot g(\tau)=\delta g(\tau)-Cg(\tau)^2,\qquad
\dot h(\tau)=w_{\rm in}h(\tau),\qquad
\dot m(\tau)=w_{\rm out}m(\tau)+B\,g(\tau)^2h(\tau), \tag{4.1}$$
with $g_0>0$, $h_0,m_0\in\mathbb R$, where $\tau$ is the infrared RG time. Let $g_*=\delta/C$ and
$$g(\tau)=\frac{g_*g_0e^{\delta\tau}}{g_*+g_0(e^{\delta\tau}-1)}. \tag{4.2}$$
Then:

1. $g(\tau)$ is global, positive, bounded on $[0,\infty)$ and $g(\tau)\to g_*$; $h(\tau)=h_0e^{w_{\rm in}\tau}\to0$.
2. If $w_{\rm out}<0$ (in particular for the lattice harmonic at $s<1$, where $w_{\rm in}=-2$, $w_{\rm out}=8s-8<0$), then
   $$m(\tau)=e^{w_{\rm out}\tau}m_0+B h_0e^{w_{\rm out}\tau}\int_0^\tau e^{-(w_{\rm out}-w_{\rm in})v}g(v)^2\,dv
   =e^{w_{\rm out}\tau}m_0+B h_0e^{w_{\rm out}\tau}\int_0^\tau e^{-2\delta v}g(v)^2\,dv,
   \tag{4.3}$$
   and $\lim_{\tau\to\infty}m(\tau)=0$ for all initial data. Indeed $g$ is bounded and $w_{\rm out}<0$, while the integral is bounded because $w_{\rm out}-w_{\rm in}=2\delta>0$.
3. If $w_{\rm out}=0$ (the lattice harmonic at $s=1$: $w_{\rm in}=-2$, $w_{\rm out}=0$), then
   $$\lim_{\tau\to\infty}m(\tau)=m_0+B h_0\,I,\qquad
   I:=\int_0^\infty e^{-2v}g(v)^2\,dv>0\quad\text{finite}. \tag{4.4}$$
   Thus an irrelevant anisotropy $h$ accumulates a finite nonzero marginal coupling whenever $B h_0\ne0$, even though $h(\tau)\to0$.
4. If $w_{\rm in}=0$ (a marginal anisotropy $P_{\rm m}$) and $w_{\rm out}=2\delta>0$, then $h(\tau)=h_0$ and
   $$m(\tau)=e^{2\delta\tau}m_0+B h_0e^{2\delta\tau}\int_0^\tau e^{-2\delta v}g(v)^2\,dv
   \sim e^{2\delta\tau}\Big(m_0+B h_0\int_0^\infty e^{-2\delta v}g(v)^2dv\Big)\to\pm\infty
   \tag{4.5}$$
   unless the bracket vanishes. Thus a marginal anisotropy feeds a relevant direction with an exponentially growing coefficient.

**Proof.** (4.2) is the standard logistic solution. For (4.3), use variation of constants:
$$m(\tau)=e^{w_{\rm out}\tau}m_0+B h_0e^{w_{\rm out}\tau}\int_0^\tau e^{w_{\rm in}v}e^{-w_{\rm out}v}g(v)^2dv
=e^{w_{\rm out}\tau}m_0+B h_0e^{w_{\rm out}\tau}\int_0^\tau e^{-2\delta v}g(v)^2dv.$$
Since $0<g(v)\le\max(g_0,g_*)$ on $[0,\infty)$ and $2\delta>0$, the integral is positive and bounded by $\max(g_0,g_*)^2/(2\delta)$. All limits follow. The continuity of $I$ and positivity are immediate because $g(v)>0$ on $[0,\infty)$. $\square$

---

## 5. What is proved, what is conditional, and open

### Exact results
- Lemma 1.1–1.2 and Corollary 1.3: exact harmonic Fourier calculus and normalization check against the prior one-loop bubble.
- Lemma 2.1: exact sunset combinatorics and double-scoop vanishing.
- Theorem 2.2: exact two-loop linearized anisotropic self-energy for any homogeneous $\ell=4$ quadratic perturbation, with explicit $K(\rho,s)$.
- Corollary 2.3–2.4: positivity, exact endpoint values, mixing table; the marginal $|p|^{2s}h_4$ is not a fixed line under two loops.
- Theorem 3.1, Corollary 3.2–3.3: all-order linear UV finiteness (no anisotropic local counterterm) and exact scaling/marginality sequence; unconditional generation of marginal $|p|^2h_4$ at $s=1,V=2$.
- Proposition 4.1: finite-dimensional RG witness.

### Conditional / open
- The nonvanishing of the $V\ge3$ one-insertion coefficients $I_V(s_V)$ at $s_V=3/4+1/(2V)$ is not computed. It is a well-defined finite multi-loop distributional integral; generic nonzero is expected.
- The resummation of the downward homogeneity tower at the Wilson–Fisher fixed point is not performed; our result is a perturbative linear-response theorem.
- No nonperturbative statement about $O(3)$ invariance, uniqueness, or clustering of DGR accumulation points is claimed. The DGR lattice anisotropy coefficient itself vanishes as $\varepsilon^2$; our result is a structural obstruction/constraint for any uniform-in-$\varepsilon$ RG proof.

---

## 6. Deterministic verification

`verify.py` (Python 3, SymPy, mpmath) reproduces every quantitative assertion in `verify_output.txt`. Checks:

1. Symbolic identity $H_4(\partial)|x|^\beta=D(\beta)H_4(x)|x|^{\beta-8}$.
2. Symbolic Fourier inversion identity $(2\pi)^{-3}c_3(\alpha)D(\alpha-3)c_3(11-\alpha)D(8-\alpha)=1$.
3. Bubble normalization equality with prior $c(s)$.
4. Sunset combinatorics and isotropic sunset coefficient (2.23); sign, pole residue $1/(96\pi^2)$; zero angular average of $H_4$.
5. General $K(\rho,s)$ equality between (2.8) and (2.10); three prototype formulas (2.18)–(2.20); positivity and exact endpoint values (2.21).
6. Scaling table: $\rho_V,w_V$, marginal sequence $s_V$, degree bounds $D_V<4$; exact $s=1$ nonzero marginal generation.
7. ODE witness (4.1)–(4.5): symbolic logistic and numerical integrals at $s=4/5$ and $s=1$ verifying limits.
8. Exact check of $K(2s+2,s)=K(4,s)$ at $s=1$ and $K(2s,s)|_{s=1}=1/(320\pi^2)$.

The transcript ends with `ALL CHECKS PASSED`.
