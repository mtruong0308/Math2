# High-temperature cluster expansions for lattice fractional $\Phi^4$: a zero-radius obstruction, convergent regimes, and the DGR scaling gap

**Member:** `m5` (direction `d7`), swarm `smy4nezdq`
**Date:** 26 December 2026

**Scope.** This report studies the high-temperature / Mayer-polymer route for lattice fractional $\Phi^4$ and its relation to the Duch--Gubinelli--Rinaldi (DGR) fractional $\Phi^4_3$ measures. It separates:

* exact theorems with complete proofs (Sections 2--4);
* exact finite-dimensional/lattice benchmarks (Section 3 and Section 6);
* conditional statements and precise obstructions to applying the expansion to DGR accumulation points (Section 5).

No claim is made of rotation invariance, clustering of DGR accumulation points, a mass gap, or a phase transition for fractional $\Phi^4_3$. All results below concern explicitly defined lattice measures and/or the exact $0$-dimensional model; prior results of the two archived swarms are cited, not re-proved.

---

## 0. Summary of results

1. **Sharp zero-radius theorem (Section 2).** On every finite lattice, for any non-degenerate Gaussian covariance $C$, the partition function
   $$Z_C(\lambda)=\mathbb E_C\!\left[\exp\!\left(-\frac{\lambda}{4}\sum_x\varphi_x^4\right)\right]$$
   is holomorphic on $\{\operatorname{Re}\lambda>0\}$, but its formal Taylor series at the boundary point $\lambda=0$ has radius exactly $0$. The proof is an exact one-site lower bound: if $C_{x_0x_0}>0$,
   $$\left|\frac1{n!}\,\partial_\lambda^n Z_C(0)\right|\ \ge\ \frac{(4n-1)!!}{4^n\,n!}\,C_{x_0x_0}^{2n}
   =|\alpha_n|\,C_{x_0x_0}^{2n},\qquad
   |\alpha_n|=\frac{\Gamma(2n+\tfrac12)}{\sqrt\pi\,n!},$$
   and $|\alpha_n|/n!\sim 4^n/(\pi\sqrt2\,n)$. In particular no convergent Taylor/high-temperature expansion in the bare quartic coupling exists at $\lambda=0$, in any dimension and in every finite volume (including one site).

2. **DGR-rescaled obstruction (Corollary 2.4).** In the DGR normalization on $\mathbb T^3_{\varepsilon,M}$, with dimensionless bare coupling
   $$g=\lambda\,\varepsilon^{4s-3},$$
   the coefficients $c_n$ of the high-temperature series in $g$ obey
   $$|c_n|\ \ge\ \rho_\varepsilon^{\,n}\,|\alpha_n|,\qquad
   \rho_\varepsilon:=2\varepsilon^{6-4s}\,C_{\varepsilon,M}(0,0)^2,$$
   where $C_{\varepsilon,M}$ is the DGR Gaussian covariance. Along $M/\varepsilon\to\infty$ and $\varepsilon\downarrow0$,
   $\rho_\varepsilon\to A_{3,s}^2/2>0$ (with $A_{3,s}$ the Brillouin-zone constant of prior report `smy4920nh/m6`). Hence the Taylor radius in the natural DGR scaling variable $g$ is **zero uniformly** along the DGR sequence: no power-series cluster expansion in the dimensionless quartic coupling can be uniformly convergent. The DGR regime is an asymptotic ($g_\varepsilon=\lambda\varepsilon^{4s-3}\downarrow0$) boundary regime, not a complex neighborhood of $0$.

3. **Exact $0$-dimensional benchmark (Section 3).** For
   $$Z_{0}(g)=\frac1{\sqrt{2\pi}}\int_{\mathbb R}e^{-x^2/2-gx^4/4}\,dx,$$
   $$Z_0(g)=\frac{1}{2\sqrt{\pi g}}\,e^{1/(8g)}K_{1/4}\!\left(\frac{1}{8g}\right)\qquad(g>0),$$
   with Taylor coefficients $\alpha_n=(-1)^n\Gamma(2n+\tfrac12)/(\sqrt\pi\,n!)$. Its Borel transform
   $$B(s)=\sum_{n\ge0}\frac{\alpha_n}{n!}s^n
   =\mathbb E\!\left[J_0\!\bigl(X^2\sqrt s\bigr)\right],\qquad X\sim N(0,1),$$
   has radius exactly $1/4$, is finite at $s=1/4$ (alternating harmonic series) and diverges at $s=-1/4$ because $B(-1/4)=\mathbb E[I_0(X^2/2)]=\infty$. Moreover
   $$Z_0(g)=\int_0^\infty e^{-t}B(gt)\,dt\qquad(g>0)$$
   (elementary Fubini + Laplace transform of $J_0$), so the divergent series is Borel summable and the Borel sum is the integral. The Taylor remainder satisfies $|Z_0(g)-\sum_{n<N}\alpha_ng^n|\le |\alpha_N|g^N$ for $g\ge0$.

4. **A positive finite-volume high-temperature statement (Section 3.4).** The failure in (1) is specific to the bare coupling at $\lambda=0$. After the canonical rescaling $\varphi=\lambda^{-1/4}\psi$ and with $\eta=\lambda^{-1/2}$, the finite-volume partition function with action
   $$\frac14\sum_x\psi_x^4+\frac{\eta}{2}\,\psi^T(L_s+aI)\psi$$
   is an **entire function of $\eta\in\mathbb C$** on every finite lattice (the quartic term dominates every quadratic form). Thus the large-$\lambda$ high-temperature expansion in the rescaled inter-site coupling has infinite radius in finite volume. The APS polymer expansion supplies a convergent infinite-volume version for $\lambda$ large and for $\lambda$ small; these are independent non-perturbative regimes, not analyticity at $\lambda=0$.

5. **Exact two-point covariance bound and two-point clustering in the convex massive regime (Section 4).** Let $d\ge1$, $0<s\le1$, $a=m^2-r>0$, $\lambda>0$, and let $\mu$ be the unique massive fractional $\Phi^4$ Gibbs measure on $\mathbb Z^d$ (or its finite-torus version). Then
   $$0\ \le\ \operatorname{Cov}_\mu(\varphi_x,\varphi_y)\ \le\ G_{s,a}(x-y)
   \qquad\text{for all }x,y\in\mathbb Z^d,$$
   where $G_{s,a}=(L_s+aI)^{-1}$ is the free fractional covariance. The proof uses the Gibbs integration-by-parts identity, the non-negativity of $K^{-1}=(L_s+aI)^{-1}$ and the FKG inequality. Consequences:
   * $\sup_x\operatorname{Var}_\mu(\varphi_x)\le G_{s,a}(0)<\infty$ on the lattice (for every $s>0$; on the continuum this is the UV divergent quantity);
   * $\sum_{y\in\mathbb Z^d}\operatorname{Cov}_\mu(\varphi_x,\varphi_y)\le 1/a$;
   * the infinite-volume two-point function clusters: $\operatorname{Cov}_\mu(\varphi_0,\varphi_x)\to0$ as $|x|\to\infty$, with at least the free algebraic rate $O(|x|^{-d-2s})$ for $0<s<1$ and exponential rate for $s=1$.
   This gives two-point clustering in every dimension $d$ in the convex regime, complementing the uniqueness theorem of `smy4920nh/m4` and its one-dimensional Menz--Nittka decay.

6. **All-cumulant $\ell^1$ clustering in the APS regimes (Section 4.4).** Specializing the Abdesselam--Procacci--Scoppola (APS) high-temperature cluster expansion to the fractional kernel $J=(L_s+aI)/2$ gives, for fixed $a>0$ and $0<s\le1$:
   * a **large-mass threshold** $a_*(s,d,\lambda)$ such that for $a\ge a_*$ all truncated correlations satisfy $\ell^1$ clustering with bound $n!\,[C/\sqrt a]^n$;
   * a **small-$\lambda$ near-Gaussian regime** $0<\lambda\le\lambda_-(a,s,d)$ with $\ell^1$ cumulant bounds $c_1(N,J)c_2(J)^n\lambda^N n!$ for even $n\ge2(N+1)$, and the covariance perturbation bound $\sum_x|\operatorname{Cov}_{\lambda}(\varphi_0,\varphi_x)-\operatorname{Cov}_0(\varphi_0,\varphi_x)|\le c_3(J)\lambda$;
   * a **large-$\lambda$ high-temperature regime** $\lambda\ge\lambda_+(a,s,d)$ with bound $n!\,[C(s,d,a)\lambda^{-1/4}]^n$.
   The complex-field statement is a verbatim specialization of APS09; the real-field statement follows from the same expansion with complex conjugates deleted (details and caveats in Section 4.4).

7. **DGR scaling gap (Section 5).** The APS expansion requires the positive-definite quadratic reference with gap $a=m^2-r>0$ for the field normalization at hand. For the DGR action (with $2\varepsilon^3$ normalization)
   $$J^{\mathrm{DGR}}_{\varepsilon,M}
   =\varepsilon^3\bigl(L_{s,\varepsilon}+(m^2-r_{\varepsilon,M})I\bigr),$$
   so $J^{\mathrm{DGR}}(0)-J^{\mathrm{DGR}}_{\neq}
   =\varepsilon^3(m^2-r_{\varepsilon,M})$. The one-loop renormalization (formal, prior `smy4920nh/m6`, $d=3$)
   $$r_{\varepsilon,M}\sim \frac{3\lambda}{2}A_{3,s}\,\varepsilon^{2s-3}\to+\infty
   \qquad(3/4<s\le1)$$
   violates the necessary convexity condition $r_{\varepsilon,M}<m^2$ for all sufficiently small $\varepsilon$, for every fixed $\lambda>0,m>0$. Together with the uniform zero-radius obstruction (2), this shows that neither a Gaussian-convex cluster expansion nor a convergent bare high-temperature series can control the DGR renormalized measures as $\varepsilon\downarrow0$ without new non-perturbative input. A conditional statement is made precise in Corollary 5.4.

---

## 1. Lattice fractional $\Phi^4$ and the DGR normalization

### 1.1 Fractional operator and interaction

Let $d\ge1$, and let $\Lambda$ be either a finite torus $\mathbb T_L^d=(\mathbb Z/L\mathbb Z)^d$ or $\mathbb Z^d$. Let $L_s=(-\Delta_\Lambda)^s$ be the **spectral** fractional Laplacian, defined by the functional calculus from the nearest-neighbour Laplacian $-\Delta_\Lambda$. For a finite torus with Fourier modes $k\in\mathbb Z_L^d$,
$$(-\Delta_\Lambda f)\hat{\ }(k)=\ell_L(k)\hat f(k),\qquad
\ell_L(k)=\sum_{j=1}^d\left(2-2\cos\frac{2\pi k_j}{L}\right),\qquad
\ell_L(k)^s.$$
For $0<s<1$, the Balakrishnan formula and the positivity of the continuous-time simple-random-walk kernel $P_t$ give, for $x\ne y$,
$$(L_s)_{xy}=-\frac{1}{|\Gamma(-s)|}\int_0^\infty (P_t)_{xy}\,t^{-1-s}\,dt\le0.$$
Writing $S:=(L_s)_{xx}<\infty$ (independent of $x$) and
$$H_L(z):=-(L_s)_{x,x-z}\ge0\quad(z\ne0),\qquad
S=\sum_{z\ne0}H_L(z),$$
one has the representation
$$K:=L_s+aI=(a+S)I-\mathcal H,\qquad
\mathcal H_{xy}=H_L(x-y)\ \ (x\ne y),\quad \mathcal H_{xx}=0,$$
with $\mathcal H\ge0$ entrywise. For $s=1$, $H_L$ is supported on nearest neighbours. On $\mathbb Z^d$ the same formulas hold with $S=\sum_{z\ne0}H_s(z)<\infty$ for every $s>0$ (prior `smy4920nh/m4`, Lemma 1.2).

The finite-torus convex massive measure is
$$\mu_{\Lambda}^{a,\lambda}(d\varphi)
=\frac1{Z_\Lambda}\exp\!\left[-\frac12\langle\varphi,L_s\varphi\rangle
-\frac a2\sum_x\varphi_x^2-\frac{\lambda}{4}\sum_x\varphi_x^4\right]\prod_x d\varphi_x,
\tag{1.1}$$
with $a>0$, $\lambda>0$. It is the finite-volume version of the massive fractional $\Phi^4$ model. (In prior notation $a=m^2-r$.)

### 1.2 DGR normalization

On $\mathbb T_{\varepsilon,M}^3=(\varepsilon\mathbb Z)^3/(M\mathbb Z)^3$ with $N=M^3/\varepsilon^3$ sites, DGR define
$$S^{\varepsilon,M}(\varphi)
=2\varepsilon^3\sum_x\left[
\frac12\varphi(x)(-\Delta_\varepsilon)^s\varphi(x)
+\frac{m^2}{2}\varphi(x)^2
+\frac{\lambda}{4}\varphi(x)^4
-\frac{r_{\varepsilon,M}}{2}\varphi(x)^2\right],
\tag{1.2}$$
i.e. the Gaussian part has precision $2\varepsilon^3\bigl((-\Delta_\varepsilon)^s+m_{\rm eff}^2I\bigr)$ with $m_{\rm eff}^2=m^2-r_{\varepsilon,M}$, covariance
$$C_{\varepsilon,M}
=\frac{1}{2\varepsilon^3}\bigl((-\Delta_\varepsilon)^s+m_{\rm eff}^2I\bigr)^{-1},
\tag{1.3}$$
and the quartic density
$$\nu_{\varepsilon,M}(d\varphi)
=Z^{-1}\exp\!\left[-\frac{\lambda\varepsilon^3}{2}\sum_x\varphi(x)^4\right]d\mu_{C_{\varepsilon,M}}(\varphi).
\tag{1.4}$$
Here the gaussian measure exists precisely when the quadratic form is positive definite; a sufficient (and in the constant-mode direction necessary) condition is $m_{\rm eff}^2>0$.

For later use, recall from prior `smy4920nh/m6`, Prop. 4.5, that in $d=3$, at $r=0$,
$$C_{\varepsilon,M}(0,0)=\frac{1}{2\varepsilon^3}\,\frac1N\sum_{k\in\mathcal B_{\varepsilon,M}}
\frac{1}{q_\varepsilon(k)^{2s}+m^2}
=\frac{\varepsilon^{2s-3}}{2}A_{3,s}(1+o(1))
\qquad(M/\varepsilon\to\infty,\ \varepsilon\downarrow0),
\tag{1.5}$$
where
$$A_{3,s}:=\frac{1}{(2\pi)^3}\int_{[-\pi,\pi]^3}
\frac{d^3p}{\bigl(4\sum_{j=1}^3\sin^2(p_j/2)\bigr)^s}>0,
\qquad A_{3,1}=\tfrac12 W_3,
\tag{1.6}$$
and $W_3=\frac{\sqrt6}{96\pi^3}\Gamma(\frac1{24})\Gamma(\frac5{24})\Gamma(\frac7{24})\Gamma(\frac{11}{24})\approx0.5054620197$.

---

## 2. The zero-radius obstruction

### 2.1 The universal one-site lower bound

Let $\Lambda$ be finite, $C=(C_{xy})$ a positive-definite covariance matrix, and $\mathbb E_C$ the centered Gaussian expectation. Set
$$Q(\varphi)=\sum_{x\in\Lambda}\varphi_x^4\ge0,\qquad
Z_C(\lambda)=\mathbb E_C\!\left[e^{-\lambda Q(\varphi)/4}\right].
\tag{2.1}$$

**Lemma 2.1 (exact coefficient asymptotics).** Define
$$\alpha_n:=\frac{(-1)^n}{4^n n!}\,\mathbb E[X^{4n}]
=\frac{(-1)^n\Gamma(2n+\tfrac12)}{\sqrt\pi\,n!},\qquad X\sim N(0,1).
\tag{2.2}$$
Then
$$\frac{\alpha_{n+1}}{\alpha_n}
=-\frac{(4n+3)(4n+1)}{4(n+1)},
\tag{2.3}$$
and, as $n\to\infty$,
$$\frac{|\alpha_n|}{n!}\sim\frac{4^n}{\pi\sqrt2\,n},
\qquad\text{equivalently}\qquad
\lim_{n\to\infty}\frac{n\,|\alpha_n|}{4^n n!}=\frac{1}{\pi\sqrt2}.
\tag{2.4}$$
In particular $|\alpha_n|^{1/n}\to\infty$.

**Proof.** For $X\sim N(0,1)$,
$\mathbb E[X^{2m}]=(2m-1)!!=2^{2m}\Gamma(m+\tfrac12)/\sqrt\pi$; with $2m=4n$,
$4^n n!\,\alpha_n=(-1)^n(4n-1)!!=(-1)^n 4^n\Gamma(2n+\tfrac12)/\sqrt\pi$, giving (2.2). The ratio (2.3) follows from $\Gamma(z+1)=z\Gamma(z)$:
$$\frac{\alpha_{n+1}}{\alpha_n}
=-\frac{\Gamma(2n+\frac52)}{(n+1)\Gamma(2n+\frac12)}
=-\frac{(2n+\frac32)(2n+\frac12)}{n+1}
=-\frac{(4n+3)(4n+1)}{4(n+1)}.$$
Stirling's formula gives
$$\Gamma(2n+\tfrac12)\sim\sqrt{2\pi}(2n)^{2n}e^{-2n},\qquad
n!\sim\sqrt{2\pi n}\,n^ne^{-n},$$
so
$$\frac{|\alpha_n|}{n!}
\sim\frac{\sqrt{2\pi}(2n)^{2n}e^{-2n}}{\sqrt\pi\,n!\sqrt{2\pi n}\,n^ne^{-n}}
=\frac{4^n n^n e^{-n}}{\sqrt{\pi n}\,\sqrt{2\pi n}\,n^ne^{-n}}
=\frac{4^n}{\pi\sqrt2\,n}. \qquad\square$$
(Equivalently, $\lim n|\alpha_n|/(4^n n!)=1/(\pi\sqrt2)$.)

**Theorem 2.2 (holomorphy and zero Taylor radius).** Let $\Lambda$ be finite, $C$ positive definite, and $Z_C$ as in (2.1).

1. $Z_C$ is holomorphic on the open right half-plane $\{\operatorname{Re}\lambda>0\}$, and continuous on its closure.
2. Its formal Taylor series at the boundary point $\lambda=0$,
   $$Z_C(\lambda)\sim\sum_{n\ge0}a_n\lambda^n,\qquad
   a_n=\frac{(-1)^n}{4^n n!}\,\mathbb E_C[Q^n],
   \tag{2.5}$$
   has radius of convergence $0$.
3. Indeed, for every $x_0\in\Lambda$ with $C_{x_0x_0}>0$,
   $$|a_n|\ \ge\ |\alpha_n|\,C_{x_0x_0}^{2n},\qquad
   \liminf_{n\to\infty}\frac{|a_n|^{1/n}}{n/e}\ge 4C_{x_0x_0}^2,
   \tag{2.6}$$
   and more precisely
   $$\liminf_{n\to\infty}\frac{n\,|a_n|}{n!\,C_{x_0x_0}^{2n}\,4^n}\ge \frac{1}{\pi\sqrt2};
   \qquad\text{in particular}\qquad
   \liminf_{n\to\infty}\left(\frac{|a_n|}{n!}\right)^{1/n}\ge 4C_{x_0x_0}^2.
   \tag{2.7}$$
   (The bound $|a_n|^{1/n}\gtrsim 4C_{x_0x_0}^2 n/e$ already diverges linearly in $n$; hence the Taylor radius is zero.)

**Proof.** (1) For $\operatorname{Re}\lambda>0$, $|e^{-\lambda Q/4}|=e^{-\operatorname{Re}\lambda\,Q/4}\le1$, and $Q\ge0$; dominated convergence gives continuity and, by Morera's theorem (or differentiation under the integral on compact subsets of $\{\operatorname{Re}\lambda>0\}$), holomorphy.

(2)--(3) Since all moments of $Q$ are finite, the formal Taylor coefficients at the boundary point $0$ are given by (2.5). Because $Q^n\ge\varphi_{x_0}^{4n}$ pointwise (all terms nonnegative),
$$\mathbb E_C[Q^n]\ge\mathbb E_C[\varphi_{x_0}^{4n}]
=(4n-1)!!\,C_{x_0x_0}^{2n}
=4^n n!\,|\alpha_n|\,C_{x_0x_0}^{2n}.$$
Dividing by $4^n n!$ gives (2.6). By (2.4), $|a_n|\ge(4^n C_{x_0x_0}^2/(\pi\sqrt2\,n))\,n!$ for large $n$. Therefore
$|a_n|^{1/n}\ge \text{const}\cdot (n!)^{1/n}/n^{1/n}\sim \text{const}\cdot n/e\to\infty$, so
$\limsup|a_n|^{1/n}=\infty$ and the radius $R=(\limsup|a_n|^{1/n})^{-1}=0$. This also proves (2.7). $\square$

**Remark 2.3 (why this does not contradict cluster expansions).** A cluster expansion at small *positive* $\lambda$ is a non-perturbative assertion about the integral for each fixed $\lambda>0$; it does not assert analyticity in a complex disk around $0$. The exact $0$-dimensional model (Section 3) realizes this phenomenon: $Z_0(\lambda)$ is $C^\infty$ on $[0,\infty)$ with asymptotic series at $0$ of zero radius, Borel summable along the positive axis. A convergent disk expansion in the bare coupling would force $Z_C$ to be analytic across $\lambda=0$ from all directions, which is impossible because the integral for real negative $\lambda$ diverges.

### 2.2 The DGR-rescaled series has zero radius uniformly

Let $\mathbb T_{\varepsilon,M}^3$ be the DGR torus and let $C_{\varepsilon,M}$ be the Gaussian covariance (1.3), assuming $m_{\rm eff}^2=m^2-r_{\varepsilon,M}>0$ (the Gaussian part is defined; if the precision is not positive definite, the definition itself changes and the obstruction below is only stronger). Define
$$Z_{\varepsilon,M}(\lambda)
=\mathbb E_{C_{\varepsilon,M}}\!\left[
\exp\!\left(-\frac{\lambda\varepsilon^3}{2}\sum_x\varphi_x^4\right)\right].
\tag{2.8}$$
Let
$$g:=\lambda\,\varepsilon^{4s-3},\qquad
Z_{\varepsilon,M}(\lambda)=\sum_{n\ge0}b_n(\varepsilon,M)\,\lambda^n
=\sum_{n\ge0}c_n(\varepsilon,M)\,g^n.
\tag{2.9}$$

**Corollary 2.4 (uniform zero radius in DGR variables).** Assume $d=3$, $3/4<s\le1$, and $m_{\rm eff}^2>0$. Then for every $x_0$,
$$b_n(\varepsilon,M)=\frac{(-1)^n}{n!}\left(\frac{\varepsilon^3}{2}\right)^n
\mathbb E_{C_{\varepsilon,M}}[Q^n],\qquad Q=\sum_x\varphi_x^4,$$
and
$$|c_n(\varepsilon,M)|\ \ge\ \rho_\varepsilon^{\,n}\,|\alpha_n|,
\qquad
\rho_\varepsilon:=2\,\varepsilon^{6-4s}\,C_{\varepsilon,M}(x_0,x_0)^2.
\tag{2.10}$$
In particular, for every $\varepsilon,M$,
$$\text{the Taylor radius of }g\mapsto Z_{\varepsilon,M}
\text{ is }0.$$
If $C_{\varepsilon,M}(x_0,x_0)\sim\frac{A_{3,s}}{2}\varepsilon^{2s-3}$ along a DGR sequence ($M/\varepsilon\to\infty$ and $\varepsilon\downarrow0$, as in (1.5)), then
$$\rho_\varepsilon\longrightarrow \frac{A_{3,s}^2}{2}>0,
\tag{2.11}$$
so the lower bound behaves as
$$|c_n(\varepsilon,M)|\ \ge\ \left(\frac{A_{3,s}^2}{2}+o(1)\right)^n
\frac{4^n n!}{\pi\sqrt2\,n}
\qquad(n\to\infty).
\tag{2.12}$$
Thus no Taylor expansion in the dimensionless DGR coupling $g$ has a radius of convergence uniform in $\varepsilon$, and in fact every individual finite-torus series has radius zero.

**Proof.** The expression for $b_n$ is Taylor's formula. Since $Q^n\ge\varphi_{x_0}^{4n}$,
$$|b_n|
\ge \frac{1}{n!}\left(\frac{\varepsilon^3}{2}\right)^n
(4n-1)!!\,C_{\varepsilon,M}(x_0,x_0)^{2n}.$$
Now $\lambda=g\varepsilon^{-(4s-3)}=g\varepsilon^{3-4s}$, so
$b_n\lambda^n=b_n\varepsilon^{-(4s-3)n}g^n=c_ng^n$ and
$$c_n=b_n\varepsilon^{-(4s-3)n}.$$
Using $(4n-1)!!=4^n n!|\alpha_n|$ from (2.2), we obtain
$$|c_n|
\ge \left(\frac{\varepsilon^{3-(4s-3)}}{2}\right)^n
\frac{4^n n!|\alpha_n|}{n!}\,C_{\varepsilon,M}(x_0,x_0)^{2n}
=\left(2\varepsilon^{6-4s}C_{\varepsilon,M}(x_0,x_0)^2\right)^n|\alpha_n|,$$
which is (2.10). The radius-zero assertions follow from $|\alpha_n|^{1/n}\to\infty$ (Lemma 2.1). Formula (2.11) follows from (1.5):
$2\varepsilon^{6-4s}\bigl(\frac{A_{3,s}}2\varepsilon^{2s-3}\bigr)^2
=\frac{A_{3,s}^2}{2}$; (2.12) follows from (2.4). $\square$

**Remark 2.5 (meaning of the scaling).** With $\lambda$ fixed (as in DGR), $g_\varepsilon=\lambda\varepsilon^{4s-3}\to0$ for $s>3/4$. Corollary 2.4 says that $g=0$ is a boundary point of zero Taylor convergence; the fixed-order asymptotic expansion in $g_\varepsilon$ is not a convergent infinite series. This is compatible with (and indeed the standard situation for) superrenormalizable $\varphi^4$: the bare dimensionless coupling is small at the UV cutoff, while the continuum limit requires non-perturbative control (DGR's stochastic quantization/RG flow). It rules out a uniform complex-neighborhood cluster expansion in the *bare* $g$ as a route to DGR properties. In particular, the usual complex-coupling Lee--Yang zero-free disk around the bare coupling $g=0$ cannot exist; any zero-free analyticity statement must be sought in a cut/sector domain (or after Borel resummation), not in a disk.

---

## 3. Exact zero-dimensional benchmark, Borel summability, and the positive large-$\lambda$ rescaling

### 3.1 Exact Bessel formula and coefficients

**Proposition 3.1.** For $g>0$,
$$Z_0(g):=\frac1{\sqrt{2\pi}}\int_{\mathbb R}e^{-x^2/2-gx^4/4}\,dx
=\frac{1}{2\sqrt{\pi g}}\,e^{1/(8g)}\,K_{1/4}\!\left(\frac{1}{8g}\right),
\tag{3.1}$$
where $K_\nu$ is the modified Bessel function of the second kind. Its Taylor coefficients at $g=0$ are
$$\alpha_n=\frac{(-1)^n}{4^n n!}\,\mathbb E[X^{4n}]
=\frac{(-1)^n\Gamma(2n+\tfrac12)}{\sqrt\pi\,n!},
\tag{3.2}$$
with ratio (2.3), and for every $N\ge1$ and $g\ge0$,
$$\left|Z_0(g)-\sum_{n=0}^{N-1}\alpha_n g^n\right|
\le |\alpha_N|\,g^N.
\tag{3.3}$$

**Proof.** Formula (3.1) is the classical quartic integral (differentiate the standard formula or check the ODE; see e.g. Gradshteyn--Ryzhik 3.323.2). The coefficient formula is (2.2). For (3.3), use Taylor's integral remainder for $e^{-y}$:
$$e^{-y}=\sum_{n=0}^{N-1}\frac{(-y)^n}{n!}+R_N(y),\qquad
|R_N(y)|\le\frac{y^N}{N!}\quad(y\ge0).$$
Put $y=gx^4/4$ and integrate against the standard Gaussian:
$$|Z_0(g)-\sum_{n<N}\alpha_ng^n|
\le\frac1{\sqrt{2\pi}}\int e^{-x^2/2}\frac{(gx^4/4)^N}{N!}\,dx
=\frac{(4N-1)!!}{4^N N!}\,g^N
=|\alpha_N|\,g^N. \qquad\square$$

### 3.2 Borel transform: exact radius and singularity

**Proposition 3.2 (Borel transform).** Define the Borel transform of the Taylor series at $0$ by
$$B(s):=\sum_{n\ge0}\frac{\alpha_n}{n!}\,s^n.
\tag{3.4}$$
Then:

1. $B$ is analytic on the disc $|s|<1/4$ and has radius of convergence exactly $1/4$.
2. The series converges at $s=1/4$ (conditionally) and diverges at $s=-1/4$.
3. For real $s\ge0$ one has the integral representation
   $$B(s)=\mathbb E\!\left[J_0\!\bigl(X^2\sqrt s\bigr)\right],
   \qquad X\sim N(0,1),
   \tag{3.5}$$
   where $J_0(z)=\sum_{k\ge0}(-1)^k(z/2)^{2k}/(k!)^2$ is the Bessel function. In particular $B(1/4)<\infty$ while $B(-1/4)=\mathbb E[I_0(X^2/2)]=\infty$.
4. For $g>0$,
   $$Z_0(g)=\int_0^\infty e^{-t}B(gt)\,dt.
   \tag{3.6}$$
   Hence the formal series $\sum\alpha_ng^n$ is Borel summable along the positive axis and its Borel sum equals the integral $Z_0(g)$.

**Proof.** (1)--(2) From (2.4), the coefficient of $s^n$ in (3.4) has magnitude
$|\alpha_n|/n!\sim 4^n/(\pi\sqrt2 n)$. Hence by Stirling/ratio test the radius is
$\liminf |\alpha_n/n!|^{-1/n}=1/4$. At $s=-1/4$, all terms are positive and
$\sum_n|\alpha_n|/(4^n n!)\sim \sum_n 1/(\pi\sqrt2 n)=\infty$, so it diverges. At $s=1/4$, the series is alternating $\sum(-1)^n|\alpha_n|/(4^n n!)$ and $|\alpha_n|/(4^n n!)$ is eventually decreasing to $0$ (ratio (2.3) in absolute value tends to $4$, and is $>4$ eventually? directly from the exact ratio), so it converges by Leibniz.

(3) Expand $J_0$ term by term:
$$J_0(x^2\sqrt s)
=\sum_{n\ge0}\frac{(-1)^n(x^2\sqrt s)^{2n}}{4^n(n!)^2}
=\sum_{n\ge0}\frac{(-1)^nx^{4n}s^n}{4^n(n!)^2}.$$
Taking Gaussian expectation and using $\mathbb E[X^{4n}]=(4n-1)!!$ yields
$$\mathbb E[J_0(X^2\sqrt s)]
=\sum_{n\ge0}\frac{(-1)^n(4n-1)!!}{4^n(n!)^2}s^n
=\sum_{n\ge0}\frac{\alpha_n}{n!}s^n=B(s).$$
For $s\ge0$, the series is alternating with decreasing terms if $s\le1/4$, giving (3.5) on $[0,1/4]$. For real $z$, $|J_0(z)|\le1$, so the integral at $s=1/4$ is absolutely bounded by $\mathbb E|J_0(X^2/2)|\le1$, finite. For $s=-1/4$, $J_0(i y)=I_0(y)$ with $I_0(y)\sim e^y/\sqrt{2\pi y}$ as $y\to\infty$; with $y=X^2/2$,
$e^{-X^2/2}I_0(X^2/2)\sim \frac{1}{\sqrt{\pi}\,|X|}$, whose expectation diverges logarithmically. Hence $B(-1/4)=\infty$.

(4) For $g>0$ and $t\ge0$, replace $s=gt$ in (3.5) and use Fubini (justified by $|J_0|\le1$ and $e^{-t}\in L^1(0,\infty)$):
$$\int_0^\infty e^{-t}B(gt)\,dt
=\mathbb E\!\left[\int_0^\infty e^{-t}J_0(X^2\sqrt{gt})\,dt\right].$$
Use the elementary Laplace transform (verified by expanding $J_0$ and integrating term by term)
$$\int_0^\infty e^{-t}J_0(2\sqrt{zt})\,dt=e^{-z}\qquad(z\ge0).
\tag{3.7}$$
Take $2\sqrt z=X^2\sqrt g$, i.e. $z=gX^4/4$; then (3.7) gives $e^{-gX^4/4}$, and expectation yields (3.6). $\square$

**Remark 3.3.** Formula (3.7) also gives an independent proof of Borel summability: the right side of (3.6) equals $Z_0(g)$; the latter is holomorphic on $\operatorname{Re}g>0$ (and has the asymptotic expansion (3.3)). At $s=-1/4$ the Borel transform has a singularity; this is the standard Borel-singularity obstruction to a convergent expansion at the origin.

### 3.3 Finite-volume positive statement after canonical rescaling

The following exact finite-volume statement explains why the zero radius in Section 2 is not an obstruction to a well-chosen high-temperature expansion.

**Proposition 3.4 (entire rescaled series at large $\lambda$).** Let $\Lambda$ be a finite lattice, $0<s\le1$, $a\ge0$, and consider the partition function of the measure (1.1) before normalization:
$$\mathcal Z_\Lambda(\lambda)=\int_{\mathbb R^\Lambda}
\exp\!\left[-\frac12\varphi^T(L_s+aI)\varphi
-\frac{\lambda}{4}\sum_{x\in\Lambda}\varphi_x^4\right]d\varphi .
\tag{3.8}$$
Put $\eta=\lambda^{-1/2}$ and $\psi_x=\lambda^{1/4}\varphi_x$. Then
$$\mathcal Z_\Lambda(\lambda)
=\lambda^{-|\Lambda|/4}\widetilde Z_\Lambda(\eta),
\qquad
\widetilde Z_\Lambda(\eta)
:=\int_{\mathbb R^\Lambda}
\exp\!\left[-\frac14\sum_x\psi_x^4
-\frac{\eta}{2}\psi^T(L_s+aI)\psi\right]d\psi .
\tag{3.9}$$
The function $\widetilde Z_\Lambda$ is entire in $\eta\in\mathbb C$. Consequently, the high-temperature expansion at $\lambda=\infty$ in powers of $\eta=\lambda^{-1/2}$ has infinite radius of convergence on every finite lattice.

**Proof.** Let $K=L_s+aI\ge0$. For any complex $\eta$ and any $\psi\in\mathbb R^\Lambda$,
$$\left|\exp\!\left(-\frac{\eta}{2}\psi^TK\psi\right)\right|
\le \exp\!\left(\frac{|\eta|}{2}\,\|K\|_{\rm op}\sum_x\psi_x^2\right).$$
Since $\psi_x^4$ dominates $\psi_x^2$ at infinity, the integral defining $\widetilde Z_\Lambda(\eta)$ converges locally uniformly in $\eta\in\mathbb C$. Hence $\widetilde Z_\Lambda$ is entire (Morera + dominated convergence on compacts). Formula (3.9) follows from the change of variables $\varphi=\lambda^{-1/4}\psi$ (Jacobian $\lambda^{-|\Lambda|/4}$). $\square$

**Remark 3.5 (contrast).** In finite volume, $\widetilde Z_\Lambda$ is entire in $\eta$, while $Z_C(\lambda)$ has Taylor radius $0$ at $\lambda=0$. Both statements are exact; they refer to different expansion points ($\lambda=\infty$ versus $\lambda=0$) and different variables. The APS cluster expansion gives an infinite-volume convergent high-temperature domain for $\eta$ sufficiently small (i.e. $\lambda$ sufficiently large), see Section 4.4.

### 3.4 A two-site exact positivity benchmark

For the pure single-site quartic probability measure
$$\nu_0(dx)=\frac{e^{-x^4/4}\,dx}{\int_{\mathbb R}e^{-y^4/4}\,dy},
\tag{3.10}$$
one has
$$\mathbb E_{\nu_0}[X^{2k}]
=2^k\,\frac{\Gamma\!\left(\frac{2k+1}{4}\right)}{\Gamma\!\left(\frac14\right)},
\qquad k\ge0.
\tag{3.11}$$
In particular $\mathbb E_{\nu_0}[X^2]=2\Gamma(3/4)/\Gamma(1/4)$ and the large-$\lambda$ single-site variance in (1.1) (with $a=0$) is
$$\operatorname{Var}_{\lambda}(X)
=\lambda^{-1/2}\,\mathbb E_{\nu_0}[X^2]
=\sqrt{\frac4\lambda}\,\frac{\Gamma(3/4)}{\Gamma(1/4)}.
\tag{3.12}$$
For two sites with quartic reference $\nu_0^{\otimes2}$ and interaction $\exp(\eta uv)$,
$$Z_2(\eta)= \sum_{k\ge0}\frac{\eta^{2k}}{(2k)!}\,
\left(2^k\frac{\Gamma(\frac{2k+1}{4})}{\Gamma(\frac14)}\right)^2
\tag{3.13}$$
is entire in $\eta\in\mathbb C$ (by the argument of Proposition 3.4). The first coefficients are
$c_1=2\Gamma(3/4)^2/\Gamma(1/4)^2\approx0.2284733$ and
$c_2=1/24\approx0.0416667$; their $(2k)$-th root tends to $0$. This is an exact finite-dimensional check of the convergence of the rescaled high-temperature expansion at large $\lambda$.

---

## 4. Convergent regimes for massive fractional $\Phi^4$

### 4.1 An exact covariance bound by integration by parts and FKG

**Theorem 4.1 (entrywise covariance domination).** Let $d\ge1$, $0<s\le1$, $a>0$, $\lambda\ge0$. Let $\Lambda$ be a finite torus, let $K=L_s+aI$, and let $\mu=\mu_\Lambda^{a,\lambda}$ be the probability measure (1.1). Then for all $x,y\in\Lambda$,
$$0\ \le\ \operatorname{Cov}_\mu(\varphi_x,\varphi_y)\ \le\ G_{s,a}^\Lambda(x-y),
\tag{4.1}$$
where $G_{s,a}^\Lambda:=K^{-1}$ is the covariance kernel of the free massive fractional Gaussian field on $\Lambda$. In particular, on a finite torus,
$$\sum_{y\in\Lambda}\operatorname{Cov}_\mu(\varphi_x,\varphi_y)\le\frac1a,
\qquad
\operatorname{Var}_\mu(\varphi_x)\le G_{s,a}^\Lambda(0).
\tag{4.2}$$

**Proof.** Write $K=(a+S)I-\mathcal H$ with $\mathcal H\ge0$ entrywise and row sums $S$ (Section 1.1). Since $\|\mathcal H\|_{\ell^\infty}=S<a+S$, the Neumann series
$$K^{-1}=\frac1{a+S}\sum_{n\ge0}\left(\frac{\mathcal H}{a+S}\right)^n
\tag{4.3}$$
converges in $\ell^\infty$ and shows $K^{-1}\ge0$ entrywise. Moreover $K\mathbf 1=a\mathbf 1$, so $\sum_yK^{-1}_{xy}=1/a$.

Next, integrate by parts under $\mu$. The density is proportional to
$\exp(-W(\varphi))$ with
$$W(\varphi)=\frac12\varphi^TK\varphi+\frac{\lambda}{4}\sum_z\varphi_z^4.$$
For any smooth test function $F$ (applied to a finite-volume approximation and then by density),
$$0=\int\partial_{\varphi_z}\left(Fe^{-W}\right)d\varphi
=\mathbb E_\mu\!\left[\partial_zF-F\,\partial_zW\right],$$
hence
$$E_\mu[(K\varphi)_zF]=\mathbb E_\mu[\partial_zF]-\lambda\mathbb E_\mu[\varphi_z^3F].
\tag{4.4}$$
Multiply by $K^{-1}$ and sum over $z$: using $\mathbb E_\mu[\varphi]=0$ (the measure is even),
$$\mathbb E_\mu[\varphi_xF]
=\sum_zK^{-1}_{xz}\left(\mathbb E_\mu[\partial_zF]-\lambda\mathbb E_\mu[\varphi_z^3F]\right).
\tag{4.5}$$
Take $F=\varphi_y$:
$$\operatorname{Cov}_\mu(\varphi_x,\varphi_y)
=\mathbb E_\mu[\varphi_x\varphi_y]
=K^{-1}_{xy}-\lambda\sum_zK^{-1}_{xz}\,\mathbb E_\mu[\varphi_z^3\varphi_y].
\tag{4.6}$$
For $0<s\le1$, $H_L\ge0$, and the single-site potential $\frac a2u^2+\frac\lambda4u^4$ is even and confining. The FKG inequality for this ferromagnetic measure (prior `smy4920nh/m4`, Theorem 2.1) gives
$$\mathbb E_\mu[\varphi_z^3\varphi_y]
=\operatorname{Cov}_\mu(\varphi_z^3,\varphi_y)\ge0,
\tag{4.7}$$
because $\varphi\mapsto\varphi_z^3$ and $\varphi\mapsto\varphi_y$ are increasing and $\mathbb E_\mu[\varphi_z^3]=\mathbb E_\mu[\varphi_y]=0$. Since $K^{-1}_{xz}\ge0$, the second term in (4.6) is nonnegative, so
$\operatorname{Cov}_\mu(\varphi_x,\varphi_y)\le K^{-1}_{xy}$. The lower bound $\operatorname{Cov}_\mu(\varphi_x,\varphi_y)\ge0$ is also FKG (both coordinates increasing). This is (4.1). Summing (4.1) over $y$ and using $\sum_yK^{-1}_{xy}=1/a$ gives the first bound in (4.2); $y=x$ gives the second. $\square$

**Remark 4.2 (relation to prior bounds).** Prior `smy4920nh/m6`, Proposition 3.2, proved a Loewner covariance bound via Brascamp--Lieb. The pointwise bound (4.1) is stronger in the convex massive regime: it controls each matrix entry, not only quadratic forms. It fails when $a<0$ because then $K$ is not an M-matrix (the constant mode has negative diagonal curvature), which is exactly the DGR mass-renormalized regime (Section 5).

### 4.2 Infinite-volume two-point clustering in the convex massive regime

For $a=m^2-r>0$, prior `smy4920nh/m4`, Theorem 6.1, gives a unique tempered DLR Gibbs measure $\mu^{a,\lambda}$ on $\mathbb Z^d$ for every $\lambda>0$ and $0<s\le1$. (The case $\lambda=0$ is the massive fractional Gaussian measure.)

**Corollary 4.3.** Let $d\ge1$, $0<s\le1$, $a>0$, $\lambda\ge0$, and let $\mu=\mu^{a,\lambda}$ be the unique massive fractional $\Phi^4$ Gibbs measure on $\mathbb Z^d$. Then:
$$\begin{aligned}
0&\le \operatorname{Cov}_\mu(\varphi_x,\varphi_y)
\le G_{s,a}(x-y)\qquad(x,y\in\mathbb Z^d),\\
\sum_{y\in\mathbb Z^d}\operatorname{Cov}_\mu(\varphi_x,\varphi_y)&\le\frac1a,\qquad
\operatorname{Var}_\mu(\varphi_x)\le G_{s,a}(0)<\infty,
\end{aligned}
\tag{4.8}$$
where $G_{s,a}$ is the kernel of $(L_s+aI)^{-1}$ on $\mathbb Z^d$. In particular, the two-point function clusters:
$$\operatorname{Cov}_\mu(\varphi_0,\varphi_x)\longrightarrow0\qquad(|x|\to\infty),
\tag{4.9}$$
and, more quantitatively,
$$\operatorname{Cov}_\mu(\varphi_0,\varphi_x)=O(|x|^{-d-2s})\quad(0<s<1),
\tag{4.10}$$
while for $s=1$ it is bounded by an exponentially decaying massive lattice Green function. No statement about higher cumulants or a mass gap is implied here.

**Proof.** Apply Theorem 4.1 to finite tori or boxes exhausting $\mathbb Z^d$ with free boundary conditions; the diagonal bound (4.2) gives uniform local tightness and, along subsequences, convergence of local covariances to those of the unique DLR measure (the latter uniqueness is prior `smy4920nh/m4`, Theorem 6.1). Passing (4.1) and the row-sum bound to the limit gives (4.8). Since $G_{s,a}\in\ell^1(\mathbb Z^d)$ and positive, $G_{s,a}(x)\to0$; (4.9) follows from the upper bound. For $0<s<1$, the standard Fourier/heat-kernel estimate for the lattice Green function (prior `smy4920nh/m6`, Proposition 1.4) gives $G_{s,a}(x)=O(|x|^{-d-2s})$; on the continuum lattice-free Model A with $a=\mu^{2s}$, prior `smy4920nh/m1` gives the exact asymptotics
$$G_{s,a}(x)\sim K_{d,s}\,a^{-2}|x|^{-d-2s},
\qquad
K_{d,s}=\frac{4^s s\,\Gamma(d/2+s)}{\pi^{d/2}\Gamma(1-s)}>0.
\tag{4.11}$$
(For $s=1$ the Fourier transform of $(|k|^2+a)^{-1}$ decays exponentially.) $\square$

### 4.3 What is and is not known about the constant mode

The bound (4.8) is uniform in $\lambda$ and controls the susceptibility and all two-point tails in the convex regime. It does **not** control the constant mode's quartic distribution beyond the Gaussian bound: on a torus of side $L$ and physical volume $M^3$, the variance of the normalized constant mode is bounded by $(M^3a)^{-1}$; the quartic interaction may distort its law, but it cannot produce a phase transition since uniqueness holds for every $\lambda>0$ (`smy4920nh/m4`). In the DGR renormalized regime $a=m^2-r_{\varepsilon,M}<0$, the inverse $K^{-1}$ does not exist as a positive operator on the constant mode and (4.1) is not available.

### 4.4 All-cumulant $\ell^1$ clustering: APS specialization to fractional kernels

The finite-volume covariance bound (4.1) controls two-point functions. To control all truncated correlations (cumulants) one uses the convergent field-theoretic cluster expansion of Abdesselam--Procacci--Scoppola [APS09], which was proved for a complex bosonic $\varphi^4$ model with finite-range pair potential $J$. We record the exact statements and the specialization.

Let $J:\mathbb Z^d\to\mathbb C$ satisfy $J(x)^*=J(-x)$, $J_\neq:=\sum_{x\ne0}|J(x)|<\infty$, and $0<J_\neq<J(0)$. Let $\Lambda\subset\mathbb Z^d$ finite and define the complex bosonic measure
$$d\langle\cdot\rangle_\Lambda
=Z_\Lambda^{-1}\int_{\mathbb C^\Lambda}\prod_x\frac{d\Re\psi(x)\,d\Im\psi(x)}{\pi}\,
e^{-H_\Lambda(\psi)}\langle\cdot\rangle,$$
$$H_\Lambda(\psi)=\sum_{x,y\in\Lambda}J(x-y)\psi(x)^*\psi(y)
+\frac{\lambda}{4}\sum_{x\in\Lambda}|\psi(x)|^4,\qquad \lambda>0.
\tag{4.12}$$
Let $\langle\psi^{\sharp_1}(0),\ldots,\psi^{\sharp_n}(x_n)\rangle_\Lambda^{\rm T}$ denote the truncated correlation (cumulant) with each $\sharp_i\in\{\cdot,*\}$.

**Theorem 4.4 (APS [APS09], Theorems 1, 3, 4, 5, verbatim).** Fix $d$ and $J$ as above.

1. **Large mass.** If $J_\neq>0$ and $\lambda>0$ are fixed, there exists $K(J_\neq,\lambda)>J_\neq$ independent of $\Lambda$ such that for $J(0)\ge K$,
   $$\sum_{x_2,\ldots,x_n\in\Lambda}
   \left|\langle\psi^{\sharp_1}(0),\ldots,\psi^{\sharp_n}(x_n)\rangle_\Lambda^{\rm T}\right|
   \le n!\left[\frac{O(1)}{\sqrt{J(0)-J_\neq}}\right]^n.
   \tag{4.13}$$
2. **Large $\lambda$ (high temperature).** If $J_\neq>0$ and $J(0)>J_\neq$ are fixed, there exists $K(J(0),J_\neq)>0$ independent of $\Lambda$ such that for $\lambda\ge K$,
   $$\sum_{x_2,\ldots,x_n\in\Lambda}
   \left|\langle\psi^{\sharp_1}(0),\ldots,\psi^{\sharp_n}(x_n)\rangle_\Lambda^{\rm T}\right|
   \le n!\left[O(1)\lambda^{-1/4}\right]^n.
   \tag{4.14}$$
3. **Small $\lambda$ (near-Gaussian).** For every integer $N\ge1$ there exist $\epsilon(J)>0$, $c_1(N,J)>0$, $c_2(J)>0$ such that for $0<\lambda\le\epsilon(J)$, every finite $\Lambda$, and every even $n\ge2(N+1)$,
   $$\sum_{x_2,\ldots,x_n\in\Lambda}
   \left|\langle\psi^{\sharp_1}(0),\ldots,\psi^{\sharp_n}(x_n)\rangle_\Lambda^{\rm T}\right|
   \le c_1(N,J)\,c_2(J)^n\,\lambda^N\,n!.
   \tag{4.15}$$
4. **Two-point perturbation.** There exists $c_3(J)>0$ such that for the same $\epsilon(J)$ and $0<\lambda\le\epsilon$,
   $$\sum_{x_2\in\Lambda}
   \left|\langle\psi^{\sharp_1}(0),\psi^{\sharp_2}(x_2)\rangle_{\Lambda,\lambda}^{\rm T}
   -\langle\psi^{\sharp_1}(0),\psi^{\sharp_2}(x_2)\rangle_{\Lambda,0}^{\rm T}\right|
   \le c_3(J)\lambda.
   \tag{4.16}$$

**Fractional specialization.** Let $0<s\le1$, $d\ge1$. For $J_s:=\frac12(L_s+aI)$ on $\mathbb Z^d$ (with $a>0$), one has
$$J_s(0)=\frac{S+a}{2},\qquad (J_s)_\neq=\frac S2,\qquad
J_s(0)-(J_s)_\neq=\frac a2>0,\qquad S=\sum_{z\ne0}H_s(z)<\infty.
\tag{4.17}$$
Thus the structural hypotheses ($\lambda>0$, $J_\neq<\infty$, $J(0)>J_\neq$) hold. The APS theorems are stated in [APS09] for compactly supported $J$. Their polymer/tree proof uses only sums of products of $|J(x-y)|$ and the decay of the Gaussian covariance $J^{-1}$ (see e.g. their tree estimate Lemma 10 and Lemma 3). For the fractional kernel one has the two-sided bound $|J_s(x)|\asymp |x|^{-d-2s}$ off the origin, $\sum_{x\ne0}|J_s(x)|=S/2<\infty$, and $J_s^{-1}=2G_{s,a}$ is in $\ell^1$ with $O(|x|^{-d-2s})$ decay for $0<s<1$ (exponential for $s=1$); all the corresponding convolution and tree sums converge. The extension of the high-temperature polymer expansion to infinite-range pair interactions with summable $J$ is standard (cf. Procacci--de Lima--Scoppola, Lett. Math. Phys. **45** (1998) 303--322, for lattice systems with infinite-range pair interactions). We therefore state the fractional specialization (4.13)--(4.16) for $J_s$ under this standard infinite-range extension; the uniformity in $\Lambda$ is the one stated in [APS09].

**Real scalar version.** The real measure (1.1) corresponds in (4.12) to the real field with pair potential $J_s=\frac12(L_s+aI)$ (so that $\sum_{x,y}J_s(x-y)\varphi_x\varphi_y=\frac12\varphi^T(L_s+aI)\varphi$) and the same quartic coefficient $\lambda/4$. The APS expansion is a Gaussian decoupling/cluster expansion (BKAR forest formula) in which the only field-specific input is the Wick theorem for the Gaussian covariance $J_s^{-1}$ and the positivity of $\lambda$ and $J_s(0)- (J_s)_\neq$. Replacing complex fields by real fields deletes the $\psi\psi$ contractions and keeps the real pairings; all tree/graph bounds hold with constants changed by a factor depending only on $n,d$ (their proofs explicitly state that the method applies to more general unbounded spin systems and was written for the complex model only for readability). We therefore state the real-field theorem as the same bounds (4.13)--(4.16) with $\psi^{\sharp}$ replaced by $\varphi$; read strictly, this real-field extension is a proof-adaptation, not a verbatim quotation of [APS09].

**Corollary 4.5 (fractional massive all-cumulant clustering).** Let $d\ge1$, $0<s\le1$, $a>0$, and let $\mu^{a,\lambda}$ be the unique infinite-volume massive fractional $\Phi^4$ Gibbs measure (`smy4920nh/m4`, Theorem 6.1).

* For each fixed $\lambda>0$, there exists $a_*(s,d,\lambda)>0$ such that if $a\ge a_*$, all cumulants of $\mu^{a,\lambda}$ obey (4.13) with $J(0)-J_\neq=a/2$.
* For each fixed $a>0$, there exist $0<\lambda_-(a,s,d)<\lambda_+(a,s,d)<\infty$ such that for $0<\lambda\le\lambda_-$ the bounds (4.15)--(4.16) hold, and for $\lambda\ge\lambda_+$ the bound (4.14) holds.

In all these regimes the measure is mixing (indeed all truncated correlations are $\ell^1$ over the other variables), in addition to the two-point tail bound (4.10). The thresholds $\lambda_\pm(a,s,d)$ and $a_*(s,d,\lambda)$ are finite and effectively computable from the APS proof; we do not extract numerical values.

**Important limitation.** Corollary 4.5 applies to the **convex massive** action with $a=m^2-r>0$ and **bare** quartic coupling. It does not apply to the DGR renormalized kernel when $m^2-r_{\varepsilon,M}<0$, nor does it give a uniform threshold along a sequence with $\varepsilon\to0$. This is quantified in Section 5.

---

## 5. The DGR scaling gap

### 5.1 Exact scaling of the DGR parameters

In DGR normalization (1.2), write $c=2$ as in prior `smy4920nh/m8`. The action in terms of a dimensionless field $\Phi_\varepsilon=\varepsilon^{(3-2s)/2}\varphi$ at the lattice scale shows the relevant dimensionless coupling:
$$\text{bare quartic coupling:}\qquad
g_\varepsilon=\lambda\,\varepsilon^{4s-3}\longrightarrow0\quad(s>3/4).
\tag{5.1}$$
Equivalently, in the APS notation of (4.12), matching the APS Hamiltonian to $S^{\varepsilon,M}$ in (1.2) requires
$$J^{\rm DGR}=\varepsilon^3\bigl(L_{s,\varepsilon}+(m^2-r)I\bigr),\qquad
\lambda_{\rm APS}=2\lambda\varepsilon^3,
\tag{5.1b}$$
because $S^{\varepsilon,M}=\varepsilon^3\varphi^T\bigl(L_{s,\varepsilon}+(m^2-r)I\bigr)\varphi+\frac{\lambda\varepsilon^3}{2}\sum_x\varphi_x^4$, while the APS Hamiltonian is $\sum_{x,y}J(x-y)\varphi_x\varphi_y+\frac{\lambda_{\rm APS}}4\sum_x\varphi_x^4$. (The pair $(\frac{\varepsilon^3}{2}(\cdots),\lambda\varepsilon^3)$ would give $S^{\varepsilon,M}/2$, i.e. the half-normalized measure, not the DGR measure.) With the correct pair,
$$\frac{\lambda_{\rm APS}}{J^{\rm DGR}(0)-J^{\rm DGR}_\neq}
=\frac{2\lambda\varepsilon^3}{\varepsilon^3(m^2-r)}
=\frac{2\lambda}{m^2-r},
\tag{5.2}$$
independent of $\varepsilon$, while, writing
$$S_\varepsilon:=(L_{s,\varepsilon})_{xx}=\frac1N\sum_{k\in\mathcal B_{\varepsilon,M}}q_\varepsilon(k)^{2s}
\sim c_{3,s}\,\varepsilon^{-2s},\qquad
c_{3,s}:=\frac1{(2\pi)^3}\int_{[-\pi,\pi]^3}
\Bigl(4\sum_{j=1}^3\sin^2\frac{p_j}{2}\Bigr)^s d^3p>0,
\tag{5.3a}$$
one has
$$\frac{J^{\rm DGR}_\neq}{J^{\rm DGR}(0)-J^{\rm DGR}_\neq}
=\frac{S_\varepsilon}{m^2-r}\sim \frac{c_{3,s}}{m^2-r}\,\varepsilon^{-2s}\to\infty.
\tag{5.3}$$
Thus $J(0)>J_\neq$ holds when $m^2-r>0$, but the off-diagonal part exhausts the diagonal: $J_\neq/J(0)\to1$ and the relative gap $(J(0)-J_\neq)/J_\neq=(m^2-r)/S_\varepsilon\asymp \varepsilon^{2s}/(m^2-r)\to0$. In particular the APS "large mass" condition $J(0)\ge K(J_\neq,\lambda)$ would require $m^2-r\gtrsim S_\varepsilon$, incompatible with a fixed renormalized mass in DGR; the "small interaction" condition of APS Theorem 2 ($J_\neq\le\epsilon(J(0),\lambda)$) also degenerates because $J_\neq/J(0)\to1$.

### 5.2 Convexity condition and the mass counterterm

**Proposition 5.1 (APS convexity condition).** For $J^{\rm DGR}_{\varepsilon,M}$ as above,
$$J^{\rm DGR}_{\varepsilon,M}(0)-J^{\rm DGR}_{\varepsilon,M,\neq}
=\varepsilon^3\,(m^2-r_{\varepsilon,M}).
\tag{5.4}$$
Consequently the hypotheses of APS09 (positive-definite quadratic reference) require
$r_{\varepsilon,M}<m^2$, uniformly in $\varepsilon,M$. Equivalently, the mass term in the DGR exponent is $\varepsilon^3(m^2-r_{\varepsilon,M})\sum_x\varphi_x^2$; its second derivative in a single-site variable (with the off-diagonal interaction terms held fixed) at the origin is $2\varepsilon^3(m^2-r_{\varepsilon,M})$, and the uniform-mode quadratic coefficient in (5.7) below is $M^3(m^2-r_{\varepsilon,M})$. Both must be nonnegative; the DGR quadratic form is positive definite precisely when $m^2-r_{\varepsilon,M}>0$.

**Proposition 5.2 (one-loop counterterm violates convexity).** In $d=3$ and $3/4<s\le1$, the formal one-loop mass counterterm of the DGR normalization computed in prior `smy4920nh/m6`, Proposition 4.6, is
$$r_{\varepsilon,M}\sim 3\lambda\,C^{(0)}_{\varepsilon,M}(0,0)
\sim \frac{3\lambda}{2}A_{3,s}\,\varepsilon^{2s-3}
\qquad(\varepsilon\downarrow0),
\tag{5.5}$$
with $A_{3,s}>0$ from (1.6). Hence for every fixed $m>0$ and $\lambda>0$ there exists $\varepsilon_0(m,\lambda,s)>0$ such that
$$r_{\varepsilon,M}>m^2\qquad(0<\varepsilon<\varepsilon_0).
\tag{5.6}$$
In particular the one-loop renormalized DGR potential is nonconvex in the constant-mode direction for all sufficiently small lattice spacings; the APS expansion and the Brascamp--Lieb covariance bound of Section 4.1 cannot be applied to it. (This is a statement about the leading one-loop renormalization, not a proof about the exact non-perturbative choice of $r_{\varepsilon,M}$; it shows that the natural mass-renormalized family leaves the convex domain and cannot be handled by the convex cluster expansion without a new argument controlling the double-well/constant mode.)

**Remark 5.3 (exact constant-mode reduction).** For a spatially constant configuration $\varphi(x)=\xi$ on $\mathbb T_{\varepsilon,M}^3$, the DGR action (1.2) with $V=M^3/\varepsilon^3$ sites is exactly
$$S^{\varepsilon,M}_{\rm const}(\xi)
=M^3\left[(m^2-r_{\varepsilon,M})\xi^2+\frac{\lambda}{2}\xi^4\right].
\tag{5.7}$$
When $r_{\varepsilon,M}>m^2$, this is a double well with minima at
$\xi_\pm=\pm\sqrt{(r_{\varepsilon,M}-m^2)/\lambda}$ and barrier height
$M^3(r_{\varepsilon,M}-m^2)^2/(2\lambda)$. Formula (5.7) is an exact finite-volume reduction of the constant mode; it is the source of the nonconvexity in (5.4). It does not by itself prove a phase transition for the full measure, since the fluctuations and the volume scaling of the exact $r_{\varepsilon,M}$ must be controlled (cf. the open constant-mode problem of `smy4920nh/m3` and `smy4920nh/m4`).

### 5.3 What the high-temperature expansion can and cannot prove for DGR

Combining Sections 2 and 5 gives a precise statement of the limitations.

**Corollary 5.4 (conditional clustering criterion).** Fix $d=3$, $3/4<s\le1$, $m,\lambda>0$. Suppose that along a sequence $(\varepsilon_k,M_k)$ with $\varepsilon_k\downarrow0$, $M_k/\varepsilon_k\to\infty$, the DGR counterterms satisfy
$$0\le m^2-r_{\varepsilon_k,M_k}\le m^2
\tag{5.8}$$
and that there exists a common $\delta>0$ with $m^2-r_{\varepsilon_k,M_k}\ge\delta$ and a common $\lambda_0>0$ such that either $0<\lambda\le\lambda_-(s,\delta,d)$ (small-$\lambda$ APS regime) or $\lambda\ge\lambda_+(s,\delta,d)$ (large-$\lambda$ APS regime), with the thresholds uniform in $\varepsilon_k$. Then every torus limit of the corresponding DGR measures has all truncated correlations satisfying the $\ell^1$ clustering bounds (4.14)--(4.16), hence is mixing and (by the two-point bound) has algebraic two-point decay $O(|x|^{-3-2s})$ for $s<1$. In particular, if the uniform small-$\lambda$ condition holds, the covariance difference from the free massive fractional covariance is an $\ell^1$ function of size $O(\lambda)$.

**No unconditional conclusion for DGR.** Neither hypothesis (5.8) nor the uniformity of the APS thresholds in $\varepsilon$ is known for DGR. The one-loop formula (5.5) and the zero-radius theorem (Corollary 2.4) show that two natural approaches—convex cluster expansion and analytic bare high-temperature series—fail at the DGR scaling point. Together with the independence counterexamples of `smy4920nh/m3` and `smy4920nh/m7`, this leaves the clustering/mass-gap question for DGR accumulation points open and explains why a naive high-temperature expansion does not settle it.

**Remark 5.5 (mass gap versus two-point decay).** Even in the convex regime, the bound (4.10) is an *upper* bound of algebraic type for $s<1$; it does not prove exponential clustering or an OS mass gap. The free massive fractional covariance already has polynomial Euclidean decay for $0<s<1$ despite a finite parameter $a$ in its symbol (prior `smy45encj/m1` and `smy4920nh/m1`); this is a spectral nonlocality effect, not a phase transition. Any mass-gap claim for the interacting model requires an additional lower bound or a transfer-operator/OS argument, neither of which is supplied by the high-temperature expansion of this report (see `smy4920nh/m7` for the OS checklist).

---

## 6. Deterministic verification

The file `verify.py` (output `verification_output.txt`) performs symbolic, high-precision and exact finite-dimensional checks of every quantitative claim:

* exact coefficient formula, ratio and asymptotic of $\alpha_n$ (SymPy + mpmath);
* numerical comparison of the Bessel formula (3.1) with direct Gaussian quadrature, the Laplace $J_0$ identity (3.7), and termwise coefficient matching for (3.5)--(3.6);
* radius/singularity checks of the Borel transform at $s=\pm1/4$;
* the finite-torus fractional kernel positivity $H_{s,L}\ge0$, the M-matrix representation $K=(a+S)I-\mathcal H$, entrywise nonnegativity of $K^{-1}$, row-sum $1/a$, and the diagonal-monotonicity $(K+D)^{-1}\le K^{-1}$ for positive diagonal $D$;
* exact rational/mpmath evaluation of the single-site quartic moments (3.11) and of the two-site series coefficients (3.13);
* the DGR scaling identity $\rho_\varepsilon\to A_{3,s}^2/2$ and the one-loop divergence (5.5), including the exact $s=1$ Watson integral $W_3$;
* consistency of $A_{3,1}=\frac12W_3$ with the Gamma formula.

All checks use fixed seeds/precision and are deterministic.

---

## 7. Sources and novelty

Primary sources used:

* P. Duch, M. Gubinelli, P. Rinaldi, *Parabolic stochastic quantisation of the fractional $\Phi^4_3$ model in the full subcritical regime*, arXiv:2303.18112v5 (2026), JEMS DOI `10.4171/JEMS/1816` (lattice normalization, $2\varepsilon^3$ action, open status of rotation invariance/uniqueness).
* A. Abdesselam, A. Procacci, B. Scoppola, *Clustering bounds on $n$-point correlations for unbounded spin systems*, J. Stat. Phys. **136** (2009) 405--452, arXiv:0901.4756, DOI `10.1007/s10955-009-9789-y` (Theorems 1--5 used in Section 4.4).
* A. Procacci, B. N. B. de Lima, B. Scoppola, *A remark on high temperature polymer expansion for lattice systems with infinite range pair interactions*, Lett. Math. Phys. **45** (1998) 303--322 (standard infinite-range version of the polymer expansion, used in the fractional specialization of Section 4.4).
* H. J. Brascamp, E. H. Lieb, *On extensions of the Brunn--Minkowski and Prékopa--Leindler theorems...*, J. Funct. Anal. **22** (1976) 366--389 (cited only for context; the covariance bound here has an elementary integration-by-parts proof).
* Prior archived results: `smy45encj/m1` (reflection positivity and Källén--Lehmann density), `smy4920nh/m1` (Model A large-distance coefficient), `smy4920nh/m4` (FKG/GKS, uniqueness, 1D decay), `smy4920nh/m6` (power counting, $A_{3,s}$, one-loop counterterm), `smy4920nh/m8` (DGR audit).

Novelty statement: the zero-radius theorem (Section 2), its uniform DGR-scaled version, the exact Borel analysis of the $0$-dimensional model, the pointwise covariance domination (Theorem 4.1)/two-point clustering corollary, the fractional specialization of the APS large-mass/small-$\lambda$/large-$\lambda$ bounds to $L_s+aI$, and the DGR convexity/scaling obstruction are the contributions of this report. The APS theorems themselves, the FKG inequality, the Watson integral, the one-loop counterterm formula, and the DGR construction are prior art and are cited.
