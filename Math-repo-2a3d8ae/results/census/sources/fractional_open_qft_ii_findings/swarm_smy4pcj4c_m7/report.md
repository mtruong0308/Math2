# Haar $O(3)$-symmetrization, reflection-positivity loss, and sharp moment/orientational-universality obstructions for fractional $\Phi^4_3$ accumulation points

**Member:** `m7` (direction `d9`, swarm `smy4pcj4c`)  
**Deliverables:** this `report.md`, deterministic `verify.py`, saved `verify_output.txt`, and `sources.md`.

---

## Abstract

We study route (A), continuous $O(3)$ rotation invariance of accumulation points of the Duch--Gubinelli--Rinaldi (DGR) fractional $\Phi^4_3$ lattice measures, through the operation of Haar rotation symmetrization. The prior volumes already prove $B_3$ symmetry, reflection positivity in coordinate hyperplanes, quartic exponential tails, tightness, non-Gaussianity of accumulation points, finite-jet invisibility, and the free Gaussian orientational universality. This report adds five exact results, one exact non-Gaussianity-erasure witness, and one exact Gaussian reflection-positivity counterexample; none of them proves $O(3)$ invariance of the DGR accumulation points.

1. **Symmetrization algebra (Theorems 1.2--1.3).** For any tight DGR sequence $(\mu_n)$ with accumulation set $\mathcal A$, the Haar-averaged sequence $\bar\mu_n=\int_{O(3)}R_*\mu_n\,dR$ is tight, and its accumulation set is exactly
   $$\bar{\mathcal A}=\Bigl\{\bar\mu:=\int_{O(3)}R_*\mu\,dR:\ \mu\in\mathcal A\Bigr\}.$$
   Every $\bar\mu$ is translation- and $O(3)$-invariant and satisfies the same DGR quartic exponential bound (same constants). If $\mu\ne\delta_0$, then $\bar\mu\ne\delta_0$; since a Gaussian satisfying the DGR quartic bound must be $\delta_0$ (prior Gaussian-tail lemma), every non-$\delta_0$ DGR accumulation point has a non-Gaussian Haar average. Thus non-Gaussianity survives Haar symmetrization **inside the DGR tail class**, although it does not survive in general (Theorem 3.2).

2. **Haar and finite-rotation averaging do not preserve reflection positivity (Theorems 2.4 and 2.6).** We give an exact two-dimensional Gaussian counterexample: the $B_2$-invariant, translation-invariant Gaussian field with spectral density $\widehat C(p)=[(1+p_1^2)(1+p_2^2)]^{-1}$ (covariance $\frac14e^{-|x_1|-|x_2|}$) is reflection positive in both coordinate hyperplanes. Its Haar $O(2)$-average is a non-Gaussian mixture whose averaged covariance $\bar C$ has isotropic spectral density
   $$g(s)=\frac{1}{(1+s/2)\sqrt{1+s}},\qquad s=|p|^2.$$
   The **Gaussian measure $\gamma_{\bar C}$ with covariance $\bar C$** (not the Haar average itself) is not reflection positive: $g$ is not a Stieltjes function (at $z=-10+5i$, $\operatorname{Im}g(z)>0$, contradicting the Stieltjes/Pick sign $\operatorname{Im}\le0$). By the covariance consequence of reflection positivity (Lemma 2.2), no measure with covariance $\bar C$ — in particular the actual Haar mixture — is reflection positive. In $d=3$ we give an exact finite-rotation version: the covariance spectral density $\widehat C_\diamond(p)=\frac1{48}\sum_{B\in B_3}\widehat C_0(RBp)$, with $\widehat C_0(p)=\prod_j(1+p_j^2)^{-1}$ and $R$ a $45^\circ$ rotation about the $x_3$-axis, is the covariance of the $48$-fold mixture of rotated product Gaussians; the Gaussian $\gamma_\diamond$ with spectral density $\widehat C_\diamond$ fails the Stieltjes criterion in the $x_3=0$ hyperplane: at $p_1=p_2=\frac12$, $p_3^2=-3+\frac i2$,
   $$\widehat C_\diamond\Bigl(\frac12,\frac12,\sqrt{-3+\tfrac i2}\Bigr)=\frac{1127216}{2454885}+i\,\frac{91612}{490977}.$$
   The positive imaginary part violates the Stieltjes/Pick sign (and persists on an open set of transverse momenta), so $\gamma_\diamond$ is not reflection positive; by Lemma 2.2 neither is the actual $B_3$-invariant mixture. A full Haar $O(3)$-average has averaged covariance with radial spectral density $g_3$, whose associated Gaussian fails the same Stieltjes test numerically ($\operatorname{Im}g_3(-10+5i)\approx0.051565>0$). Therefore the $O(3)$-averaged DGR limits are not automatically reflection positive.

3. **Sharp $h_4$ bounds and a Haar-erasure witness (Theorems 3.1--3.2).** For every $x\in\mathbb R^3$,
   $$-\frac4{15}\le \frac{h_4(x)}{|x|^4}:=\frac{\sum_i x_i^4-\frac35|x|^4}{|x|^4}\le \frac25,$$
   with both endpoints attained (coordinate axes; body diagonals). Let $U$ be uniform on the eight cube vertices $\{\pm1\}^3$, $Z\sim N(0,I_3)$, and
   $$X:=\frac{|Z|}{\sqrt3}\,U.$$
   Then the law of $X$ is $B_3$-invariant, has covariance $I_3$, satisfies $\mathbb E[h_4(X)]=-4$ (ratio $-4/15$, the sharp lower endpoint), and has fourth cumulants $\kappa_{iiii}=-4/3$, $\kappa_{iijj}=2/3$. Nevertheless its Haar $O(3)$-average is exactly the standard Gaussian $N(0,I_3)$, and the radial distribution of $X$ already equals that of $N(0,I_3)$. Thus $B_3$ invariance plus isotropic covariance does not force the $h_4$ channel to vanish, and Haar averaging can erase all anisotropic non-Gaussianity in an orthogonal representation. This example necessarily violates the DGR quartic bound (Gaussian radial tail), consistent with item 1.

4. **Orientational universality and shared accumulation points (Theorem 4.2).** Let $\mathcal A_R=R_*\mathcal A$ be the accumulation set of the rotated-lattice DGR family. Every element of $\mathcal A$ is $B_3$-invariant. If $R\in O(3)\setminus B_3$, then **any common accumulation point $\mu\in\mathcal A\cap\mathcal A_R$ is automatically $O(3)$-invariant**. Consequently:
   - if $\mathcal A=\mathcal A_R$ as sets for one $R\notin B_3$, then every accumulation point in $\mathcal A$ is $O(3)$-invariant (no uniqueness of the accumulation point is needed);
   - if $\mu\in\mathcal A$ is not $O(3)$-invariant, then $\mu\notin\mathcal A_R$ for every $R\notin B_3$;
   - if $\mathcal A=\{\mu\}$ is a singleton, then $\mu$ is $O(3)$-invariant iff $\mathcal A_R=\mathcal A$ for one (equivalently all) $R$.
   The proof uses the prior maximality theorem for closed overgroups of $B_3$ and the fact that the normalizer of $B_3$ in $O(3)$ is $B_3$.

5. **Subgroup averages and what is open.** Averaging only over a compact subgroup preserving a hyperplane preserves reflection positivity in that hyperplane, but does not give $O(3)$ invariance. We do not prove rotation invariance, uniqueness, clustering, or a mass gap for the DGR accumulation points; we isolate exactly which symmetrization and universality statements are valid.

---

## 0. Setting and prior results

Let $\varepsilon_n\downarrow0$ and let $\mu_{\varepsilon_n,M_n}$ be the DGR fractional $\Phi^4_3$ lattice measures on the $3$-dimensional tori, embedded in $\mathcal S'(\mathbb R^3)$ as in Duch--Gubinelli--Rinaldi and the prior volumes. We use the following established facts without re-proving them:

- **(DGR-lattice)** Each finite-volume measure is invariant under translations of the lattice and under the hyperoctahedral group
  $$B_3=O(3)\cap GL(3,\mathbb Z)$$
  of order $48$ (signed permutation matrices); it is reflection positive in every coordinate hyperplane for $0<s\le1$, and the family is tight with uniform quartic exponential bounds.
- **(DGR-limits)** Every accumulation point $\mu$ on $\mathcal S'(\mathbb R^3)$ is translation- and $B_3$-invariant, reflection positive in the coordinate hyperplanes, non-Gaussian in the DGR sense, and satisfies
  $$\int e^{\theta\|(1+|x|)^{-b}(1-\Delta)^{-a}\varphi\|_{L^2}^4}\,\mu(d\varphi)<\infty \tag{0.1}$$
  for some $a,b>0$, $\theta>0$ (and the corresponding uniform lattice bounds).
- **(Gaussian rigidity)** A centred Gaussian measure satisfying (0.1) for any $a,b>0,\theta>0$ must be $\delta_0$; every non-degenerate Gaussian fails (0.1). This is prior Lemma 2.0 of `results/fractional_open_qft_findings/swarm_smy4nezdq_m3/report.md` and the Gaussian-tail argument of DGR.
- **(Group maximality)** Every closed subgroup of $O(3)$ containing $B_3$ is either $B_3$ or $O(3)$; in particular invariance under any one $g\notin B_3$ implies full $O(3)$ invariance. This is Theorem 1.1 of the same prior report.
- **(Free orientational universality)** Rotated cubic lattice families of the free fractional Gaussian field all converge to the same $O(3)$-invariant continuum Gaussian field with covariance $(|p|^{2s}+m^2)^{-1}$; see Theorem 1.5 of `results/fractional_interacting_qft_findings/swarm_smy4920nh_m3/report.md`.

**Conventions.** For $R\in O(3)$ let $R_*\mu$ denote the pushforward of $\mu$ under the spatial rotation action on $\mathcal S'(\mathbb R^3)$. Thus the rotated-lattice family is $(R_*\mu_{\varepsilon_n,M_n})$, and its accumulation set is $R_*\mathcal A$ whenever $\mathcal A$ is the accumulation set of $(\mu_{\varepsilon_n,M_n})$ (weak continuity of pushforward). Let $dR$ be normalized Haar measure on $O(3)$ and define
$$\bar\mu_n:=\int_{O(3)}R_*\mu_{\varepsilon_n,M_n}\,dR,\qquad
\bar\mu:=\int_{O(3)}R_*\mu\,dR .$$
For a test function $f\in\mathcal S(\mathbb R^3)$ write $\varphi(f)=\langle\varphi,f\rangle$ and $N_{a,b}(\varphi)=\|(1+|x|)^{-b}(1-\Delta)^{-a}\varphi\|_{L^2}$.

---

## 1. Symmetrization algebra

### Proposition 1.1 (pushforward and symmetry)

Let $(\mu_n)$ be a sequence of $B_3$-invariant lattice measures whose accumulation set $\mathcal A\subset\mathcal S'(\mathbb R^3)$ is nonempty. Then:

1. Every $\mu\in\mathcal A$ is translation- and $B_3$-invariant.
2. For every $R\in O(3)$, the accumulation set of $(R_*\mu_n)$ is $R_*\mathcal A$.
3. The lattice kinetic operator and the DGR action are invariant under the abstract lattice isometry $R$ of $R\varepsilon\mathbb Z^3$; in particular every rotated-lattice DGR estimate has the same constants as the standard one.

*Proof.* Pushforward by the continuous isometry $R$ is weak continuous on $\mathcal S'(\mathbb R^3)$; hence limits commute with $R_*$. The finite-volume lattice measures are $B_3$-invariant (signed permutations of coordinates), and invariance passes to weak limits. Translation invariance is inherited from the lattice translations. Item 3 is the definition of the rotated family (the abstract lattice $\varepsilon\mathbb Z^3$ is mapped isometrically to $R\varepsilon\mathbb Z^3$). $\square$

### Theorem 1.2 (accumulation points of the Haar-symmetrized family)

Assume in addition that the quartic bounds for $\mu_n$ are uniform in $n$:
$$\sup_n\int e^{\theta N_{a,b}(\varphi)^4}\,\mu_n(d\varphi)<\infty \tag{1.1}$$
for some $a,b>0$ and $\theta>0$ (the DGR uniform bounds; DGR establish the quartic exponential integrability uniformly in $\varepsilon$ and $M$ before taking weak limits, as recorded in the prior $m7$ report). Then:

1. $(\bar\mu_n)$ is tight; its accumulation set is nonempty.
2. The set of accumulation points of $(\bar\mu_n)$ is exactly
   $$\bar{\mathcal A}:=\Bigl\{\bar\mu=\int_{O(3)}R_*\mu\,dR:\ \mu\in\mathcal A\Bigr\}. \tag{1.2}$$
3. Every $\bar\mu\in\bar{\mathcal A}$ is translation-invariant and $O(3)$-invariant and satisfies (0.1) with the same $a,b,\theta$ as in (1.1).

*Proof.* First observe that $(1-\Delta)^{-a}$ and the radial weight $(1+|x|)^{-b}$ commute with rotations, hence
$$N_{a,b}(R_*\varphi)=N_{a,b}(\varphi)\qquad(R\in O(3)). \tag{1.3}$$
Consequently, for every $f\in\mathcal S$ and every $n$,
$$\int |\varphi(f)|^4\,\bar\mu_n(d\varphi)
=\int_{O(3)}\int |\varphi(f\circ R^{-1})|^4\,\mu_n(d\varphi)\,dR
\le C_f^4\sup_n\int N_{a,b}(\varphi)^4\,\mu_n(d\varphi)<\infty,$$
because $|N_{a,b}(\varphi)|\ge C_g^{-1}|\varphi(g)|$ for $g=f\circ R^{-1}$ with $C_g=C_f$ (rotation invariance of the weighted Sobolev norm of test functions). Uniform fourth moments of all linear functionals give tightness on $\mathcal S'(\mathbb R^3)$ (standard Prokhorov/Mitoma criterion). The same estimate with $e^{\theta N_{a,b}^4}$ and Jensen's inequality gives (0.1) for any limit; and invariance under translations and $O(3)$ is clear.

To identify the accumulation set, suppose $\bar\mu_{n_k}\Rightarrow\nu$. By tightness of $(\mu_n)$ pass to a further subsequence $\mu_{n_{k_j}}\Rightarrow\mu\in\mathcal A$. For every bounded continuous cylinder functional $F$,
$$\int F(\varphi)\,\bar\mu_{n_{k_j}}(d\varphi)
=\int_{O(3)}\int F(R_*\varphi)\,\mu_{n_{k_j}}(d\varphi)\,dR
\longrightarrow \int_{O(3)}\int F(R_*\varphi)\,\mu(d\varphi)\,dR
=\int F(\varphi)\,\bar\mu(d\varphi),$$
by dominated convergence in $R$ and weak convergence of $\mu_{n_{k_j}}$. Hence $\nu=\bar\mu\in\bar{\mathcal A}$. The converse implication (if $\mu_{n_k}\Rightarrow\mu$, then $\bar\mu_{n_k}\Rightarrow\bar\mu$) is the same dominated-convergence argument. $\square$

### Corollary 1.3 (non-Gaussianity survives inside the DGR tail class)

Let $\mu\in\mathcal A$. Then $\bar\mu=\delta_0$ iff $\mu=\delta_0$. Consequently, if $\mu\ne\delta_0$, then $\bar\mu$ is non-Gaussian.

*Proof.* The implication $\mu=\delta_0\Rightarrow\bar\mu=\delta_0$ is immediate. Suppose $\bar\mu=\delta_0$. For $f\in\mathcal S$ put
$$M_2(f):=\int |\varphi(f)|^2\,\mu(d\varphi)\in[0,\infty).$$
By the quartic bound (0.1) and the bound $|\varphi(f)|\le C_fN_{a,b}(\varphi)$, $M_2$ is a positive continuous quadratic form on $\mathcal S$ and, for fixed $g$, the map $R\mapsto M_2(g\circ R^{-1})$ is continuous (dominated by $N_{a,b}^2$). Now
$$0=\int|\varphi(f)|^2\,\bar\mu(d\varphi)
=\int_{O(3)}M_2(f\circ R^{-1})\,dR . \tag{1.4}$$
The integrand is nonnegative and continuous in $R$; hence $M_2(f\circ R_0^{-1})=0$ for all $R_0$. Since $f$ was arbitrary and every $g\in\mathcal S$ can be written as $f\circ R_0^{-1}$, we get $M_2(g)=0$ for all $g$, hence $\varphi(g)=0$ $\mu$-a.s. for a countable dense set of $g$, i.e. $\mu=\delta_0$.

Finally, if $\bar\mu$ were Gaussian, it would satisfy (0.1) by Theorem 1.2(3); the prior Gaussian-tail lemma then forces $\bar\mu=\delta_0$, contradicting $\mu\ne\delta_0$. $\square$

**Remark 1.4 (scope).** Corollary 1.3 uses the DGR quartic tail twice: to preserve non-degeneracy of the covariance under averaging and to exclude non-degenerate Gaussians. Outside the quartic-tail class the conclusion is false; Theorem 3.2 below gives a $B_3$-invariant non-Gaussian law with isotropic covariance whose Haar average is Gaussian.

### Proposition 1.5 (subgroup averaging and reflection positivity)

Let $H\subset O(3)$ be a compact subgroup preserving a hyperplane $P$ setwise. If a measure $\mu$ is reflection positive with respect to $P$, then so is $\bar\mu_H:=\int_H h_*\mu\,dh$. In particular averaging over the stabilizer $O(2)\times\{\pm1\}$ of a coordinate hyperplane preserves reflection positivity in that hyperplane. An $O(3)$-averaged measure, however, has no distinguished hyperplane; if it is $O(3)$-invariant, reflection positivity in one hyperplane is equivalent to reflection positivity in all.

*Proof.* The reflection $\theta_P$ commutes with every $h\in H$ and $h_*$ preserves reflection positivity in $P$; reflection positivity in a fixed hyperplane is a convex cone condition in the measure. $\square$

---

## 2. Reflection positivity is not preserved by full rotation averaging

### Lemma 2.1 (Stieltjes criterion for translation-invariant Gaussian fields)

Let $\gamma$ be a centred translation-invariant Gaussian field on $\mathbb R^d$ with positive spectral density $\widehat C(p)\ge0$ (so that $\widehat C$ is a tempered positive measure/density and the covariance is $C=\mathcal F^{-1}\widehat C$). Then $\gamma$ is reflection positive in the hyperplane $x_1=0$ if and only if, for almost every transverse momentum $\xi\in\mathbb R^{d-1}$, the function
$$p_1\longmapsto \widehat C(p_1,\xi)$$
extends to a Stieltjes function of $p_1^2$, i.e. there is a positive measure $\nu_\xi\ge0$ on $[0,\infty)$ with
$$\widehat C(p_1,\xi)=a(\xi)+\int_{[0,\infty)}\frac{d\nu_\xi(\lambda)}{p_1^2+\lambda}. \tag{2.1}$$

*Proof.* Fourier transform in the transverse variables and write $f\in C_c^\infty(\mathbb R^d)$ supported in $\{x_1>0\}$ as $g(t,\xi)=\int f(t,x_\perp)e^{-i\xi\cdot x_\perp}dx_\perp$. Reflection positivity is the condition
$$\int_{\mathbb R^{d-1}}\!d\xi\int_0^\infty\!\!\int_0^\infty \overline{g(t,\xi)}\,g(s,\xi)\,c_\xi(t+s)\,dt\,ds\ge0, \tag{2.2}$$
where $c_\xi(u)=\int_{\mathbb R}e^{iu p_1}\widehat C(p_1,\xi)\frac{dp_1}{2\pi}$. By the Bernstein--Widder theorem, (2.2) holds for all compactly supported $g$ iff $c_\xi$ is completely monotone on $(0,\infty)$ for a.e. $\xi$. A completely monotone $c_\xi$ has the Laplace representation $c_\xi(u)=\int_0^\infty e^{-u\lambda}\nu_\xi(d\lambda)$; Fourier transforming in $u$ gives (2.1) (the possible atom at $\lambda=0$ gives the constant $a(\xi)$). Conversely, (2.1) yields complete monotonicity by the same computation.

*Continuity clause used below.* If a Stieltjes function has $\operatorname{Im}\le0$ in the upper half-plane, then for fixed real transverse $\xi$ the analytic continuation $z\mapsto\widehat C(\sqrt z,\xi)$ has $\operatorname{Im}\le0$ in $\mathbb H$. Consequently: (i) if for some $\xi_0$ and $z_0\in\mathbb H$ the function $\xi\mapsto\widehat C(\sqrt{z_0},\xi)$ is continuous near $\xi_0$ and $\operatorname{Im}\widehat C(\sqrt{z_0},\xi_0)>0$, then the same holds on a neighborhood of $\xi_0$, a set of positive measure, so the a.e. condition fails; (ii) for an isotropic symbol $\widehat C(p)=g(|p|^2)$ with $g$ analytic on $\mathbb H$, if the a.e. condition holds, choose a sequence $\xi_n\to0$ of good points; then $\operatorname{Im}g(z+\xi_n^2)\le0$ for all $z\in\mathbb H$, and continuity gives $\operatorname{Im}g(z)\le0$ for all $z\in\mathbb H$, so $g$ is a Stieltjes function of its argument. $\square$

### Lemma 2.2 (reflection positivity forces the same-covariance Gaussian to be reflection positive)

Let $\mu$ be a translation-invariant, centred (or at least mean-zero and field-symmetric) Borel probability measure on $\mathcal S'(\mathbb R^d)$ with covariance $C$. If $\mu$ is reflection positive in the hyperplane $x_1=0$, then the centred Gaussian measure $\gamma_C$ with covariance $C$ is also reflection positive in that hyperplane.

*Proof.* Let $\theta$ denote reflection in $x_1=0$. For real $f\in C_c^\infty(\mathbb R^d)$ supported in $\{x_1>0\}$, apply reflection positivity to the linear half-space function $F(\varphi)=\varphi(f)$:
$$0\le\int \varphi(f)\,\varphi(\theta f)\,d\mu(\varphi)=C(f,\theta f), \tag{2.3}$$
since $\mu$ has mean zero. Now take complex $f=a+ib$ with real $a,b$ supported in the half-space. Because $C$ is a real symmetric translation-invariant bilinear form and $\theta$ is an involution leaving $C$ invariant,
$$C(f,\theta\overline f)
=C(a,\theta a)+C(b,\theta b)+i\bigl(C(b,\theta a)-C(a,\theta b)\bigr)
=C(a,\theta a)+C(b,\theta b)\ge0. \tag{2.4}$$
Thus the covariance bilinear form $C(f,\theta\overline f)$ is positive semidefinite on all half-space test functions, which is precisely the reflection-positivity condition for the centred Gaussian $\gamma_C$. $\square$

### Lemma 2.3 (mixtures of rotated centred Gaussians are non-Gaussian unless covariances agree)

Let $(\gamma_\alpha)$ be centred Gaussian fields on $\mathcal S'(\mathbb R^d)$ with covariances $C_\alpha$, and let $\mu=\int\gamma_\alpha\,\nu(d\alpha)$ be a mixture. For every real $f\in\mathcal S(\mathbb R^d)$, with $v_\alpha:=C_\alpha(f,f)$,
$$\kappa_4(\mu;f)
=\int\varphi(f)^4\,d\mu-3\Bigl(\int\varphi(f)^2\,d\mu\Bigr)^2
=3\Bigl(\int v_\alpha^2\,\nu(d\alpha)-\Bigl(\int v_\alpha\,\nu(d\alpha)\Bigr)^2\Bigr)
=3\operatorname{Var}_\nu(v_\alpha)\ge0. \tag{2.5}$$
Equality for all $f$ holds iff $C_\alpha(f,f)$ is constant in $\alpha$ $\nu$-a.e. for every $f$, i.e. iff the covariances $C_\alpha$ agree $\nu$-a.e. In particular, if the rotated covariances are not all equal, the mixture is non-Gaussian.

*Proof.* For a centred Gaussian with variance $v$, $\mathbb E X^2=v$ and $\mathbb E X^4=3v^2$; integrate over $\nu$ and use $\mathbb E X^2=\int v_\alpha\nu(d\alpha)$. $\square$

### Theorem 2.4 (exact $d=2$ Gaussian counterexample to preservation of reflection positivity)

On $\mathbb R^2$, let $\gamma$ be the centred Gaussian field with spectral density
$$\widehat C(p_1,p_2)=\frac{1}{(1+p_1^2)(1+p_2^2)},\qquad C(x)=\tfrac14 e^{-|x_1|-|x_2|}. \tag{2.6}$$
Let $\bar C$ be the averaged covariance with isotropic spectral density $g(|p|^2)$, and let $\gamma_{\bar C}$ be the centred Gaussian measure with covariance $\bar C$. Then:

1. $\gamma$ is translation-invariant, $B_2$-invariant, and reflection positive in both coordinate hyperplanes.
2. The averaged covariance spectral density is
   $$g(s)=\frac{1}{(1+s/2)\sqrt{1+s}}, \tag{2.7}$$
   and $\gamma_{\bar C}$ is not reflection positive in any hyperplane.
3. The actual Haar average $\bar\gamma=\int_{O(2)}R_*\gamma\,dR$ is a non-Gaussian mixture with covariance $\bar C$, and it is not reflection positive.

*Proof.* (1) $\widehat C\ge0$ is a positive integrable density and the inverse Fourier transform factorizes as $\frac12e^{-|x_1|}\cdot\frac12e^{-|x_2|}$. For fixed $p_2$, $p_1^2\mapsto(1+p_2^2)^{-1}(1+p_1^2)^{-1}$ is a scalar multiple of $1/(1+p_1^2)$, which is Stieltjes; similarly for $p_2$, so Lemma 2.1 gives reflection positivity in both coordinate hyperplanes. $B_2$ symmetry is symmetry under exchange and sign flips of coordinates.

(2) The covariance of a mixture is the average of covariances; hence the spectral density of $\bar C$ is the angular average of $\widehat C$. Put $s=|p|^2$. Then
$$g(s)=\frac{1}{2\pi}\int_0^{2\pi}\frac{d\theta}{(1+s\cos^2\theta)(1+s\sin^2\theta)}. \tag{2.8}$$
Use $(1+s\cos^2\theta)(1+s\sin^2\theta)=1+s+\frac{s^2}{4}\sin^2(2\theta)$ and
$$\frac{1}{2\pi}\int_0^{2\pi}\frac{d\phi}{a+b\sin^2\phi}=\frac{1}{\sqrt{a(a+b)}}\qquad(a>0,\ b\ge0).$$
With $a=1+s$, $b=s^2/4$, we get $a+b=(1+s/2)^2$ and (2.7).

A Stieltjes function satisfies $\operatorname{Im}\le0$ in the upper half-plane. Let $z=-10+5i$. Then $1+z=-9+5i$ has principal square root $a+ib$ with $a,b>0$,
$$a=\sqrt{\frac{\sqrt{106}-9}{2}},\quad b=\sqrt{\frac{\sqrt{106}+9}{2}},$$
and $1+z/2=-4+2.5i$. Thus
$$\operatorname{Im}g(z)=\frac{2.5a-4b}{\bigl|(-4+2.5i)(a+ib)\bigr|^2}>0, \tag{2.9}$$
because $b/a=\sqrt{(\sqrt{106}+9)/(\sqrt{106}-9)}>5/8$ (indeed $64(\sqrt{106}+9)>25(\sqrt{106}-9)$). By the continuity clause of Lemma 2.1(ii), the isotropic symbol $g$ is not Stieltjes, so $\gamma_{\bar C}$ is not reflection positive in any hyperplane.

(3) The Haar average $\bar\gamma$ has covariance $\bar C$ by Fubini. Its covariance kernel is not rotation-invariant (for example $\widehat C(2,0)=1/5\ne1/9=\widehat C(\sqrt2,\sqrt2)$), so the rotated covariances are not all equal; by Lemma 2.3, $\bar\gamma$ is non-Gaussian (indeed $\kappa_4(\bar\gamma;f)>0$ for some $f$). If $\bar\gamma$ were reflection positive in some hyperplane, Lemma 2.2 (applied after rotating the hyperplane to $x_1=0$) would imply that the Gaussian $\gamma_{\bar C}$ is reflection positive there, contradicting (2). Hence $\bar\gamma$ is not reflection positive. $\square$

**Remark 2.5 ($d=3$ full-Haar analogue, numerical).** The product construction extends verbatim to $d=3$:
$$\widehat C_3(p)=\prod_{j=1}^3\frac{1}{1+p_j^2}$$
is positive, $B_3$-invariant and reflection positive in every coordinate hyperplane (each factor is a scalar multiple of $(1+p_j^2)^{-1}$ in the corresponding variable). The Haar $O(3)$-average of the corresponding Gaussian field has averaged covariance with radial spectral density
$$g_3(s)=\frac{1}{4\pi}\int_{S^2}\prod_{j=1}^3\frac{1}{1+s\,u_j^2}\,d\Omega(u). \tag{2.10}$$
If the Gaussian with spectral density $g_3$ were reflection positive, $g_3$ would be Stieltjes. Numerical evaluation (Gauss--Legendre quadrature; see `verify.py` and `verify_output.txt`) gives
$$\operatorname{Im}g_3(-10+5i)=0.05156532\ldots>0,$$
stable under increasing quadrature resolution, so $g_3$ is not Stieltjes and the same-covariance Gaussian is not reflection positive. By Lemma 2.2 the actual full Haar mixture is not reflection positive either (and by Lemma 2.3 it is non-Gaussian). This $d=3$ check is numerical and is superseded for exact purposes by Theorem 2.6 below.

### Theorem 2.6 (exact $d=3$ finite-rotation counterexample, $B_3$-invariant)

Let
$$\widehat C_0(p)=\prod_{j=1}^3\frac{1}{1+p_j^2},\qquad
\widehat C_\diamond(p):=\frac1{48}\sum_{B\in B_3}\widehat C_0(RBp), \tag{2.11}$$
where $R$ is the $45^\circ$ rotation about the $x_3$-axis,
$R=\begin{pmatrix}1/\sqrt2&-1/\sqrt2&0\\ 1/\sqrt2&1/\sqrt2&0\\0&0&1\end{pmatrix}$.
Let $\gamma_0$ be the centred Gaussian with spectral density $\widehat C_0$, let $\bar\gamma_\diamond$ be the $48$-fold mixture of its rotated copies whose covariance densities are the summands $\widehat C_0(RBp)$, and let $\gamma_\diamond$ be the centred Gaussian with spectral density $\widehat C_\diamond$. Then:

1. $\widehat C_\diamond$ is positive, integrable, and $B_3$-invariant; it is the covariance spectral density of $\bar\gamma_\diamond$, and $\bar\gamma_\diamond$ is non-Gaussian.
2. The same-covariance Gaussian $\gamma_\diamond$ is **not** reflection positive in the hyperplane $x_3=0$ (hence, by $B_3$ invariance, in no coordinate hyperplane).
3. Consequently the actual mixture $\bar\gamma_\diamond$ is not reflection positive.

*Proof.* Positivity and integrability are inherited from the positive integrable rational function $\widehat C_0$. For $g\in B_3$,
$$\widehat C_\diamond(gp)=\frac1{48}\sum_{B\in B_3}\widehat C_0(RBgp)=\frac1{48}\sum_{B'\in B_3}\widehat C_0(RB'p)=\widehat C_\diamond(p),$$
so $\widehat C_\diamond$ is $B_3$-invariant. Each term $\widehat C_0(RBp)$ is the covariance density of a rotation of $\gamma_0$, and by Lemma 2.3 the mixture $\bar\gamma_\diamond$ is non-Gaussian because $\widehat C_0$ is non-radial (e.g. $\widehat C_0(2,0,0)=1/5\ne 1/8=\widehat C_0(1,1,1)$).

Assume for contradiction that $\gamma_\diamond$ is reflection positive in $x_3=0$. By Lemma 2.1, for a.e. transverse momentum $(p_1,p_2)$, the function
$$z=p_3^2\longmapsto F_{p_1,p_2}(z):=\widehat C_\diamond\Bigl(p_1,p_2,\sqrt z\Bigr)$$
must have $\operatorname{Im}\le0$ in $\mathbb H$. The density is even and rational in $p_3$, so $F_{p_1,p_2}$ is rational in $z$ with real coefficients and depends continuously on $(p_1,p_2)$. At $(p_1,p_2)=(\frac12,\frac12)$ and $z=-3+\frac i2$, exact evaluation gives
$$F_{\frac12,\frac12}\Bigl(-3+\frac i2\Bigr)=\frac{1127216}{2454885}+i\,\frac{91612}{490977}, \tag{2.12}$$
whose imaginary part is strictly positive. By continuity, the same is true on an open neighborhood of $(\frac12,\frac12)$, which has positive measure. This contradicts the a.e. Stieltjes condition, so $\gamma_\diamond$ is not reflection positive in $x_3=0$. Because $\widehat C_\diamond$ is invariant under coordinate permutations in $B_3$, failure in $x_3=0$ implies failure in all coordinate hyperplanes.

Finally, if the actual mixture $\bar\gamma_\diamond$ were reflection positive in some hyperplane, Lemma 2.2 would force the same-covariance Gaussian $\gamma_\diamond$ to be reflection positive there, a contradiction. Hence $\bar\gamma_\diamond$ is not reflection positive. $\square$

**Remark 2.7 (relation to prior results and scope).** Prior direction `d2` (`swarm_smy4pcj4c/m5`) proved that for homogeneous marginal symbols $K_{s,\alpha}(p)=|p|^{2s}(1+\alpha h_4(\hat p))$ with $0<s<1$, coordinate reflection positivity of the Gaussian actually forces $\alpha=0$. Theorems 2.4 and 2.6 are different: they concern non-homogeneous product covariances which are reflection positive before averaging and whose *averaged covariance* fails the Stieltjes criterion after an $O(2)$- or finite-rotation average (Theorem 2.6 is $B_3$-invariant in $d=3$). By Lemma 2.2 the actual rotated mixtures fail reflection positivity as well. They show that averaging a DGR limit over rotated orientations is not a way to produce a candidate satisfying all OS axioms; an extra argument preserving (or restoring) reflection positivity would be needed.

---

## 3. Sharp moment bounds and a Haar-erasure witness

Let
$$h_4(x):=\sum_{i=1}^3x_i^4-\frac35|x|^4 .$$
This is the degree-$4$ $B_3$-invariant harmonic (up to normalization) with zero $O(3)$-average on spheres.

### Theorem 3.1 (sharp pointwise and moment bounds for the $h_4$ channel)

For every $x\in\mathbb R^3\setminus\{0\}$,
$$-\frac4{15}\le \frac{h_4(x)}{|x|^4}\le \frac25. \tag{3.1}$$
Consequently, for every $B_3$-invariant probability law $\mu$ on $\mathbb R^3$ with finite fourth moments and nonzero $\mathbb E|X|^4$,
$$-\frac4{15}\le \frac{\mathbb E_\mu[h_4(X)]}{\mathbb E_\mu|X|^4}\le \frac25. \tag{3.2}$$
Both endpoints of (3.1) and (3.2) are attained by $B_3$-invariant laws with covariance $I_3$: the upper endpoint by the uniform law on $\{\pm\sqrt3\,e_1,\pm\sqrt3\,e_2,\pm\sqrt3\,e_3\}$, the lower endpoint by the uniform law on the eight cube vertices $\{\pm1\}^3$.

*Proof.* Write $u_i=x_i/|x|$, $a_i=u_i^2\ge0$, $\sum_i a_i=1$. Then $h_4(x)/|x|^4=a_1^2+a_2^2+a_3^2-\frac35$. Cauchy--Schwarz gives $a_1^2+a_2^2+a_3^2\ge\frac13$, and $a_i^2\le a_i$ gives $a_1^2+a_2^2+a_3^2\le1$. Hence $-\frac4{15}\le\cdot\le\frac25$. Equality in the lower bound requires $a_1=a_2=a_3=\frac13$ (body diagonals), and in the upper bound one $a_i=1$ (coordinate axes). The stated discrete laws are invariant under signed permutations, have covariance $I_3$, and attain the corresponding ratios. $\square$

### Theorem 3.2 (exact Haar-erasure of anisotropic non-Gaussianity)

Let $U$ be uniform on the eight vertices $\{\pm1\}^3$, let $Z\sim N(0,I_3)$ be independent, and put
$$X:=\frac{|Z|}{\sqrt3}\,U,\qquad |Z|=\sqrt{Z_1^2+Z_2^2+Z_3^2}. \tag{3.3}$$
Then:

1. The law $\rho$ of $X$ is $B_3$-invariant and has covariance $I_3$.
2. $\mathbb E_\rho[h_4(X)]=-4$ and $\mathbb E_\rho|X|^4=15$, so the lower bound in (3.2) is attained; the fourth cumulants are
   $$\kappa_{iiii}=-\frac43,\qquad \kappa_{iijj}=\frac23\quad(i\ne j). \tag{3.4}$$
3. The Haar $O(3)$-average of $\rho$ is exactly the standard Gaussian law $N(0,I_3)$.
4. The radial distribution of $X$ (i.e. the law of $|X|$) is already the same as for $N(0,I_3)$; nevertheless $\rho$ is non-Gaussian.

*Proof.* (1) $U$ is invariant under signed permutations and $|Z|/\sqrt3\in(0,\infty)$ is scalar, so the law is $B_3$-invariant. Moreover $\mathbb E[U_i^2]=1$, $\mathbb E[U_iU_j]=0$ for $i\ne j$, and $\mathbb E|Z|^2/3=1$, hence $\mathbb E[X_iX_j]=\delta_{ij}$.

(2) Since $|Z|^2\sim\chi^2_3$, $\mathbb E[(|Z|^2/3)^2]=\mathbb E|Z|^4/9=15/9=5/3$. Also $U_i^4=1$ and $U_i^2U_j^2=1$ pointwise, so $\mathbb E[X_i^4]=\mathbb E[R^4]=5/3$ and $\mathbb E[X_i^2X_j^2]=5/3$, where $R=|Z|/\sqrt3$. Therefore
$$\mathbb E[h_4(X)]=\sum_i\frac53-\frac35\Bigl(\sum_i\frac53+2\sum_{i<j}\frac53\Bigr)
=5-\frac35\cdot15=-4,$$
and $\mathbb E|X|^4=15$. The cumulants are $\kappa_{iiii}=\frac53-3=-4/3$ and $\kappa_{iijj}=\frac53-1=2/3$.

(3) Let $O$ be Haar distributed on $O(3)$, independent of $(U,Z)$. Then $O X=|Z|\,(OU)/\sqrt3$. Conditional on $(|Z|,U)$, $OU$ is uniform on $S^2$; hence $|Z|\,(OU)$ is a standard normal vector, since a normal vector is independent of its radius and its direction is uniform on $S^2$. Therefore $O X\sim N(0,I_3)$: the Haar average of $\rho$ is Gaussian.

(4) $|X|=|Z|$ exactly, so the radius has the $\chi_3$ law, the same as for $N(0,I_3)$. But $\rho$ is supported on the eight rays through the cube vertices and is not Gaussian. $\square$

**Remark 3.3 (consequences for route (A)).**
- Isotropic covariance plus $B_3$ symmetry does **not** imply vanishing of the $h_4$ channel; Theorem 3.2 gives a sharp counterexample already at one vector, saturating the moment bound.
- Haar averaging can turn a $B_3$-invariant non-Gaussian law into a Gaussian one. Therefore, in general, one cannot infer non-Gaussianity of the Haar average from non-Gaussianity of the original law. Inside the DGR class the quartic bound rescues non-Gaussianity (Corollary 1.3), but only through the tail condition.
- The law in Theorem 3.2 violates the DGR quartic exponential bound because its radius $|Z|$ has Gaussian tail $\exp(-c r^2)$. Indeed, for a suitable test function $f$, $N_{a,b}(\varphi)\ge C_f^{-1}|\varphi(f)|$ is bounded below linearly in the radius $r$; integrability of $e^{\theta N_{a,b}^4}$ therefore requires a tail decaying faster than $e^{-\theta r^4}$ in the sense of (0.1), whereas Gaussian tail decay $e^{-c r^2}$ is too heavy. This is consistent with Corollary 1.3.

---

## 4. Orientational universality and common accumulation points

We need one elementary group fact.

### Lemma 4.1 (normalizer and generated subgroups)

1. The normalizer of $B_3$ in $O(3)$ is $B_3$.
2. For every $R\in O(3)\setminus B_3$, the closed subgroup of $O(3)$ generated by $B_3$ and $R B_3R^{-1}$ is all of $O(3)$.

*Proof.* (1) The group $B_3$ permutes and changes signs of the coordinate axes; any orthogonal map normalizing $B_3$ permutes the three coordinate lines (characterized as the eigenlines of the order-$4$ rotations in $B_3$), hence is a signed permutation matrix, i.e. lies in $B_3$.

(2) Let $H$ be the closed subgroup generated by $B_3$ and $RB_3R^{-1}$. It contains $B_3$, so by the prior maximality theorem (Theorem 1.1 of `swarm_smy4nezdq_m3`) $H$ equals $B_3$ or $O(3)$. If $H=B_3$, then $RB_3R^{-1}\subset B_3$; both are finite groups of order $48$, so equality holds and $R$ normalizes $B_3$, which forces $R\in B_3$ by (1), contradiction. Hence $H=O(3)$. $\square$

### Theorem 4.2 (shared accumulation points are automatically $O(3)$-invariant)

Let $\mathcal A$ be the accumulation set of the standard DGR sequence and let $\mathcal A_R=R_*\mathcal A$ for $R\in O(3)$. Then:

1. Every $\mu\in\mathcal A$ is $B_3$-invariant.
2. If $R\notin B_3$ and $\mu\in\mathcal A\cap\mathcal A_R$, then $\mu$ is $O(3)$-invariant.
3. Consequently, if $\mathcal A=\mathcal A_R$ for some $R\notin B_3$, then every $\mu\in\mathcal A$ is $O(3)$-invariant.
4. If $\mathcal A=\{\mu\}$ is a singleton, then $\mu$ is $O(3)$-invariant iff $\mathcal A_R=\mathcal A$ for some (equivalently, every) $R$; equivalently iff $\mu$ is invariant under one non-$B_3$ rotation.

*Proof.* (1) is Proposition 1.1(1).

(2) Suppose $\mu\in\mathcal A\cap\mathcal A_R$. Since $\mu\in\mathcal A_R=R_*\mathcal A$, there exists $\nu\in\mathcal A$ with $\mu=R_*\nu$. Both $\mu$ and $\nu$ are $B_3$-invariant. From $\nu$ $B_3$-invariant we get, for every $g\in B_3$,
$$(R g R^{-1})_*\mu=R_*g_*R^{-1}_*\mu=R_*g_*\nu=R_*\nu=\mu;$$
thus $\mu$ is invariant under $R B_3R^{-1}$. It is also invariant under $B_3$, hence under the closed subgroup generated by $B_3$ and $R B_3R^{-1}$, which is $O(3)$ by Lemma 4.1(2). So $\mu$ is $O(3)$-invariant.

(3) If $\mathcal A=\mathcal A_R$, take any $\mu\in\mathcal A$; then $\mu\in\mathcal A_R$, so (2) applies.

(4) If $\mu$ is $O(3)$-invariant, then $R_*\mu=\mu$ for all $R$, hence $\mathcal A_R=R_*\mathcal A=\{\mu\}=\mathcal A$. Conversely, if $\mathcal A_R=\mathcal A$ for one $R\notin B_3$, (3) gives $O(3)$-invariance. The last equivalence is the prior one-extra-rotation criterion. $\square$

**Remark 4.3 (why no uniqueness assumption is needed in (3)).** A potential worry with the phrase “all rotated lattice families have the same accumulation point” is that, without uniqueness, $\mathcal A$ could contain several measures and the rotated family could permute them. Theorem 4.2(2) shows that this cannot happen for a non-$B_3$ rotation: every accumulation point of a DGR sequence is $B_3$-invariant, and a common point with a rotated family would have to be invariant under both $B_3$ and $R B_3R^{-1}$, hence under all of $O(3)$. In particular, if $\mu\in\mathcal A$ is not $O(3)$-invariant, then $\mu\notin\mathcal A_R$ for every $R\notin B_3$.

---

## 5. Summary of rigorous conclusions and remaining gaps

### Proved in this report

1. **Symmetrization set identity.** The accumulation set of the Haar-averaged DGR sequence is exactly the set of Haar averages of the accumulation points of the original sequence (Theorem 1.2). Each averaged limit is $O(3)$- and translation-invariant and satisfies the DGR quartic bound with the original constants.
2. **Non-Gaussianity retention in the DGR tail class.** Every non-$\delta_0$ DGR accumulation point has a non-Gaussian Haar average (Corollary 1.3), because a Gaussian satisfying the DGR quartic bound must be $\delta_0$. Outside the quartic-tail class, Haar averaging can destroy non-Gaussianity (Theorem 3.2).
3. **Reflection positivity is not preserved by rotation averaging.** Exact $d=2$ Haar $O(2)$ counterexample (Theorem 2.4), exact $d=3$ $B_3$-invariant finite-rotation counterexample (Theorem 2.6), and numerical full-Haar $d=3$ analogue (Remark 2.5). In each case the Gaussian with the averaged covariance fails the Stieltjes criterion, and Lemma 2.2 propagates this to the actual rotated mixture. Thus the $O(3)$-averaged DGR limits are not automatically reflection positive; symmetrization alone does not supply an OS-compatible candidate.
4. **Sharp $h_4$ moment bounds.** Pointwise and expectation bounds (3.1)--(3.2), sharp at coordinate axes and body diagonals (Theorem 3.1).
5. **Isotropic covariance does not force $h_4=0$.** Exact $B_3$-invariant law with covariance $I_3$, $\mathbb E[h_4]=-4$, whose Haar $O(3)$-average is Gaussian (Theorem 3.2).
6. **Shared-limit theorem.** Any common accumulation point of the standard and an $R\notin B_3$ rotated DGR family is $O(3)$-invariant; hence setwise orientational universality for one non-$B_3$ rotation forces all accumulation points to be $O(3)$-invariant, with no uniqueness hypothesis (Theorem 4.2).

### Not proved / open

- We do **not** prove that any DGR accumulation point is $O(3)$-invariant, nor that the accumulation point is unique.
- We do **not** prove that the Haar average of a reflection-positive DGR accumulation point is reflection positive. The $d=2$ Gaussian counterexample shows that this cannot follow from translation invariance, Gaussianity, or coordinate reflection positivity alone; whether the specific DGR quartic-tail structure forces preservation is open.
- We do **not** establish that $\delta_0$ is excluded as a DGR accumulation point; Corollary 1.3 is stated for non-$\delta_0$ limits. DGR's non-Gaussianity theorem concerns non-degenerate Gaussian limits, and the prior volume flags the $\delta_0$ caveat.
- We make no claim about clustering, mass gap, phase transitions, or local stress tensors. The present results are purely about symmetry, symmetrization, moment positivity, and reflection positivity.

---

## 6. Verification summary

`verify.py` performs deterministic symbolic/numerical checks:

1. Exact moment computation for $X=|Z|U/\sqrt3$: covariance $I_3$, fourth moments, $\mathbb E[h_4]=-4$, cumulants $-4/3$ and $2/3$.
2. Exact algebraic certificates for the pointwise bounds $-\frac4{15}\le h_4/|x|^4\le\frac25$ and endpoint evaluations.
3. Exact $d=2$ computation of $g(s)=1/[(1+s/2)\sqrt{1+s}]$ from the angular average and the sign check $\operatorname{Im}g(-10+5i)>0$; verification that the product spectral density is Stieltjes in each coordinate.
4. Exact symbolic computation (rational arithmetic over $\mathbb Q(\sqrt2,\sqrt{-3+i/2})$) of $\widehat C_\diamond(\frac12,\frac12,\sqrt{-3+i/2})=\frac{1127216}{2454885}+i\frac{91612}{490977}$ from Theorem 2.6, verifying positivity of the imaginary part.
5. Exact check of the mixture cumulant identity $\kappa_4=3\operatorname{Var}(v_\alpha)$ (Lemma 2.3) and of non-radiality of $\widehat C_0$.
6. Numerical $d=3$ full-Haar quadrature of $g_3(-10+5i)$ at two resolutions, showing a positive imaginary part stable to the displayed precision.
7. Group checks: $|B_3|=48$; a $45^\circ$ rotation is not in $B_3$ and does not normalize $B_3$.

Saved output is in `verify_output.txt`.
