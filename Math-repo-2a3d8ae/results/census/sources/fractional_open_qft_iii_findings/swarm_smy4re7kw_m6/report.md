# O(3)-covariant and Haar-randomized regularizations of fractional Phi^4_3: lattice no-go, averaged-symbol calculus, and obstructions to unconditional comparison

**Member:** `m6` (direction `d7`, swarm `smy4re7kw`)  
**Deliverables:** this `report.md`, deterministic `verify.py`, saved `verify_output.txt`, and `sources.md`.

---

## Abstract

This report studies direction (A4): covariant or random discretizations of the DGR fractional $\Phi^4_3$ action, with rotation built into the action rather than only averaging the final measure. We do not prove continuous $O(3)$ invariance of DGR accumulation points, clustering, a mass gap, or an interacting stress tensor. We prove exact structural obstructions, construct the action-level Haar-averaged kinetic symbol, and separate what can be compared unconditionally (the free Gaussian part) from what cannot (the interacting accumulation set).

Main results:

1. **No exact $O(3)$ symmetry on a fixed lattice (Theorem 1.1).** Any probability measure on $\mathcal S'(\mathbb R^3)$ that is supported on distributions carried by one lattice $\varepsilon\mathbb Z^3$ and invariant under translations of that lattice and all spatial rotations is $\delta_0$. Thus an exact extra rotational symmetry cannot be obtained inside a fixed-lattice discretization of the DGR type.
2. **Sample-wise Haar-random orientation is pure gauge (Theorem 2.1).** If the orientation $R\in O(3)$ of the whole DGR action is drawn from Haar measure, the partition function is independent of $R$, so there is no annealed-versus-quenched free-energy gap. The quenched law is $R_*\mu_\varepsilon$, the annealed marginal is $\bar\mu_\varepsilon=\int R_*\mu_\varepsilon\,dR$. For every linear functional $f$,
   $$\kappa_4(\bar\mu_\varepsilon;f)=\int_{O(3)}\kappa_4(\mu_\varepsilon;f\circ R^{-1})\,dR+3\,\mathrm{Var}_{R\in O(3)}\bigl(C_\varepsilon(f\circ R^{-1},f\circ R^{-1})\bigr),$$
   an exact interacting generalization of the Gaussian-mixture formula of archived `smy4pcj4c/m7`.
3. **Action-level covariant kinetic symbol and exact expansion (Theorem 3.2).** Let
   $$q_\varepsilon(k)^2=\frac{2}{\varepsilon^2}\sum_{j=1}^3(1-\cos(\varepsilon k_j)),\qquad
   K_\varepsilon^{\rm cov}(p):=\int_{O(3)}q_\varepsilon(Rp)^{2s}\,dR .$$
   Then $K_\varepsilon^{\rm cov}$ is radial, nonnegative, continuous and bounded by $(12/\varepsilon^2)^s$, and for fixed $p$,
   $$K_\varepsilon^{\rm cov}(p)=|p|^{2s}-\frac{s}{20}\varepsilon^2|p|^{2s+2}
   +\frac{s(41s-5)}{30240}\varepsilon^4|p|^{2s+4}+O(\varepsilon^6|p|^{2s+6}).$$
   The un-averaged lattice symbol has instead
   $$q_\varepsilon(p)^{2s}=|p|^{2s}-\frac{s}{12}\varepsilon^2|p|^{2s+2}\Bigl(\frac35+h_4(\hat p)\Bigr)+O(\varepsilon^4).$$
   Thus orientation averaging removes the $\ell=4$ anisotropy completely, while a nonzero isotropic $O(\varepsilon^2)$ correction remains. At $s=1$ the average is exact:
   $$K_\varepsilon^{\rm cov}(p)=\frac{6}{\varepsilon^2}\left(1-\frac{\sin(\varepsilon|p|)}{\varepsilon|p|}\right).$$
4. **Exact orientational variance and annealed covariance (Theorem 3.4).** For the rotated free covariance
   $$C_{\varepsilon,R}(p)=\bigl(q_\varepsilon(Rp)^{2s}+m^2\bigr)^{-1},\qquad C(p)=(|p|^{2s}+m^2)^{-1},$$
   with Haar average $\bar C_\varepsilon$, one has, for fixed $p$,
   $$C_{\varepsilon,R}(p)=C(p)+\varepsilon^2\frac{s}{12}|p|^{2s+2}C(p)^2
   \Bigl(\frac35+h_4(R\hat p)\Bigr)+O(\varepsilon^4),$$
   $$\mathrm{Var}_{R\in O(3)} C_{\varepsilon,R}(p)
   =\frac{s^2}{4725}\,\varepsilon^4 |p|^{4s+4}C(p)^4+O(\varepsilon^6),$$
   and
   $$\bar C_\varepsilon(p)=\frac{1}{K_\varepsilon^{\rm cov}(p)+m^2}
   +\frac{s^2}{4725}\,\varepsilon^4 |p|^{4s+4}C(p)^3+O(\varepsilon^6).$$
   The two commuting operations “average the kinetic symbol” and “average the Gaussian law” therefore differ exactly at order $\varepsilon^4$ by the convexity/orientational-variance term.
5. **Unconditional comparison of the free covariant Gaussian (Theorem 4.1).** The Gaussian field $\gamma_\varepsilon^{\rm sym}$ with spectral density $(K_\varepsilon^{\rm cov}(p)+m^2)^{-1}$ is $O(3)$- and translation-invariant for every $\varepsilon$ and converges weakly to the same $O(3)$-invariant fractional Gaussian field as the DGR free spectral lattice covariance. For $f\in\mathcal S(\mathbb R^3)$,
   $$\int|\widehat f(p)|^2\left(\frac{1}{K_\varepsilon^{\rm cov}(p)+m^2}-\frac{1}{|p|^{2s}+m^2}\right)\frac{d^3p}{(2\pi)^3}
   =\frac{s}{20}\varepsilon^2 I_s(f)+O(\varepsilon^4),$$
   $$I_s(f):=\int|\widehat f(p)|^2\frac{|p|^{2s+2}}{(|p|^{2s}+m^2)^2}\frac{d^3p}{(2\pi)^3}.$$
6. **Reflection positivity fails for the action-averaged symbol at $s=1$ (Theorem 5.1).** The $O(3)$-invariant Gaussian field with spectral density $(K_\varepsilon^{\rm cov}(p)+m^2)^{-1}$ at $s=1$ is not reflection positive in any hyperplane, although the original $s=1$ nearest-neighbor lattice Laplacian is local and reflection positive. The proof exhibits complex poles of $z\mapsto(K_\varepsilon^{\rm cov}(\sqrt{z},p_\perp)+m^2)^{-1}$ in the upper half-plane via solutions of $\sin w=\lambda w$, $\lambda=1+\varepsilon^2m^2/6>1$. In contrast (Proposition 5.2), the radial symbol $|p|^{2s}+a|p|^2+m^2$ with $a\ge0$, $0<s\le1$, does define a reflection-positive $O(3)$-covariant Gaussian field.
7. **Obstructions to unconditional interacting comparison (Theorem 6.1 and Proposition 6.2).** If a DGR sequence has a unique accumulation point $\mu$, the annealed random-orientation family has unique limit $\bar\mu=\int R_*\mu\,dR$, and $\bar\mu=\mu$ if and only if $\mu$ is $O(3)$-invariant. Thus identifying the annealed random-action limit with the DGR limit is equivalent to the open $O(3)$ problem. Moreover, sample-wise random orientation produces quenched accumulation points $R_*\mu\notin\mathcal A$ whenever $\mu$ is not $O(3)$-invariant and $R\notin B_3$. No interacting covariant accumulation theorem is proved here.

---

## 0. Notation and imported facts

Let $B_3=O(3)\cap GL(3,\mathbb Z)$ be the signed permutation group. A DGR finite-volume lattice measure $\mu_{\varepsilon,M}$ lives on lattice fields on the $M^3$ torus with spacing $\varepsilon$ (embedded in $\mathcal S'(\mathbb R^3)$ as distributions carried by the lattice), has action
$$S_{\mathrm{DGR}}(\phi)=2\varepsilon^3\sum_x\left[\frac{\lambda}{4}\phi_x^4+\frac{m^2-r_{\varepsilon,M}}{2}\phi_x^2+\frac12\phi_x(-\Delta_\varepsilon)^s\phi_x\right],$$
and is invariant under lattice translations and $B_3$; it is reflection positive in every coordinate hyperplane for $0<s\le1$; the family is tight with uniform weighted quartic exponential bounds. Every accumulation point is translation- and $B_3$-invariant, coordinate-reflection positive, non-Gaussian (apart from the $\delta_0$ caveat in the archives), and obeys the quartic exponential bound. These are imported from Duch–Gubinelli–Rinaldi and archived reports `smy45encj/m1`, `smy4920nh/m3,m7`, `smy4nezdq/m3,m7`, `smy4pcj4c/m7`; we do not re-prove them.

The spectral lattice symbol convention used here is
$$(-\Delta_\varepsilon)\longleftrightarrow q_\varepsilon(k)^2
=\frac{2}{\varepsilon^2}\sum_{j=1}^3(1-\cos(\varepsilon k_j)),\qquad k\in\mathbb R^3 .$$
This is the symbol appearing in the DGR spectral fractional Laplacian $q_\varepsilon^{2s}$ (archived `smy4pcj4c/m3`). Write $h_4(\xi)=\sum_{j=1}^3\xi_j^4-\frac35|\xi|^4$ for the degree-$4$ $B_3$-invariant spherical harmonic and $\hat p=p/|p|$.

We use the Stieltjes criterion for reflection positivity of translation-invariant Gaussian fields: reflection positivity in $x_1=0$ is equivalent, for almost every transverse momentum $p_\perp$, to $z=p_1^2\mapsto\widehat C(p_1,p_\perp)$ extending to a Stieltjes function (analytic on $\mathbb C\setminus(-\infty,0]$ with $\operatorname{Im}\le0$ in the upper half-plane). This is archived `smy4pcj4c/m5` and `smy4pcj4c/m7` Lemma 2.1.

---

## 1. No fixed-lattice measure can have exact continuous rotational symmetry

For a lattice $\Lambda\subset\mathbb R^3$ put
$$\mathcal V_\Lambda:=\{T\in\mathcal S'(\mathbb R^3):\operatorname{supp}T\subset\Lambda\}.$$

### Theorem 1.1 (lattice no-go)

Let $\Lambda=\varepsilon\mathbb Z^3$ with $\varepsilon>0$. Let $\mu$ be a Borel probability measure on $\mathcal S'(\mathbb R^3)$ such that

1. $\mu(\mathcal V_\Lambda)=1$ (the random distribution is carried by the lattice);
2. $\mu$ is invariant under translations by $\Lambda$ (in the sense of distribution translation) and under all spatial rotations $R\in O(3)$.

Then $\mu=\delta_0$.

### Proof

Choose the following two rotations:
$$R_z=\begin{pmatrix}1/\sqrt5&-2/\sqrt5&0\\2/\sqrt5&1/\sqrt5&0\\0&0&1\end{pmatrix},\qquad
R_x=\begin{pmatrix}1&0&0\\0&1/\sqrt5&-2/\sqrt5\\0&2/\sqrt5&1/\sqrt5\end{pmatrix}.$$
Neither lies in $B_3$. For $v=(a,b,c)\in\Lambda$,
$$R_z v\in\Lambda
\iff \frac{a-2b}{\sqrt5}\in\varepsilon\mathbb Z,\ \frac{2a+b}{\sqrt5}\in\varepsilon\mathbb Z.$$
Since the numerators are integer multiples of $\varepsilon$ and $\sqrt5$ is irrational, both numerators must vanish: $a-2b=0$ and $2a+b=0$, hence $a=b=0$. Therefore
$$\Lambda\cap R_z\Lambda=\{(0,0,c):c\in\varepsilon\mathbb Z\}.$$
Applying $R_x$ to $(0,0,c)$ gives $(0,-2c/\sqrt5,c/\sqrt5)$; both entries are multiples of $\varepsilon$ only if $c=0$. Hence
$$\Lambda\cap R_z\Lambda\cap R_x\Lambda=\{0\}. \tag{1.1}$$
By rotation invariance, $\mu(\mathcal V_{R_z\Lambda})=\mu(\mathcal V_{R_x\Lambda})=1$, and all three events may be intersected. A distribution supported on the intersection (1.1) is supported at the single point $0$; by the structure theorem for distributions supported at a point it is a finite linear combination of derivatives of $\delta_0$.

Now use translation invariance by any nonzero $x\in\Lambda$. If $T$ is supported at $0$, its translate $T(\cdot-x)$ is supported at $x$. The events $\mathcal V_{\{0\}}$ and $\mathcal V_{\{x\}}$ both have probability one, and
$$\mathcal V_{\{0\}}\cap\mathcal V_{\{x\}}=\{0\}.$$
Thus $T=0$ almost surely, and $\mu=\delta_0$. $\square$

**Remark 1.2.** The same argument applies to any finite or countable lattice and to the finite-volume lattice Gibbs measures embedded in $\mathcal S'(\mathbb R^3)$: those measures are not rotation invariant in the first place. It shows that an “exact extra rotational symmetry” of a lattice family can only be achieved after leaving the class of measures supported on a single lattice (e.g. by a continuum momentum cutoff or by an annealed union of rotated lattices).

---

## 2. Haar-random orientation of the DGR lattice action

Let $\mu_\varepsilon$ be a finite-volume DGR lattice measure on $\Lambda_\varepsilon=\varepsilon\mathbb Z^3$ (torus understood), with action $S_\varepsilon$. For $R\in O(3)$ let $R_*\mu_\varepsilon$ be the pushforward under spatial rotations. Since rotations are Euclidean isometries, $R_*\mu_\varepsilon$ is the Gibbs measure of the action $S_{\varepsilon,R}(\phi)=S_\varepsilon(\phi\circ R^{-1})$ on the rotated lattice $R\Lambda_\varepsilon$.

### Theorem 2.1 (pure-gauge randomization and annealed/quenched identities)

Let $R$ be Haar-distributed on $O(3)$.

1. **No free-energy gap.** For every $R\in O(3)$, after the isometric change of variables the partition function satisfies $Z(S_{\varepsilon,R})=Z(S_\varepsilon)$. Equivalently, the quenched pressure and the annealed pressure coincide; Jensen's inequality has zero gap.
2. **Quenched and annealed laws.** Conditioned on $R$, the law is $\mu_{\varepsilon,R}=R_*\mu_\varepsilon$. The annealed marginal is
   $$\bar\mu_\varepsilon:=\int_{O(3)}R_*\mu_\varepsilon\,dR .$$
   For every bounded measurable $F$,
   $$\int F\,d\bar\mu_\varepsilon=\int_{O(3)}\int F\,d\mu_{\varepsilon,R}\,dR. \tag{2.1}$$
3. **Covariance and fourth-cumulant decomposition.** Since the DGR measure is even, all odd moments vanish. For every real $f\in\mathcal S(\mathbb R^3)$ define
   $$C_\varepsilon(f,f)=\int\varphi(f)^2\,\mu_\varepsilon(d\varphi),\qquad
   \kappa_4(\mu_\varepsilon;f)=\int\varphi(f)^4\,\mu_\varepsilon(d\varphi)-3C_\varepsilon(f,f)^2 .$$
   Then
   $$\mathrm{Var}_{\bar\mu_\varepsilon}(\varphi(f))
   =\int_{O(3)}C_\varepsilon(f\circ R^{-1},f\circ R^{-1})\,dR, \tag{2.2}$$
   and
   $$\kappa_4(\bar\mu_\varepsilon;f)
   =\int_{O(3)}\kappa_4(\mu_\varepsilon;f\circ R^{-1})\,dR
   +3\,\mathrm{Var}_R\!\left(C_\varepsilon(f\circ R^{-1},f\circ R^{-1})\right). \tag{2.3}$$
   In the free Gaussian case $\kappa_4(\mu_\varepsilon;\cdot)=0$, (2.3) reduces to the Gaussian-mixture identity of archived `smy4pcj4c/m7` Lemma 2.3.

### Proof

1. Conjugating $S_\varepsilon$ by the rotation $R$ is an isometry of the finite lattice and leaves the local quartic/mass sums invariant; hence $Z(S_{\varepsilon,R})=Z(S_\varepsilon)$. Thus the annealed pressure $\log\int Z_R\,dR=\log Z$ equals the quenched pressure. 
2. Immediate from the definition of the annealed marginal.
3. For fixed $R$, linearity and rotation covariance give
   $$\int\varphi(f)^2\,d\mu_{\varepsilon,R}
   =\int\varphi(f\circ R^{-1})^2\,d\mu_\varepsilon
   =C_\varepsilon(f\circ R^{-1},f\circ R^{-1})=:c_2(R).$$
   Similarly, with $c_4(R)=\int\varphi(f\circ R^{-1})^4\,d\mu_\varepsilon$,
   $$\kappa_4(\mu_{\varepsilon,R};f)=c_4(R)-3c_2(R)^2=\kappa_4(\mu_\varepsilon;f\circ R^{-1}).$$
   By (2.1),
   $$\kappa_4(\bar\mu_\varepsilon;f)=\int c_4(R)\,dR-3\left(\int c_2(R)\,dR\right)^2
   =\int(c_4(R)-3c_2(R)^2)\,dR+3\,\mathrm{Var}_R(c_2(R)),$$
   which is (2.3). Equation (2.2) is the same computation for the second moment. $\square$

### Proposition 2.2 (sample-wise randomization does not put rotated non-isotropic limits into the DGR set)

Let $\mu$ be a $B_3$-invariant accumulation point of the standard DGR family which is not $O(3)$-invariant, and let $R\in O(3)\setminus B_3$. Then $R_*\mu$ is not an accumulation point of the standard DGR family. Hence, under sample-wise Haar randomization, the quenched accumulation set contains non-$B_3$-invariant measures outside the standard accumulation set; only the annealed marginal (or the parameters $R\in B_3$) stays inside it.

### Proof

The stabilizer of $R_*\mu$ contains $R B_3R^{-1}$. If $R_*\mu$ were also an accumulation point of the standard family, it would be $B_3$-invariant as well (since every limit is $B_3$-invariant). It would then be invariant under the closed subgroup generated by $B_3$ and $RB_3R^{-1}$. Since the normalizer of $B_3$ in $O(3)$ is $B_3$, for $R\notin B_3$ this subgroup is all of $O(3)$ (archived `smy4pcj4c/m7` Lemma 4.1, or maximality of $B_3$ in $O(3)$). Thus $R_*\mu$ would be $O(3)$-invariant, and so would be $\mu=R^{-1}_*(R_*\mu)$, contradicting the hypothesis. $\square$

**Remark 2.3.** The annealed accumulation-set identity $\bar{\mathcal A}=\{\bar\mu:\mu\in\mathcal A\}$ and the shared-limit theorem for rotated families are archived `smy4pcj4c/m7` Theorems 1.2 and 4.2. Here we only retain the consequences needed for the random-action interpretation and the interacting cumulant identity (2.3); we do not reprove the symmetrization algebra.

---

## 3. Action-level covariantization of the lattice kinetic symbol

### Definition 3.1

For $\varepsilon>0$, $s\in(0,1]$ and $p\in\mathbb R^3$ set
$$K_\varepsilon^{\rm cov}(p):=\int_{O(3)}q_\varepsilon(Rp)^{2s}\,dR. \tag{3.1}$$
Because the Haar measure on $O(3)$ is invariant under all rotations and $q_\varepsilon(k)\ge0$, $K_\varepsilon^{\rm cov}$ is radial, nonnegative and continuous. Moreover $0\le q_\varepsilon(k)^2\le 12/\varepsilon^2$, so
$$0\le K_\varepsilon^{\rm cov}(p)\le (12/\varepsilon^2)^s. \tag{3.2}$$
Near $p=0$, $q_\varepsilon(k)^2/|k|^2\to1$ uniformly, hence $K_\varepsilon^{\rm cov}(p)\sim|p|^{2s}$. Moreover $K_\varepsilon^{\rm cov}(p)>0$ for every $p\ne0$ (for $p\ne0$, $q_\varepsilon(Rp)>0$ for almost every $R$), so $K_\varepsilon^{\rm cov}(2\pi\varepsilon^{-1}e_1)\ne0=K_\varepsilon^{\rm cov}(0)$: it is a continuum Fourier multiplier, not a symbol on the fixed cubic lattice.

### Theorem 3.2 (exact small-momentum expansion and the $s=1$ closed form)

For every fixed $p\in\mathbb R^3$ and $s\in(0,1]$,
$$K_\varepsilon^{\rm cov}(p)
=|p|^{2s}-\frac{s}{20}\,\varepsilon^2|p|^{2s+2}
+\frac{s(41s-5)}{30240}\,\varepsilon^4|p|^{2s+4}
+O(\varepsilon^6|p|^{2s+6}),\qquad \varepsilon\to0. \tag{3.3}$$
In contrast, the un-averaged spectral lattice symbol has
$$q_\varepsilon(p)^{2s}
=|p|^{2s}-\frac{s}{12}\,\varepsilon^2|p|^{2s+2}\Bigl(\frac35+h_4(\hat p)\Bigr)
+O(\varepsilon^4|p|^{2s+4}). \tag{3.4}$$
At $s=1$ the average (3.1) is exact:
$$K_\varepsilon^{\rm cov}(p)=\frac{6}{\varepsilon^2}
\left(1-\frac{\sin(\varepsilon|p|)}{\varepsilon|p|}\right). \tag{3.5}$$

### Proof

Write $p_j=|p|\hat p_j$ and let
$$a_{2n}(u)=\sum_{j=1}^3u_j^{2n},\qquad |u|=1 .$$
Taylor expansion of $2(1-\cos(\varepsilon p_j))/\varepsilon^2$ gives
$$q_\varepsilon(p)^2
=|p|^2\left[1-\frac{\varepsilon^2}{12}|p|^2a_4(\hat p)
+\frac{\varepsilon^4}{360}|p|^4a_6(\hat p)
+O(\varepsilon^6|p|^6)\right].$$
Raising to the power $s$ yields
$$\begin{aligned}
q_\varepsilon(p)^{2s}
={}&|p|^{2s}\Bigl[1-\frac{s}{12}\varepsilon^2|p|^2a_4
+\varepsilon^4|p|^4\Bigl(\frac{s}{360}a_6+\frac{s(s-1)}{288}a_4^2\Bigr)
+O(\varepsilon^6|p|^6)\Bigr] \\
={}&|p|^{2s}-\frac{s}{12}\varepsilon^2|p|^{2s+2}a_4
+\varepsilon^4|p|^{2s+4}\Bigl(\frac{s}{360}a_6+\frac{s(s-1)}{288}a_4^2\Bigr)
+O(\varepsilon^6|p|^{2s+6}).
\end{aligned} \tag{3.6}$$
For $u$ uniform on $S^2$ one has the exact moments
$$\mathbb E[u_1^{2a}u_2^{2b}u_3^{2c}]
=\frac{(2a-1)!!(2b-1)!!(2c-1)!!}{(2(a+b+c)+1)!!}. \tag{3.7}$$
(Proof: multiply standard Gaussian moments by the radius moment $\mathbb E|Z|^{2N}=(2N+1)!!$.) Hence
$$\langle a_4\rangle=\frac35,\qquad
\langle a_6\rangle=\frac37,\qquad
\langle a_4^2\rangle=\frac{41}{105}. \tag{3.8}$$
Indeed $a_4^2=\sum_i u_i^8+2\sum_{i<j}u_i^4u_j^4$, and (3.7) gives $3\cdot\frac19+6\cdot\frac1{105}=\frac13+\frac{2}{35}=\frac{41}{105}$. Averaging (3.6) over $R$ replaces $u$ by $R\hat p$; Haar invariance gives (3.3). The coefficient of $\varepsilon^2$ is $-\frac{s}{12}\cdot\frac35=-\frac{s}{20}$. The coefficient of $\varepsilon^4$ is
$$\frac{s}{360}\cdot\frac37+\frac{s(s-1)}{288}\cdot\frac{41}{105}
=\frac{s}{840}+\frac{41s(s-1)}{30240}
=\frac{s(41s-5)}{30240}.$$
Equation (3.4) is just (3.6) without averaging. For $s=1$, averaging $\sum_{j=1}^3\cos(\varepsilon (Rp)_j)$ over $R\in O(3)$ gives $3\sin(\varepsilon|p|)/(\varepsilon|p|)$ by the elementary spherical average $\frac12\int_{-1}^1\cos(\varepsilon|p|t)\,dt=\sin(\varepsilon|p|)/(\varepsilon|p|)$. Hence $K_\varepsilon^{\rm cov}(p)=\frac{2}{\varepsilon^2}(3-3\sin(\varepsilon|p|)/(\varepsilon|p|))$, which is (3.5). $\square$

**Remark 3.3 (anisotropy removed, isotropic correction retained).** Averaging the symbol removes the $h_4$ term at order $\varepsilon^2$ and every anisotropic spherical harmonic at all orders, because $K_\varepsilon^{\rm cov}$ is radial. It does not remove the isotropic lattice correction $-\frac{s}{20}\varepsilon^2|p|^{2s+2}$: the average of $a_4$ is $3/5$, not zero. Thus “covariantizing the kinetic symbol” does not simply send $q_\varepsilon^{2s}$ to $|p|^{2s}+O(\varepsilon^4)$; the leading correction is an isotropic higher-derivative term of the same order $\varepsilon^2$.

### Theorem 3.4 (orientational variance and the two averages)

Let $m>0$, $C(p)=(|p|^{2s}+m^2)^{-1}$, and for $R\in O(3)$ let
$$C_{\varepsilon,R}(p)=\bigl(q_\varepsilon(Rp)^{2s}+m^2\bigr)^{-1},\qquad
\bar C_\varepsilon(p):=\int_{O(3)}C_{\varepsilon,R}(p)\,dR. \tag{3.9}$$
Then for fixed $p$,
$$C_{\varepsilon,R}(p)=C(p)+\frac{s}{12}\varepsilon^2|p|^{2s+2}C(p)^2
\Bigl(\frac35+h_4(R\hat p)\Bigr)+O(\varepsilon^4), \tag{3.10}$$
uniformly in $R$, and
$$\mathrm{Var}_{R\in O(3)}C_{\varepsilon,R}(p)
=\frac{s^2}{4725}\,\varepsilon^4|p|^{4s+4}C(p)^4+O(\varepsilon^6), \tag{3.11}$$
$$\bar C_\varepsilon(p)
=C(p)+\frac{s}{20}\varepsilon^2|p|^{2s+2}C(p)^2
+\varepsilon^4\left[-\frac{s(41s-5)}{30240}|p|^{2s+4}C(p)^2
+\frac{41s^2}{15120}|p|^{4s+4}C(p)^3\right]+O(\varepsilon^6). \tag{3.12}$$
On the other hand, the Gaussian with the averaged kinetic symbol has covariance
$$\frac{1}{K_\varepsilon^{\rm cov}(p)+m^2}
=C(p)+\frac{s}{20}\varepsilon^2|p|^{2s+2}C(p)^2
+\varepsilon^4\left[-\frac{s(41s-5)}{30240}|p|^{2s+4}C(p)^2
+\frac{s^2}{400}|p|^{4s+4}C(p)^3\right]+O(\varepsilon^6). \tag{3.13}$$
Consequently,
$$\bar C_\varepsilon(p)-\frac{1}{K_\varepsilon^{\rm cov}(p)+m^2}
=\frac{s^2}{4725}\,\varepsilon^4|p|^{4s+4}C(p)^3+O(\varepsilon^6). \tag{3.14}$$

### Proof

From (3.6) for the rotated variable,
$$q_\varepsilon(Rp)^{2s}=|p|^{2s}+\varepsilon^2K_2(R)+\varepsilon^4K_4(R)+O(\varepsilon^6),$$
where
$$K_2(R)=-\frac{s}{12}|p|^{2s+2}a_4(R\hat p),\qquad
K_4(R)=|p|^{2s+4}\Bigl(\frac{s}{360}a_6(R\hat p)+\frac{s(s-1)}{288}a_4(R\hat p)^2\Bigr).$$
Since $|p|^{2s}+m^2>0$, Taylor expansion of $(X+m^2)^{-1}$ gives
$$C_{\varepsilon,R}=C-\varepsilon^2C^2K_2-\varepsilon^4C^2K_4+\varepsilon^4C^3K_2^2+O(\varepsilon^6), \tag{3.15}$$
uniformly in $R$ for bounded $Rp$. Averaging and using (3.8) gives (3.12). For the variance, the leading fluctuating term is $-\varepsilon^2C^2K_2(R)=\varepsilon^2(s/12)|p|^{2s+2}C^2[a_4(R\hat p)]$; its centered version is $\varepsilon^2(s/12)|p|^{2s+2}C^2 h_4(R\hat p)$. By (3.7),
$$\mathbb E[h_4(u)^2]=\langle a_4^2\rangle-\frac65\langle a_4\rangle+\frac9{25}
=\frac{41}{105}-\frac{9}{25}=\frac{16}{525}. \tag{3.16}$$
Hence
$$\mathrm{Var}_R C_{\varepsilon,R}
=\varepsilon^4\frac{s^2}{144}|p|^{4s+4}C^4\cdot\frac{16}{525}+O(\varepsilon^6)
=\varepsilon^4\frac{s^2}{4725}|p|^{4s+4}C^4+O(\varepsilon^6),$$
which is (3.11). Equation (3.13) follows by expanding $(K_\varepsilon^{\rm cov}+m^2)^{-1}$ using (3.3). Subtracting (3.13) from (3.12), the coefficient of $\varepsilon^4|p|^{4s+4}C^3$ is
$$\frac{41s^2}{15120}-\frac{s^2}{400}
=s^2\frac{16400-15120}{6048000}
=\frac{s^2}{4725},$$
which proves (3.14). $\square$

**Interpretation.** “Averaging the action” gives the Gaussian with covariance $(K_\varepsilon^{\rm cov}+m^2)^{-1}$ (or, with interaction, a Gibbs measure with symmetrized kinetic term). “Averaging the measure” gives the annealed law with covariance $\bar C_\varepsilon$. They differ by the positive Jensen/orientational-variance term $C^3\mathrm{Var}(K_2)\varepsilon^4=\frac{s^2}{4725}\varepsilon^4|p|^{4s+4}C^3$, and the difference is not a reinterpretation: it changes the covariance at order $\varepsilon^4$.

---

## 4. Unconditional comparison in the free Gaussian sector

### Theorem 4.1 (free covariant Gaussian comparison)

Let $m>0$, $0<s\le1$, and let $\gamma_\varepsilon^{\rm sym}$ be the centred Gaussian field on $\mathcal S'(\mathbb R^3)$ with covariance spectral density
$$\widehat C_\varepsilon^{\rm sym}(p)=\frac{1}{K_\varepsilon^{\rm cov}(p)+m^2}, \tag{4.1}$$
where $K_\varepsilon^{\rm cov}$ is defined in (3.1). Then:

1. For every $\varepsilon>0$, $\gamma_\varepsilon^{\rm sym}$ is translation- and $O(3)$-invariant.
2. $\gamma_\varepsilon^{\rm sym}\Rightarrow\gamma$ weakly on $\mathcal S'(\mathbb R^3)$ as $\varepsilon\downarrow0$, where $\gamma$ is the centred fractional Gaussian field with covariance $\widehat C(p)=(|p|^{2s}+m^2)^{-1}$. Thus its unique limit is the same $O(3)$-invariant free limit as for the DGR spectral lattice covariance (cf. archived `smy4920nh/m3` and `smy4pcj4c/m3`).
3. For every $f\in\mathcal S(\mathbb R^3)$,
   $$\mathbb E_{\gamma_\varepsilon^{\rm sym}}|\varphi(f)|^2
   =\mathbb E_\gamma|\varphi(f)|^2
   +\frac{s}{20}\varepsilon^2 I_s(f)+O(\varepsilon^4), \tag{4.2}$$
   where
   $$I_s(f)=\int_{\mathbb R^3}|\widehat f(p)|^2\frac{|p|^{2s+2}}{(|p|^{2s}+m^2)^2}\frac{d^3p}{(2\pi)^3}<\infty. \tag{4.3}$$

### Proof

1. $K_\varepsilon^{\rm cov}$ is radial by construction, so the covariance is rotation invariant; radial symbols give translation-invariant fields.
2. $K_\varepsilon^{\rm cov}(p)\to|p|^{2s}$ for every fixed $p$ as $\varepsilon\to0$ by (3.3). Also $0\le \widehat C_\varepsilon^{\rm sym}(p)\le m^{-2}$, so for $f\in\mathcal S$ dominated convergence gives
   $$\mathbb E_{\gamma_\varepsilon^{\rm sym}}|\varphi(f)|^2
   =\int|\widehat f(p)|^2\widehat C_\varepsilon^{\rm sym}(p)\frac{d^3p}{(2\pi)^3}
   \longrightarrow\int|\widehat f(p)|^2 C(p)\frac{d^3p}{(2\pi)^3}.$$
   Gaussian characteristic functionals converge pointwise on $\mathcal S$; since the covariances are uniformly bounded by $m^{-2}$ on $L^2$, the Gaussian measures are tight on $\mathcal S'(\mathbb R^3)$ (standard white-noise/Gaussian-measure tightness), hence weak convergence follows.
3. Insert the expansion (3.13) into the variance integral. The leading correction is $\frac{s}{20}\varepsilon^2|p|^{2s+2}C(p)^2$; the integral converges because $\widehat f$ is Schwartz and $|p|^{2s+2}C(p)^2\sim|p|^{2-2s}$ at infinity, while near zero it is bounded by $|p|^{2s+2}/m^4$. The $O(\varepsilon^4)$ remainder is integrable for the same reason (all terms have at worst polynomial growth in $p$ times a power of $C$, and $\widehat f$ decays faster than any polynomial). $\square$

**Remark 4.2.** The standard un-averaged spectral lattice free covariance has an additional anisotropic order-$\varepsilon^2$ term proportional to $h_4(\hat p)$ (formula (3.10) without averaging). At the level of symbols, Theorem 4.1 therefore shows exactly what action-level Haar averaging buys in the free sector: it removes the leading anisotropic $h_4$ correction and leaves only an isotropic higher-derivative correction. It does not by itself give an interacting comparison.

---

## 5. Reflection positivity of the action-averaged symbol

### Theorem 5.1 ($s=1$ action-averaged Gaussian is not reflection positive)

Let $s=1$, $m>0$, $\varepsilon>0$, and let $\gamma_\varepsilon^{\rm sym}$ be the $O(3)$-invariant Gaussian field with spectral density
$$\widehat C_\varepsilon^{\rm sym}(p)=\left[\frac{6}{\varepsilon^2}\left(1-\frac{\sin(\varepsilon|p|)}{\varepsilon|p|}\right)+m^2\right]^{-1}, \tag{5.1}$$
which is the $s=1$ case of (4.1) and (3.5). Then $\gamma_\varepsilon^{\rm sym}$ is not reflection positive in any hyperplane. In particular, reflection positivity of the massive nearest-neighbor lattice Laplacian at $s=1$ is destroyed by Haar-averaging its kinetic symbol over $O(3)$.

### Proof

We use the Stieltjes criterion: if $\gamma_\varepsilon^{\rm sym}$ were reflection positive in the hyperplane $x_1=0$, then for almost every transverse momentum $p_\perp\in\mathbb R^2$ the function
$$z=p_1^2\longmapsto F_{p_\perp}(z):=\widehat C_\varepsilon^{\rm sym}\bigl(\sqrt z,p_\perp\bigr) \tag{5.2}$$
would be analytic in the upper half-plane $\mathbb H$ (indeed Stieltjes).

Because $\sin w/w$ is an even entire function of $w$ and hence an entire function of $w^2$, the right-hand side of (5.1) is an entire function of $p_1^2$ except for its poles. Put
$$\lambda:=1+\frac{\varepsilon^2m^2}{6}>1.$$
We claim that the equation
$$\sin w=\lambda w,\qquad w\in\mathbb C, \tag{5.3}$$
has a solution $w_0=x_0+iy_0$ with $x_0>0$ and $y_0>0$. To prove this, let $y_*>0$ be the unique solution of $\sinh y/y=\lambda$ (the function $\sinh y/y$ increases from $1$ to $+\infty$ on $(0,\infty)$). For an integer $n$ large enough, define for $y\ge y_*$
$$\delta(y):=\arcsin\!\left(\frac{\lambda y}{\sinh y}\right)\in(0,\pi/2],\qquad
x(y):=2\pi n+\frac\pi2-\delta(y).$$
Then $\sin x=\cos\delta>0$, $\cos x=\sin\delta>0$. Consider
$$H(y):=\cos\delta(y)\cosh y-\lambda x(y).$$
At $y=y_*$, $\delta=\pi/2$, so $H(y_*)=-\lambda(2\pi n)<0$. As $y\to\infty$, $\delta(y)\sim2\lambda y e^{-y}\to0$ and $\cosh y\to\infty$, so $H(y)\to+\infty$. By continuity there is $y_0>y_*$ with $H(y_0)=0$. Setting $x_0=x(y_0)$, the equations
$$\sin x_0\cosh y_0=\lambda x_0,\qquad \cos x_0\sinh y_0=\lambda y_0$$
hold, so $\sin(x_0+iy_0)=\lambda(x_0+iy_0)$. This proves (5.3).

Now choose any $p_\perp\in\mathbb R^2$ and set
$$z_0:=\frac{w_0^2}{\varepsilon^2}-|p_\perp|^2 . \tag{5.4}$$
Since $\operatorname{Im}(w_0^2)=2x_0y_0>0$, one has $\operatorname{Im}z_0>0$, so $z_0\in\mathbb H$. By (5.3),
$$\frac{\sin w_0}{w_0}=\lambda=1+\frac{\varepsilon^2m^2}{6}.$$
Writing $w_0=\varepsilon\sqrt{z_0+|p_\perp|^2}$, the denominator in (5.1) at $p_1^2=z_0$ is
$$\frac{6}{\varepsilon^2}\left(1-\frac{\sin w_0}{w_0}\right)+m^2
=\frac{6}{\varepsilon^2}(1-\lambda)+m^2=0 .$$
Thus $F_{p_\perp}$ has a pole at $z_0\in\mathbb H$ for every $p_\perp$, contradicting analyticity of a Stieltjes function in the upper half-plane. Therefore $\gamma_\varepsilon^{\rm sym}$ is not reflection positive in $x_1=0$. Since $\gamma_\varepsilon^{\rm sym}$ is $O(3)$-invariant, reflection positivity in any hyperplane would imply it in $x_1=0$ after rotation; so it fails in every hyperplane. $\square$

**Numerical certificate.** For $\varepsilon=1$, $m=1$, so $\lambda=7/6$, the root of (5.3) nearest the real axis with $x_0,y_0>0$ is
$$w_0=7.478802121606716\ldots+2.928611091298375\ldots i,\qquad
w_0^2=47.35571825007326\ldots+43.80500568592650\ldots i .$$
Thus $z_0=w_0^2-|p_\perp|^2$ lies in the upper half-plane; `verify.py` checks the root and the positivity of its imaginary part.

### Proposition 5.2 (a reflection-positive $O(3)$-covariant radial symbol)

For $0<s\le1$, $a\ge0$ and $m>0$, the centred Gaussian field with spectral density
$$\widehat C_{s,a,m}(p)=\frac{1}{|p|^{2s}+a|p|^2+m^2} \tag{5.5}$$
is translation- and $O(3)$-invariant and reflection positive in every hyperplane (in particular in every coordinate hyperplane). At $a=0$ this is the massive fractional Gaussian field of archived `smy45encj/m1`; adding $a|p|^2$ preserves reflection positivity.

### Proof

Let $F(t)=t^s+at$. For $t\in\mathbb H$ (upper half-plane) and $0<s\le1$ (with $s=1$ trivial), $\operatorname{Im}t^s>0$ and $a\operatorname{Im}t\ge0$, so $\operatorname{Im}F(t)\ge0$ and indeed $>0$ if $a>0$ or $t^s$ nonreal. Thus $F(t)+m^2$ has no zeros in $\mathbb H$. For fixed $p_\perp\in\mathbb R^2$, set $z\mapsto F(z+|p_\perp|^2)+m^2$. It is analytic on $\mathbb C\setminus(-\infty,0]$ (the branch cut can only occur when $z+|p_\perp|^2\le0$, i.e. on the negative real axis), positive for $z>0$, and for $z\in\mathbb H$ one has $\operatorname{Im}(z+|p_\perp|^2)>0$, so
$$\operatorname{Im}\widehat C_{s,a,m}\bigl(\sqrt z,p_\perp\bigr)
=-\frac{\operatorname{Im}\bigl(F(z+|p_\perp|^2)+m^2\bigr)}
{|F(z+|p_\perp|^2)+m^2|^2}\le0 .$$
By the Stieltjes criterion, $\widehat C_{s,a,m}$ is reflection positive in $x_1=0$; $O(3)$ invariance gives all hyperplanes. $\square$

**Remark 5.3.** Proposition 5.2 shows that there is no blanket incompatibility between $O(3)$-covariant radial symbols and reflection positivity. The failure in Theorem 5.1 is specific to the actual Haar average of the cubic lattice symbol: its small-momentum correction has the negative sign $-\frac{s}{20}\varepsilon^2|p|^{2s+2}$ (and at $s=1$ the sinc profile has complex zeros). Whether for $0<s<1$ every radial symbol with the exact DGR lattice-average profile fails reflection positivity is not proved here; Theorem 5.1 settles the $s=1$ endpoint exactly.

---

## 6. Obstructions to an unconditional interacting comparison

### Theorem 6.1 (annealed comparison is equivalent to the open $O(3)$ problem in the singleton case)

Let $(\mu_{\varepsilon_n,M_n})$ be a DGR sequence with a singleton accumulation set $\{\mu\}$, and let $\bar\mu=\int_{O(3)}R_*\mu\,dR$. Then the annealed random-orientation sequence $\bar\mu_{\varepsilon_n,M_n}=\int R_*\mu_{\varepsilon_n,M_n}\,dR$ has unique accumulation point $\bar\mu$, and
$$\bar\mu=\mu\quad\Longleftrightarrow\quad \mu\ \text{is }O(3)\text{-invariant}. \tag{6.1}$$
Consequently, if $\mu$ is not $O(3)$-invariant, the annealed random-action limit and the DGR limit are distinct measures. In particular, an unconditional theorem identifying the annealed limit with the DGR limit would already prove $O(3)$ invariance of the DGR accumulation point.

### Proof

By archived `smy4pcj4c/m7` Theorem 1.2, the accumulation set of the annealed sequence is exactly $\{\bar\mu\}$. The implication $\mu$ $O(3)$-invariant $\Rightarrow\bar\mu=\mu$ is immediate. Conversely, if $\bar\mu=\mu$, then for every $R_0\in O(3)$,
$$\mu=\int_{O(3)}R_*\mu\,dR.$$
Taking the pushforward by $R_0$ and using Haar invariance gives $R_{0*}\mu=\int (R_0R)_*\mu\,dR=\bar\mu=\mu$; thus $\mu$ is invariant under every $R_0\in O(3)$. $\square$

### Proposition 6.2 (no unconditional comparison from the orientation average of the measure)

Under the hypotheses of Theorem 6.1, if $\mu$ is not $O(3)$-invariant, then for every $R\in O(3)\setminus B_3$, the rotated measure $R_*\mu$ is not $B_3$-invariant and hence is not an element of the standard DGR accumulation set $\{\mu\}$. Thus the Haar-random-orientation Gibbs ensemble has quenched limits outside the DGR set; the only $O(3)$-invariant object canonically produced by the ensemble is the annealed average $\bar\mu$, which is a different measure.

### Proof

This is Proposition 2.2 with the singleton accumulation set. Explicitly, if $R_*\mu$ were $B_3$-invariant, then $\mu$ would be invariant under $R^{-1}B_3R$ as well as $B_3$; by maximality of $B_3$ in $O(3)$ and the fact that $R\notin B_3$ does not normalize $B_3$, the generated closed subgroup is $O(3)$, forcing $\mu$ to be $O(3)$-invariant, contradiction. $\square$

### Scope and open statements

- We did **not** construct an interacting $O(3)$-covariant measure whose accumulation set is identified with the DGR one, nor prove existence of a weak limit of any interacting covariant lattice/momentum cutoff.
- The free Gaussian comparison (Theorem 4.1) is unconditional and exact; it shows that in the Gaussian sector the action-level covariantization converges to the same $O(3)$ fractional free field as DGR.
- For the interacting theory, Theorem 5.1 shows that one natural action-level Haar covariantization at $s=1$ fails reflection positivity, while Theorem 6.1/Proposition 6.2 show that averaging the law cannot yield an unconditional comparison: it either produces a distinct annealed measure or leaves non-isotropic quenched limits outside the DGR set. These are the exact obstructions, not proofs of $O(3)$ invariance, clustering, or a mass gap for DGR.

---

## 7. Verification summary

`verify.py` checks deterministically:

1. the spherical moment formula (3.7) and the values (3.8) and $\mathbb E[h_4^2]=16/525$;
2. the symbolic expansion coefficients in (3.3), (3.4), (3.10), (3.12), (3.13), and the identity (3.14) with coefficient $1/4725$;
3. the exact $s=1$ series identity (3.5) and its Taylor coefficients $-\frac1{20}p^4+\frac1{840}\varepsilon^2 p^6-\cdots$;
4. the exact lattice no-go lattice intersections (1.1) using the irrationality of $\sqrt5$, and that $R_z,R_x\notin B_3$;
5. the complex root $w_0$ of $\sin w=(7/6)w$ at $\varepsilon=m=1$, with positive real and imaginary parts, and $\operatorname{Im}(w_0^2)>0$;
6. the real positivity of $K_\varepsilon^{\rm cov}$ on sample points and the sign of the first corrections.

Saved output is in `verify_output.txt`.

---

## References to archived results used

- `results/fractional_qft_string_findings/README.md` (`smy45encj/m1`): reflection positivity of the massive spectral fractional Gaussian covariance $(|p|^{2s}+\mu^{2s})^{-1}$ for $0<s\le1$.
- `results/fractional_interacting_qft_findings/README.md` (`smy4920nh/m3,m7`): DGR lattice $B_3$ symmetry, free orientational universality, quartic-moment OS0 reduction, non-Gaussianity caveats.
- `results/fractional_open_qft_findings/README.md` (`smy4nezdq/m3,m7`): group maximality of $B_3$ in $O(3)$, one-rotation criterion, OS checklist.
- `results/fractional_open_qft_ii_findings/README.md` (`smy4pcj4c/m3,m5,m7`): spectral/integral lattice symbols and anisotropy expansion (3.4), Gaussian Stieltjes criterion, Haar symmetrization set identity, non-preservation of reflection positivity, and shared-limit theorem.
- `results/fractional_open_qft_ii_findings/swarm_smy4pcj4c_m7/report.md`: detailed proofs of the symmetrization algebra and the Gaussian-mixture cumulant formula quoted in §2.
