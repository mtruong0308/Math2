# Full local conformal anomaly and Polyakov formula for the conformal fractional Laplacian $P_{1/2}$ on $S^2$

**Swarm `smy52f1ow`, member `m2`, direction `d7` (target Q1).**

**Status.** Complete proof of Theorems 1–2 and Corollaries 3–5 below, with deterministic numerical verification in `verify.py` (saved output `verify_output.txt` ending in `ALL CHECKS PASSED`). Imported classical and archived inputs are listed explicitly in §1 and separated in `sources.md`. This report does **not** re-prove the archived spectrum, positivity, constant-Weyl anomaly, or determinant of $P_{1/2}$ on $S^2$; it extends the archived constant-Weyl result to the full nonconstant-Weyl anomaly.

---

## 0. Summary

Let $(S^2,g)$ be the unit round sphere, with area $4\pi$, scalar curvature $R_g=2$, and Laplace–Beltrami operator $\Delta_g$ of nonpositive spectrum. The Branson–Graham–Zworski conformal fractional Laplacian of order $2s$ on $S^2$ is
$$P_s^{S^2}=\frac{\Gamma(\mathcal A+\frac12+s)}{\Gamma(\mathcal A+\frac12-s)},\qquad
\mathcal A=\sqrt{-\Delta_{S^2}+\tfrac14}.$$
At $s=\frac12$, $P:=P_{1/2}^{S^2}=\mathcal A$ has eigenvalues $k+\frac12$ with multiplicity $2k+1$ ($k\ge0$). The archived result gives
$$\zeta_P(0)=\frac1{12},\qquad
\det\nolimits_\zeta P=\frac{2^{1/12}e^{1/12}}{A_G}.$$

The new results of this report are:

1. **Full local conformal anomaly at $s=\frac12$ (Theorem 1).** For every $f\in C^\infty(S^2)$,
   $$\left.\frac{d}{dt}\right|_{t=0}\log\det\nolimits_\zeta P_{1/2}^{e^{2tf}g}
   =-\frac{1}{96\pi}\int_{S^2} f(x)\,R_g(x)\,dA_g(x)
   =-\frac{1}{48\pi}\int_{S^2} f\,dA_g. \tag{0.1}$$
   Equivalently, writing the variation as $\delta_f\log\det=\int f\,\langle T\rangle\,dA_g$, the local anomaly density of $\log\det_\zeta P_{1/2}$ is
   $$\langle T\rangle_{\log\det P_{1/2}}=-\frac{1}{96\pi}R_g. \tag{0.2}$$
   For the scalar partition function $Z=(\det_\zeta P_{1/2})^{-1/2}$ (up to a metric-independent normalization), the trace anomaly is $+\frac{1}{192\pi}R_g$.

2. **Finite nonconstant-Weyl (Polyakov) formula (Theorem 2).** For every $\omega\in C^\infty(S^2)$,
   $$\boxed{\ 
   \log\frac{\det_\zeta P_{1/2}^{e^{2\omega}g}}{\det_\zeta P_{1/2}^{g}}
   =-\frac{1}{96\pi}\int_{S^2}\left(2\omega+|\nabla_g\omega|_g^2\right)\,dA_g\ } \tag{0.3}$$
   and therefore
   $$\boxed{\ 
   \det\nolimits_\zeta P_{1/2}^{e^{2\omega}g}
   =\frac{2^{1/12}e^{1/12}}{A_G}\,
   \exp\!\left[-\frac{1}{96\pi}\int_{S^2}\left(2\omega+|\nabla_g\omega|_g^2\right)dA_g\right]\ }. \tag{0.4}$$
   Equation (0.3) is the full nonconstant-Weyl extension of the archived constant-Weyl law $\det_\zeta P^{g_\lambda}=\lambda^{-1/12}\det_\zeta P^{g}$ (take $\omega=\log\lambda$).

3. **General conformal order $0<s<1$ (Theorem 2′).** On the round sphere $(S^2,g)$ and all its conformal metrics, the same argument gives, for every $0<s<1$ and every $\omega\in C^\infty(S^2)$,
   $$\log\frac{\det_\zeta P_s^{e^{2\omega}g}}{\det_\zeta P_s^{g}}
   =-\frac{s\,\zeta_{P_s^g}(0)}{4\pi}\int_{S^2}\left(2\omega+|\nabla_g\omega|_g^2\right)dA_g, \tag{0.5}$$
   where $\zeta_{P_s}(0)$ is conformally invariant (and hence may be evaluated on the round metric). At $s=\frac12$, with the archived value $\zeta_P(0)=\frac1{12}$, (0.5) reduces to (0.3). The same argument applies on any closed surface on which the conformally covariant family $P_s$ is defined and positive.

4. **Sharp consequences.**
   - *Möbius invariance* (Corollary 3): for the special-conformal conformal factors $\omega_a(x)=\log\frac{1-|a|^2}{1-2a\cdot x+|a|^2}$ ($x\in S^2$, $|a|<1$), the integral in (0.3) vanishes identically, so the determinant is unchanged, as required because $e^{2\omega_a}g$ is round of the same area.
   - *Explicit nonconstant example* (Corollary 4): for $\omega(x)=a\cos\theta$,
     $$\log\frac{\det_\zeta P_{1/2}^{e^{2a\cos\theta}g}}{\det_\zeta P_{1/2}^{g}}=-\frac{a^2}{36}. \tag{0.6}$$
   - *Second variation* (Corollary 5): for every smooth $\omega$,
     $$\left.\frac{d^2}{dt^2}\right|_{t=0}\log\det\nolimits_\zeta P_{1/2}^{e^{2t\omega}g}
     =-\frac{1}{48\pi}\int_{S^2}|\nabla_g\omega|_g^2\,dA_g, \tag{0.7}$$
     i.e. $-\frac{l(l+1)}{48\pi}$ for $\omega$ a normalized degree-$l$ spherical harmonic.
   - *Independent spectral check* (Proposition 6): direct zeta-regularized eigenvalue perturbation of $P(t)=e^{-t\omega/2}Pe^{-t\omega/2}$ for the zonal harmonics $\omega=P_l(\cos\theta)$, $l=1,2$, gives second variations $-\frac1{18}$ and $-\frac1{10}$, exactly matching (0.7).

---

## 1. Setup, imported facts, and the classical anomaly lemma

### 1.1 Imported archived and classical inputs

**(A1) Conformal fractional Laplacian on $S^2$.** From the archived report `swarm_smy45encj_m5` (and `swarm_smy50crzj_m2`):
$$P_s^{S^2}=\frac{\Gamma(\mathcal A+\frac12+s)}{\Gamma(\mathcal A+\frac12-s)},\qquad
\mathcal A=\sqrt{-\Delta_{S^2}+\tfrac14},\qquad
P_s^{S^2}Y_k=\frac{\Gamma(k+1+s)}{\Gamma(k+1-s)}\,Y_k, \tag{1.1}$$
where $Y_k$ is a spherical harmonic of degree $k$ ($\dim\mathcal H_k=2k+1$). The family is the Branson–Graham–Zworski conformal fractional Laplacian of order $2s$; for $\bar g=u^{4/(2-2s)}g=u^{2/(1-s)}g$,
$$P_s^{\bar g}(\varphi)=u^{-(1+s)/(1-s)}P_s^{g}(u\varphi). \tag{1.2}$$
Writing $\bar g=e^{2\omega}g$, so $u=e^{(1-s)\omega}$, this is equivalent to
$$P_s^{e^{2\omega}g}=e^{-(1+s)\omega}P_s^{g}e^{(1-s)\omega}. \tag{1.3}$$
Thus $P_s$ is conformally covariant of bidegree $(a,b)=(1-s,1+s)$ in the notation of (L1) below, and has order $\alpha=2s$, so $a-b=-2s=-\alpha$. For $0<s<1$, $P_s^{S^2}$ is positive and invertible; moreover, for every $g_\omega=e^{2\omega}g$, $P_s^{g_\omega}=e^{-\omega}\bigl(e^{-s\omega}P_s^{S^2}e^{-s\omega}\bigr)e^{\omega}$ is similar to a positive self-adjoint operator, hence positive and invertible as well. This allows Lemma 1 to be applied along the whole path $g_t=e^{2t\omega}g$.

**(A2) Archived $s=\frac12$ data.** At $s=\frac12$, $P:=P_{1/2}^{S^2}=\mathcal A$ has spectrum
$$\lambda_k=k+\tfrac12,\qquad \operatorname{mult}=2k+1\quad(k\ge0), \tag{1.4}$$
heat trace $K_P(t)=\frac12\operatorname{csch}(t/2)\coth(t/2)$, zeta function
$$\zeta_P(w)=2(2^{w-1}-1)\zeta_R(w-1),\qquad
\zeta_P(0)=\frac1{12},\qquad
\zeta_P'(0)=\log A_G-\frac{1+\log2}{12}, \tag{1.5}$$
and zeta determinant
$$\det\nolimits_\zeta P=\frac{2^{1/12}e^{1/12}}{A_G}. \tag{1.6}$$
Under $g_\lambda=\lambda^2g$, $P^{g_\lambda}=\lambda^{-1}P^g$, so
$$\log\det\nolimits_\zeta P^{g_\lambda}-\log\det\nolimits_\zeta P^g=-\frac1{12}\log\lambda
=-2s\zeta_P(0)\log\lambda\big|_{s=1/2}. \tag{1.7}$$

**(A3) Two-dimensional curvature variation.** With $\Delta_g=\operatorname{div}_g\nabla_g$ (nonpositive spectrum), for $g_t=e^{2t\omega}g$ one has
$$R_{g_t}=e^{-2t\omega}\bigl(R_g-2t\Delta_g\omega\bigr),\qquad
dvol_{g_t}=e^{2t\omega}dvol_g, \tag{1.8}$$
hence
$$R_{g_t}dvol_{g_t}=\bigl(R_g-2t\Delta_g\omega\bigr)dvol_g. \tag{1.9}$$

**(A4) Hurwitz zeta values.** $\zeta_H(-1,\frac12)=\frac1{24}$, $\zeta_H(-1,\frac32)=-\frac{11}{24}$, $\zeta_H(s,\frac12)=(2^s-1)\zeta_R(s)$, and $\zeta_H(s,\frac32)=(2^s-1)\zeta_R(s)-2^s$.

### 1.2 The classical canonical-trace local anomaly lemma

We use the following standard result of pseudodifferential calculus (Paycha–Rosenberg, *Conformal anomalies via canonical traces*, arXiv:math/0508290; Kontsevich–Vishik; Wodzicki; Okikiolu). All hypotheses are stated explicitly because they are used below.

**Lemma 1 (local conformal anomaly of a zeta determinant).** Let $M$ be a closed manifold, and let $g\mapsto A_g$ be a smooth family of positive admissible classical pseudodifferential operators on $M$ of fixed order $\alpha>0$, with spectral cut independent of $g$. Suppose $A_g$ is conformally covariant of bidegree $(a,b)$:
$$A_{e^{2f}g}=e^{-bf}A_g e^{af}\qquad(f\in C^\infty(M,\mathbb R)). \tag{1.10}$$
Then for every real $f\in C^\infty(M)$,
$$\delta_f\log\det\nolimits_\zeta A_g
:=\left.\frac{d}{dt}\right|_{t=0}\log\det\nolimits_\zeta A_{e^{2tf}g}
=\left(a-b\right)\operatorname{tr}^{A_g}(f)
=-\frac{a-b}{\alpha}\,\operatorname{res}(f\log A_g), \tag{1.11}$$
where $\operatorname{tr}^{A_g}(f):=\operatorname{fp}_{z=0}\operatorname{TR}(fA_g^{-z})$ is the $A_g$-weighted canonical trace and $\operatorname{res}$ is the Wodzicki residue functional. In particular, taking $f\equiv1$,
$$\zeta_{A_g}(0)=\operatorname{tr}^{A_g}(1)=-\frac1\alpha\operatorname{res}(\log A_g) \tag{1.12}$$
is conformally invariant. If moreover $A_g$ is positive, it is invertible and $\log\det_\zeta A_g=-\zeta_{A_g}'(0)=\operatorname{tr}^{A_g}(\log A_g)$.

**Proof sketch.** Let $A_t=A_{e^{2tf}g}$. Differentiating (1.10) gives
$\dot A_t=(a-b)fA_t-a[f,A_t]$ at $t=0$. Using $\log\det_\zeta A_t=\operatorname{tr}^{A_t}(\log A_t)$ and the standard variation formula (or differentiating $\zeta_{A_t}(z)=\operatorname{TR}(A_t^{-z})$ at $t=0$),
$$\delta_f\zeta_{A}(z)=-z(a-b)\operatorname{TR}(fA^{-z})+za\operatorname{TR}\!\bigl(A^{-z-1}[f,A]\bigr).$$
Both terms are taken in the canonical trace on noninteger-order operators; cyclicity of $\operatorname{TR}$ gives
$\operatorname{TR}(A^{-z-1}[f,A])=\operatorname{TR}(A^{-z-1}fA)-\operatorname{TR}(A^{-z}f)=\operatorname{TR}(fA^{-z})-\operatorname{TR}(fA^{-z})=0$.
Hence $\delta_f\zeta_A(z)=-z(a-b)\operatorname{TR}(fA^{-z})$. Differentiating in $z$ at $z=0$ gives
$\delta_f\zeta_A'(0)=-(a-b)\operatorname{tr}^{A}(f)$, and since $\log\det_\zeta A=-\zeta_A'(0)$,
$\delta_f\log\det_\zeta A=(a-b)\operatorname{tr}^{A}(f)$.
For a multiplication operator $f$ (a differential operator of order $0$), the standard weighted-trace/residue identity for a positive weight $A$ of order $\alpha$ is (Paycha–Rosenberg eq. (1.8))
$$\operatorname{tr}^{A}(f)=-\frac1\alpha\operatorname{res}(f\log A), \tag{1.13}$$
which gives (1.11). Equation (1.12) is the case $f=1$; alternatively it follows from $\operatorname{tr}^{A}(1)=\operatorname{fp}_{z=0}\zeta_A(z)=\zeta_A(0)$ when $\zeta_A$ is regular at $0$. $\square$

**Sign check against (A2).** For constant $f=\sigma$, (1.3) and (1.11) give
$$\delta_\sigma\log\det_\zeta P_s^{g}
=(a-b)\operatorname{tr}^{P_s}(\sigma)
=-2s\sigma\,\zeta_{P_s}(0),$$
which agrees with the direct spectral scaling $P_s^{e^{2\sigma}g}=e^{-2s\sigma}P_s^g$ and with the archived law (1.7). This fixes the sign convention.

### 1.3 The Wodzicki residue density in two dimensions

For a classical log-polyhomogeneous pseudodifferential operator $L$ on a closed surface $(M,g)$, the Wodzicki residue functional is represented by a local density:
$$\operatorname{res}(fL)=\int_M f(x)\,\rho_L^g(x)\,dvol_g(x), \qquad \rho_L^g(x)\,dvol_g(x)=
\frac{1}{4\pi^2}\left(\int_{|\xi|_g=1}\operatorname{tr}\sigma_{-2}(L)(x,\xi)\,dS(\xi)\right)dvol_g(x), \tag{1.14}$$
with the normalization fixed by (1.12); see Paycha–Rosenberg §1.2 and Okikiolu (1995). We shall only use the following consequences.

**Lemma 2 (two-dimensional invariant classification).** For $0<s<1$ and $P_s^g$ in the conformal class of the round sphere, put
$$\operatorname{res}(f\log P_s^g)=\int_{S^2} f(x)\,\rho_s^g(x)\,dvol_g(x). \tag{1.15}$$
Then $\rho_s^g$ is a local natural scalar of mass dimension $2$, and hence
$$\rho_s^g=C_s\,R_g \qquad\text{on every metric in the conformal class}, \tag{1.16}$$
for a constant $C_s$ depending only on $s$ and on the normalization of $P_s$.

**Proof.** The symbol of $P_s^g$ is natural in $g$, and its order $-2$ homogeneous part (the only part entering the Wodzicki residue of a logarithm in dimension $2$) is a universal local expression in finitely many jets of $g$. Under a constant rescaling $g\mapsto\lambda^2g$, $P_s^{\lambda^2g}=\lambda^{-2s}P_s^g$, so
$\log P_s^{\lambda^2g}=\log P_s^g-2s\log\lambda\cdot I$. Since the Wodzicki residue of a multiplication operator (order $0$ in dimension $2$) is zero and the residue density has zero scaling weight (or directly from definition (1.14)), $\rho_s^{\lambda^2g}dvol_{\lambda^2g}=\rho_s^g dvol_g$, i.e. $\rho_s^{\lambda^2g}=\lambda^{-2}\rho_s^g$. Thus $\rho_s^g$ is a natural scalar of mass dimension $2$. In dimension $2$, the only natural scalar of mass dimension $2$ built from the metric and its jets is a constant multiple of the scalar curvature $R_g$: any derivative of a curvature invariant adds at least two to the mass dimension, and any nonlinear product of curvatures has dimension $\ge4$; constants have dimension $0$. Hence (1.16). $\square$

**Calibration of $C_s$.** On the unit round sphere, $\int_{S^2}R_g\,dA_g=8\pi$. On the other hand, by (1.12) and the definition of $\operatorname{res}$,
$$\operatorname{res}(\log P_s^{S^2})=-\alpha\,\zeta_{P_s}(0)=-2s\,\zeta_{P_s}(0).$$
Therefore $8\pi C_s=-2s\,\zeta_{P_s}(0)$, i.e.
$$C_s=-\frac{s\,\zeta_{P_s}(0)}{4\pi}. \tag{1.17}$$
For $s=\frac12$ with the archived value (1.5), $\zeta_P(0)=\frac1{12}$, this gives
$$C_{1/2}=-\frac{1}{96\pi}. \tag{1.18}$$

---

## 2. Proof of Theorem 1 (local anomaly at $s=\frac12$)

Apply Lemma 1 to $A_g=P_{1/2}^g$: order $\alpha=1$, bidegree $(a,b)=(\frac12,\frac32)$, so $a-b=-1=-\alpha$. Thus
$$\delta_f\log\det\nolimits_\zeta P_{1/2}^g
=\operatorname{res}(f\log P_{1/2}^g)
=\int_{S^2} f(x)\,\rho_{1/2}^g(x)\,dA_g(x).$$
By Lemma 2 and (1.18), $\rho_{1/2}^g=-\frac{1}{96\pi}R_g$ on every metric in the conformal class. On the unit round metric $R_g=2$ and $dA_g=dA$, hence
$$\delta_f\log\det\nolimits_\zeta P_{1/2}^g
=-\frac{1}{96\pi}\int_{S^2}f(x)R_g(x)\,dA_g(x)
=-\frac{1}{48\pi}\int_{S^2}f(x)\,dA_g(x).$$
This is (0.1)–(0.2). For a general conformal metric $g_\omega=e^{2\omega}g$, the same formula holds with $R_{g_\omega}dA_{g_\omega}$:
$$\delta_f\log\det\nolimits_\zeta P_{1/2}^{g_\omega}
=-\frac{1}{96\pi}\int_{S^2}f(x)\,R_{g_\omega}(x)\,dA_{g_\omega}(x). \tag{2.1}$$
If $Z=(\det_\zeta P_{1/2})^{-1/2}$, then $\delta_f\log Z=-\frac12\delta_f\log\det=+\frac{1}{192\pi}\int fR\,dA$.

Explicitly in terms of the conformal factor, at $g_\omega=e^{2\omega}g$ identity (1.9) at $t=1$ gives $R_{g_\omega}dA_{g_\omega}=(2-2\Delta_g\omega)dA_g$, so the anomaly density of $\log\det_\zeta P_{1/2}$ at $g_\omega$, as a scalar against $dA_{g_\omega}$, is
$$\rho_{1/2}^{g_\omega}=-\frac{1}{96\pi}R_{g_\omega}
=-\frac{1}{96\pi}e^{-2\omega}\bigl(2-2\Delta_g\omega\bigr)
=-\frac{1}{96\pi}e^{-2\omega}\bigl(2+2\mathcal L_g\omega\bigr) \tag{2.2}$$
with $\mathcal L_g=-\Delta_g\ge0$; equivalently $\delta_f\log\det_\zeta P_{1/2}^{g_\omega}=-\frac{1}{96\pi}\int_{S^2}f\,(2-2\Delta_g\omega)\,dA_g$. Thus the anomaly depends locally on $\omega$ and its first two derivatives through the conformal scalar curvature, with no nonlocal term. $\square$

**Remark 2.1 (no zero-mode subtraction).** The operator $P_{1/2}$ is strictly positive on $S^2$ (all eigenvalues $k+\frac12>0$), so there is no zero-mode/area-term ambiguity in (0.1). This is the structural reason why the constant anomaly coefficient $\zeta_P(0)=\frac1{12}$ determines the local density without any additional $1/\mathrm{Area}$ term. (For the primed Laplacian $-\\Delta$ such a term is present; our operator has $0<s<1$ and no kernel.)

---

## 3. Proof of Theorem 2 and Theorem 2′ (finite nonconstant-Weyl formula)

Let $g_t=e^{2t\omega}g$ for fixed smooth real $\omega$, and set
$F(t)=\log\det_\zeta P_s^{g_t}$. By (1.11), (1.13), (1.16), (1.17), at every $t$,
$$F'(t)=\delta_\omega\log\det\nolimits_\zeta P_s^{g_t}
=C_s\int_M \omega\,R_{g_t}\,dvol_{g_t}. \tag{3.1}$$
Using the two-dimensional identity (1.9) (with $t\omega$ in place of $\omega$),
$$R_{g_t}dvol_{g_t}=\bigl(R_g-2t\Delta_g\omega\bigr)dvol_g.$$
Therefore
$$F'(t)=C_s\int_M\omega\bigl(R_g-2t\Delta_g\omega\bigr)dvol_g.$$
Since $\Delta_g=\operatorname{div}\nabla$ has nonpositive spectrum,
$\int_M\omega\Delta_g\omega\,dvol_g=-\int_M|\nabla_g\omega|_g^2\,dvol_g$. Integrating $t$ from $0$ to $1$ gives
$$F(1)-F(0)
=C_s\int_M\left(\omega R_g-\omega\Delta_g\omega\right)dvol_g
=C_s\int_M\left(\omega R_g+|\nabla_g\omega|_g^2\right)dvol_g.$$
Inserting $C_s=-s\zeta_{P_s^g}(0)/(4\pi)$ yields (0.5) on $S^2$ (with $R_g=2$ on the unit round metric, and more generally for any round sphere of radius $\lambda$ after using the constant Weyl law). For $s=\frac12$, $\zeta_P(0)=\frac1{12}$, $C_{1/2}=-\frac{1}{96\pi}$ gives (0.3). Inserting the archived base determinant (1.6) gives (0.4). $\square$

**Consistency checks.**
- Constant $\omega=\sigma$ on the unit sphere: the right side of (0.3) is $-\frac{1}{96\pi}(2\sigma\cdot4\pi)=-\frac{\sigma}{12}$, which is exactly the archived scaling (1.7) with $\lambda=e^\sigma$.
- If instead one starts at $g_\omega$ and conformally rescales back to $g$ by $-\omega$, the action changes sign; directly,
  $\int_{S^2}(-\omega R_{g_\omega}+|\nabla_{g_\omega}\omega|^2)dA_{g_\omega}
  =-\int_{S^2}(2\omega+|\nabla_g\omega|^2)dA_g$, using (1.9) and conformal invariance of the Dirichlet energy in two dimensions. Thus (0.3) is a genuine conformal primitive.
- For a round rescaling of the background, the formula transforms consistently because $C_s$ is universal in the conformal class.

---

## 4. Corollaries: Möbius invariance, an explicit nonconstant case, and second variation

### Corollary 3 (Möbius invariance)

Let $x\in S^2\subset\mathbb R^3$, $|a|<1$, and
$$\omega_a(x)=\log\frac{1-|a|^2}{1-2a\cdot x+|a|^2}. \tag{4.1}$$
Then $e^{2\omega_a}g$ is the pullback of the round unit metric by a Möbius transformation of $S^2$; it is round of the same area $4\pi$, hence isometric to $(S^2,g)$. Consequently the determinant must be unchanged. Directly, by rotation invariance take $a=r e_3$ and $t=\cos\theta$; $dA=2\pi\,dt$ and with $D=1-2rt+r^2$,
$$|\nabla_g\omega_a|^2=\frac{4r^2(1-t^2)}{D^2}.$$
Then
$$\int_{-1}^{1}\left[2\bigl(\log(1-r^2)-\log D\bigr)+\frac{4r^2(1-t^2)}{D^2}\right]dt=0
\qquad(0<r<1), \tag{4.2}$$
as one verifies by direct integration (or by differentiating in $r$); hence
$\int_{S^2}(2\omega_a+|\nabla\omega_a|^2)dA=0$, and (0.3) gives ratio $1$. $\square$

### Corollary 4 (explicit nonconstant determinant)

Let $\omega(x)=a\cos\theta$, $a\in\mathbb R$. Since $\int_{S^2}\cos\theta\,dA=0$ and $\int_{S^2}|\nabla_g\cos\theta|^2dA=\frac{8\pi}{3}$,
$$\int_{S^2}\left(2a\cos\theta+a^2\sin^2\theta\right)dA=\frac{8\pi a^2}{3},$$
and (0.3) gives the exact closed prediction
$$\log\frac{\det_\zeta P_{1/2}^{e^{2a\cos\theta}g}}{\det_\zeta P_{1/2}^{g}}
=-\frac{1}{96\pi}\cdot\frac{8\pi a^2}{3}=-\frac{a^2}{36}. \tag{4.3}$$
In particular, the determinant decreases strictly at second order along this non-Möbius conformal path. $\square$

### Corollary 5 (second variation)

Expanding (0.3) for $\omega\mapsto t\omega$,
$$F(t)-F(0)=t\,C_{1/2}\int_{S^2}2\omega\,dA+t^2 C_{1/2}\int_{S^2}|\nabla_g\omega|^2dA.$$
Hence
$$\left.\frac{d^2}{dt^2}\right|_{t=0}\log\det\nolimits_\zeta P_{1/2}^{e^{2t\omega}g}
=2C_{1/2}\int_{S^2}|\nabla_g\omega|^2dA
=-\frac{1}{48\pi}\int_{S^2}|\nabla_g\omega|^2dA. \tag{4.4}$$
If $\omega=Y_l$ is a normalized real spherical harmonic of degree $l$, $\int|\nabla Y_l|^2dA=l(l+1)$, so the second variation is $-\frac{l(l+1)}{48\pi}$. $\square$

---

## 5. Independent zeta-regularized spectral check (Proposition 6)

The following calculation is independent of Lemma 1 and checks both the coefficient and the $l$-dependence of (0.4)–(4.4). Let $P=P_{1/2}$, $g$ round, and fix a smooth real zonal $\omega$. Conjugating by the unitary $e^{t\omega}:L^2(g_t)\to L^2(g)$ gives the self-adjoint family on fixed $L^2(g)$
$$P(t)=e^{-t\omega/2}P e^{-t\omega/2},\qquad \log\det\nolimits_\zeta P^{e^{2t\omega}g}=\log\det\nolimits_\zeta P(t). \tag{5.1}$$
Let $\lambda_k=k+\frac12$ and choose in each $\mathcal H_k$ an eigenbasis of the compression of multiplication by $\omega$; write $\omega_{mn}=\langle m|\omega|n\rangle$. Second-order eigenvalue perturbation and $\log\det=-\partial_w|_{w=0}\operatorname{Tr}P(t)^{-w}$ give
$$\left.\frac{d^2}{dt^2}\right|_{0}\log\det\nolimits_\zeta P(t)
=\operatorname{FP}_{w=0}\left[P_\omega(w)-wD_\omega(w)\right], \tag{5.2}$$
where (with $s=\frac12$, so $4s^2=1$)
$$D_\omega(w)=\sum_n\lambda_n^{-w}|\omega_{nn}|^2,\qquad
P_\omega(w)=\sum_{n}\lambda_n^{-w}\sum_{m:\,\lambda_m\ne\lambda_n}|\omega_{mn}|^2\frac{\lambda_n+\lambda_m}{\lambda_n-\lambda_m}. \tag{5.3}$$
Here we used the correct noncommuting second-variation formula for the congruence family (5.1); the sums are defined by analytic continuation from $\operatorname{Re}w\gg0$.

### 5.1 Degree $l=1$: $\omega=\cos\theta=P_1(\cos\theta)$

The multiplication matrix elements satisfy
$$\langle k+1,m|\cos\theta|k,m\rangle^2=\frac{(k+1)^2-m^2}{(2k+1)(2k+3)},\qquad
\sum_{m=-k}^{k}\langle k+1,m|\cos\theta|k,m\rangle^2=\frac{k+1}{3},$$
and the diagonal elements vanish. Thus $D_\omega(w)=0$ and
$$P_\omega(w)=\frac23\sum_{k=0}^{\infty}(k+1)^2\left(\lambda_{k+1}^{-w}-\lambda_k^{-w}\right)
=\frac23\left[-2\zeta_H\!\left(w-1,\tfrac32\right)-2^w\right]. \tag{5.4}$$
The right side is regular at $w=0$, and using $\zeta_H(-1,\frac32)=-\frac{11}{24}$,
$$P_\omega(0)=\frac23\left(\frac{11}{12}-1\right)=-\frac1{18}. \tag{5.5}$$
Therefore the zeta-regularized second variation is $-\frac1{18}$. On the other hand, $\int_{S^2}|\nabla\cos\theta|^2dA=\frac{8\pi}{3}$, so (4.4) predicts
$-\frac{1}{48\pi}\cdot\frac{8\pi}{3}=-\frac1{18}$. Exact agreement.

### 5.2 Degree $l=2$: $\omega=P_2(\cos\theta)=\frac{3\cos^2\theta-1}{2}$

Here $\omega$ has nonzero diagonal compression and couples $k$ to $k\pm2$ (no $k\pm1$). With
$$d_k:=\sum_{m=-k}^{k}\langle k,m|P_2|k,m\rangle^2
=\frac{k(k+1)(2k+1)}{5(2k-1)(2k+3)},$$
$$S_k:=\sum_{m=-k}^{k}\langle k+2,m|P_2|k,m\rangle^2
=\frac{3(k+1)(k+2)}{10(2k+3)}, \tag{5.6}$$
(proved by substitution of the recurrence coefficients and summing over $m$), one gets
$$D_\omega(w)=\sum_{k\ge0}d_k\lambda_k^{-w},\qquad
P_\omega(w)=\frac{3}{20}\sum_{k\ge0}(k+1)(k+2)\bigl(\lambda_{k+2}^{-w}-\lambda_k^{-w}\bigr). \tag{5.7}$$
For $P_\omega$, shifting indices and using $\lambda_k=k+\frac12$ gives
$$P_\omega(w)=-\frac35\,\zeta_H\!\left(w-1,\tfrac12\right),\qquad
P_\omega(0)=-\frac35\cdot\frac1{24}=-\frac1{40}. \tag{5.8}$$
For $D_\omega$, partial fractions give
$$d_k=\frac{k}{10}+\frac1{20}+\frac{3}{40(2k+3)}+\frac{3}{40(2k-1)}. \tag{5.9}$$
Using $\sum_{k\ge0}(k+1/2)^{-w}=\zeta_H(w,\frac12)$, the first two terms combine to $\frac1{10}\zeta_H(w-1,\frac12)$; the last two terms each produce a simple pole at $w=0$ with residue $1$ upon summing (the tails are $\frac{3}{80}\cdot\frac1k$ each, since $2k\pm\cdots\sim2k$), hence
$$\operatorname{Res}_{w=0}D_\omega(w)=\frac{3}{80}(1+1)=\frac{3}{40}. \tag{5.10}$$
(Both statements can be checked directly from the convergent Hurwitz-series continuation; `verify.py` checks them numerically to high precision.) Consequently
$$\operatorname{FP}_{w=0}D_\omega(w)=\frac{3}{40},$$
and (5.2) gives
$$\left.\frac{d^2}{dt^2}\right|_0\log\det\nolimits_\zeta P(t)
=P_\omega(0)-\operatorname{Res}_{w=0}D_\omega(w)
=-\frac1{40}-\frac3{40}=-\frac1{10}. \tag{5.11}$$
Since $\int_{S^2}|\nabla P_2|^2dA=l(l+1)\int P_2^2dA=6\cdot\frac{4\pi}{5}=\frac{24\pi}{5}$, formula (4.4) predicts
$-\frac{1}{48\pi}\cdot\frac{24\pi}{5}=-\frac1{10}$. Exact agreement.

This checks the coefficient, the gradient (rather than a local $\int\omega^2$) term, and the spherical-harmonic dependence $l(l+1)$ independently of the canonical-trace derivation.

---

## 6. Verification

`verify.py` uses `mpmath` at fixed precision (`mp.dps = 50`) and `sympy` with fixed finite loops/ranges. It checks:

1. **Archived data and calibration.** Spectrum (1.4) for $k\le 80$; exact zeta identities $\zeta_P(w)=2(2^{w-1}-1)\zeta_R(w-1)$; $\zeta_P(0)=1/12$; archived determinant (1.6); $R=2$, $\int R\,dA=8\pi$; scaling exponent $-1/12$.
2. **Coefficient.** $C_{1/2}=-1/(96\pi)$; $8\pi C_{1/2}=-1/12$; local density $-R/(96\pi)=-1/(48\pi)$ on the round sphere; anomaly sign against constant Weyl scaling.
3. **Full Polyakov formula.** Constant Weyl $\omega=\sigma$ for several $\sigma$ recovers $e^{-\sigma/12}$; Möbius identity (4.2) checked symbolically for $0<r<1$ and numerically for several $r$; explicit case $\omega=a\cos\theta$ gives $-\frac{a^2}{36}$; the second variation formula (4.4) holds for considered test harmonics.
4. **Independent zeta spectral checks.** Formulas (5.4)–(5.11): $P_\omega(0)=-1/18$ for $l=1$; $P_\omega(0)=-1/40$, $\operatorname{Res}_{w=0}D_\omega=3/40$, and second variation $-1/10$ for $l=2$; comparison with $-\frac{1}{48\pi}\int|\nabla P_l|^2dA$ for $l=1,2$; normalized harmonics give $-\frac{l(l+1)}{48\pi}$.
5. **Cocycle/endpoint consistency.** The sign of the action under reversing the conformal path is checked numerically on test conformal factors in the family $a\cos\theta$, and the constant case is checked exactly.

The saved output is in `verify_output.txt` and ends with `ALL CHECKS PASSED`.

---

## 7. What is new, what is imported, and what is not claimed

**New in this report (relative to the archived volumes).**
1. The full local conformal anomaly (nonconstant conformal factor/direction $f$) for $P_{1/2}$ on $S^2$, including the local anomaly density $-\frac{1}{96\pi}R_g$ (Theorem 1, eqs. (0.1)–(0.2)).
2. The exact finite nonconstant-Weyl Polyakov formula (0.3)–(0.4) for $\det_\zeta P_{1/2}^{e^{2\omega}g}$, with explicit closed-form dependence on an arbitrary smooth conformal factor $\omega$.
3. The general order-$0<s<1$ formula (0.5) in terms of the conformal invariant $\zeta_{P_s}(0)$ (a structural formula reducing the full anomaly to a single spectral invariant; no new value of $\zeta_{P_s}(0)$ for general $s$ is claimed here).
4. The exact Möbius identity (4.2), the explicit nonconstant determinant law (4.3), and the exact second-variation formula (4.4).
5. The independent zeta-regularized spectral computations (5.4)–(5.11) for $l=1,2$ as checks of the coefficient and gradient structure.

**Imported or classical.**
- Definition, spectrum (1.1), conformal covariance (1.2)–(1.3), positivity on $S^2$ for $0<s<1$: archived `swarm_smy45encj_m5`, `swarm_smy50crzj_m2`; Branson (1995), Graham–Zworski (2003), Chang–González (2011).
- Archived heat trace, zeta function, $\zeta_P(0)=1/12$, determinant (1.4)–(1.7): `swarm_smy50crzj_m2`.
- The canonical-trace local anomaly lemma (Lemma 1), weighted trace/residue identity (1.13), and the Wodzicki residue density (1.14): Paycha–Rosenberg, *Conformal Anomalies via Canonical Traces*, arXiv:math/0508290 (2005), Theorem 2.5, eqs. (1.8)–(1.9); Kontsevich–Vishik (1994/1995); Wodzicki (1987); Okikiolu (1995).
- Two-dimensional curvature variation (1.8) and Gauss–Bonnet $\int R\,dA=8\pi$ on unit $S^2$: standard Riemannian geometry.
- Hurwitz zeta identities and values (A4), and $A_G$: DLMF Chapter 25; Glaisher (1878).
- Elementary spherical-harmonic recurrence coefficients and Wigner/Gaunt sums used in §5: standard; the explicit sums (5.6) are re-derived by direct substitution and included in `verify.py`.

**Not claimed.**
- No claim of first publication or literature priority. The fractional Polyakov formula (0.3) is an exact mathematical consequence of the classical canonical-trace theorem and the archived spectral inputs; prior work on Polyakov formulas for GJMS operators and fractional Laplacians is acknowledged but not exhaustively surveyed.
- No interacting fractional QFT, no physical string theory, no claim of unitarity/reflection positivity for a dynamical fractional worldsheet.
- No new explicit value of $\zeta_{P_s}(0)$ or determinant for general $s\neq\frac12$; Theorem 2′ expresses the full anomaly in terms of the conformal invariant $\zeta_{P_s}(0)$.
- No treatment of singular conformal factors, conical metrics, higher-dimensional analogues, or orders $s\ge1$ (where $P_s$ can have zero/negative modes; cf. archived Proposition 6).
- Numerical checks corroborate the analytic proof; they are not substituted for it.
