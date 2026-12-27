# Higher-codimension linearization of spectral fractional curve shortening around a round circle

Member `m7`, swarm `smy518nlu`, direction `d5` (target D3, Part III).

## Result in one paragraph

For the spectral fractional curve-shortening flow $\partial_t X=-(-\Delta_{g_X})^\alpha X$ on smooth closed curves $X:\mathbb T\to\mathbb R^n$, with $0<\alpha\le 1$, we compute the complete normal linearization at the unit circle embedded in any Euclidean space $\mathbb R^n$, $n\ge 2$. The normal bundle of the circle splits as the radial line in the plane of the circle plus the $(n-2)$-dimensional orthogonal complement of that plane. The radial block is the archived planar spectrum $\mu_m(\alpha)$; each of the $n-2$ higher-codimension normal directions is a scalar Fourier block with exact multipliers
\[
\lambda_m^{(\perp)}(\alpha)=-m^{2\alpha},\qquad m=0,1,2,\dots.
\]
In particular every nonconstant out-of-plane mode is strictly damped for every $\alpha>0$; the zero out-of-plane modes are exactly the $n-2$ translations orthogonal to the circle's plane. Combined with the archived planar spectrum, the normal kernel at the unit circle is exactly the $n$-dimensional space of ambient translations, plus one extra radial scaling mode when $\alpha=\tfrac12$. There are no positive normal eigenvalues in any codimension.

The result settles the higher-codimension part of Part III's open point 5. It does not claim short-time existence, global existence, convexity preservation, or priority.

---

## 1. Definitions and archived inputs

Let $\mathbb T=\mathbb R/(2\pi\mathbb Z)$ and let $n\ge 2$. A smooth regular closed curve is a $C^\infty$ map $X:\mathbb T\to\mathbb R^n$ with speed
\[
w_X(\theta):=|\partial_\theta X(\theta)|>0,\qquad g_X=w_X^2\,d\theta^2,\qquad ds_X=w_X\,d\theta .
\]
The scalar Laplace--Beltrami operator on $(\mathbb T,g_X)$ is
\[
\Delta_{g_X}f=\frac{1}{w_X}\partial_\theta\!\left(\frac{1}{w_X}\partial_\theta f\right),
\tag{1.1}
\]
nonpositive and self-adjoint on $L^2(\mathbb T,w_X\,d\theta)$ with constants as kernel. For $\alpha>0$ the nonnegative spectral fractional power is
\[
(-\Delta_{g_X})^\alpha f
 =\sum_{\lambda_j>0}\lambda_j^\alpha\langle f,\phi_j\rangle_{L^2(ds_X)}\phi_j,
\tag{1.2}
\]
with the constant kernel sent to zero. We write $A_X=(-\Delta_{g_X})^\alpha X$, applied componentwise in a fixed Euclidean orthonormal basis, and
\[
F(X):=-A_X=-(-\Delta_{g_X})^\alpha X .
\tag{1.3}
\]
For $0<\alpha\le 1$ this is the flow $\mathrm{FCS}_\alpha$ of Part III. We use the following archived results of Part III (they are inputs, not new claims here):

* **Archived Lemma 2.1** (unitary conjugation): with $\widetilde\Delta_w=w^{1/2}\Delta_g w^{-1/2}$ on $L^2(\mathbb T,d\theta)$, one has $(-\Delta_g)^\alpha=w^{-1/2}(-\widetilde\Delta_w)^\alpha w^{1/2}$ and
  \[
  \dot{\widetilde\Delta}_h f=-2h f_{\theta\theta}-2h_\theta f_\theta-\tfrac12 h_{\theta\theta}f
  \quad\text{if }w_\varepsilon=1+\varepsilon h+O(\varepsilon^2),
  \tag{1.4}
  \]
  and the divided-difference derivative formula of **Archived Lemma 2.2**.
* **Archived Proposition 3.1(1)** (reparametrization covariance): for an orientation-preserving smooth diffeomorphism $\varphi$ of $\mathbb T$,
  \[
  F(X\circ\varphi)=F(X)\circ\varphi .
  \tag{1.5}
  \]
* **Archived Theorem 4.1** (circle solution): in $\mathbb R^2$, $X(t,\theta)=R(t)e^{i\theta}$ solves (1.3) with $R(t)^{2\alpha}=R_0^{2\alpha}-2\alpha t$. The same formula holds for the planar circle in $\mathbb R^n$ because the computation uses only the two nonzero coordinates.
* **Archived Theorem 5.1** (planar normal spectrum): for $X_\varepsilon(\theta)=(1+\varepsilon h(\theta))e^{i\theta}$ in $\mathbb R^2$ with $h(\theta)=\cos(m\theta)$ (or $\sin(m\theta)$), the radial normal component of $F(X_\varepsilon)$ is
  \[
  \operatorname{Re}\!\bigl(F(X_\varepsilon)\overline{e^{i\theta}}\bigr)
  =-1+\varepsilon\,\mu_m(\alpha)\cos(m\theta)+O(\varepsilon^2)
  \tag{1.6}
  \]
  (and the analogous sine formula), where
  \[
  \boxed{
  \begin{aligned}
  \mu_0(\alpha)&=2\alpha-1,\\
  \mu_1(\alpha)&=0,\\
  \mu_m(\alpha)&=-\frac{(m-1)(m+1)^{2\alpha}+(m+1)(m-1)^{2\alpha}}{2m},
  \qquad m\ge 2.
  \end{aligned}}
  \tag{1.7}
  \]

We also use only elementary calculus, Fourier series on $\mathbb T$, and the Fourier eigenbasis of $\partial_\theta^2$ at the unit circle.

## 2. Main theorem

Put
\[
\gamma(\theta):=(\cos\theta,\sin\theta,0,\dots,0)\in\mathbb R^n,
\qquad e_r(\theta):=\gamma(\theta),\qquad e_\theta(\theta):=\gamma'(\theta).
\]
Let
\[
P^\perp:=\{x\in\mathbb R^n:x_1=x_2=0\}\cong\mathbb R^{n-2}.
\]
At the unit circle the tangent line is $\mathbb R e_\theta(\theta)$ and the normal space is
\[
N_\gamma(\theta)=\mathbb R e_r(\theta)\oplus P^\perp .
\]
Let $\Pi_N(\theta)$ be the orthogonal projection of $\mathbb R^n$ onto $N_\gamma(\theta)$.

### Theorem 2.1 (Complete normal linearization at a unit circle in $\mathbb R^n$)

Fix $n\ge 2$ and $0<\alpha\le 1$. Let $X_\varepsilon=\gamma+\varepsilon V+O(\varepsilon^2)$ be any smooth one-parameter variation of $\gamma$ in $\mathbb R^n$, and decompose the variation field uniquely as
\[
V(\theta)=a(\theta)e_r(\theta)+b(\theta)e_\theta(\theta)+Z(\theta),
\qquad a,b\in C^\infty(\mathbb T;\mathbb R),\quad Z:\mathbb T\to P^\perp .
\tag{2.1}
\]
Define $\delta F[V]:=\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0}F(X_\varepsilon)$. Then:

1. **Speed variation.** The induced speed satisfies
   \[
   w_{X_\varepsilon}(\theta)
   =1+\varepsilon\bigl(a(\theta)+b'(\theta)\bigr)+O(\varepsilon^2),
   \tag{2.2}
   \]
   uniformly in $\theta$. In particular a purely out-of-plane variation ($a=b=0$, $V=Z\in P^\perp$) changes the metric only at order $O(\varepsilon^2)$.

2. **Tangential gauge.** A purely tangential variation $V=b\,e_\theta$ satisfies
   \[
   \delta F[b\,e_\theta]=-b\,e_\theta,
   \tag{2.3}
   \]
   which is purely tangential; hence its normal projection is zero.

3. **Out-of-plane block.** For a mode $Z(\theta)=\cos(m\theta)N$ or $\sin(m\theta)N$ with $N\in P^\perp$ and $m=0,1,2,\dots$,
   \[
   \Pi_N(\theta)\,\delta F[Z](\theta)
   =-m^{2\alpha} Z(\theta).
   \tag{2.4}
   \]
   Equivalently, on each of the $n-2$ scalar components of $Z$, the normal linearized operator is the Fourier multiplier $-(-\partial_\theta^2)^\alpha$.

4. **Normal block decomposition.** For a general variation (2.1), with radial part expanded in real Fourier modes
   $a(\theta)=a_0+\sum_{m\ge1}(a_m\cos m\theta+\tilde a_m\sin m\theta)$ and with each component of $Z$ similarly expanded, the normal projection of the linearized flow is
   \[
   \Pi_N(\theta)\,\delta F[V](\theta)
   =\mu_0(\alpha)a_0\,e_r
    +\sum_{m\ge1}\mu_m(\alpha)\bigl(a_m\cos m\theta+\tilde a_m\sin m\theta\bigr)e_r
    -(-\partial_\theta^2)^\alpha Z(\theta),
   \tag{2.5}
   \]
   where $\mu_m(\alpha)$ is the archived formula (1.7) and the two signs in the sine/cosine pair are both $\mu_m(\alpha)$.

5. **Sharp sign and zero-mode classification.** The algebraic expressions below have the following signs for every $\alpha>0$: $\mu_m(\alpha)<0$ for every $m\ge 2$, $\mu_1(\alpha)=0$, $\mu_0(\alpha)=2\alpha-1$ changes sign at $\alpha=\tfrac12$, and, with the convention $0^{2\alpha}=0$, $-m^{2\alpha}<0$ for every $m\ge1$ while $-0^{2\alpha}=0$. Consequently, for the range $0<\alpha\le1$ of the theorem, the kernel of the normal linearization at the unit circle has dimension $n$ if $\alpha\ne\tfrac12$ and dimension $n+1$ if $\alpha=\tfrac12$. These are exactly:
   the $n$ ambient translations (two in-plane modes $m=1$ in the radial block and $n-2$ constant out-of-plane modes $m=0$), plus, only at $\alpha=\tfrac12$, the constant radial scaling mode $m=0$. All normal modes with $m\ge2$, in every codimension, have strictly negative multipliers.

6. **Radius scaling (physical normal displacement).** For a circle of radius $R>0$, if the normal variation is expressed as a physical displacement field $V=a\,e_r+Z$ with $a$ and $Z$ as in (2.1), all multipliers in (2.5) are multiplied by $R^{-2\alpha}$:
   \[
   \mu_m(\alpha;R)=R^{-2\alpha}\mu_m(\alpha),\qquad
   \lambda_m^{(\perp)}(\alpha;R)=-m^{2\alpha}R^{-2\alpha}.
   \tag{2.6}
   \]
   Equivalently, if the radial perturbation is written in relative form $R(1+\varepsilon a)e_r$, the derivative with respect to $\varepsilon$ carries the additional factor $R$, giving $R^{1-2\alpha}\mu_m(\alpha)$.

**Remark 2.2 (Scope of the higher-codimension block).** The proof of (2.4) uses only that the out-of-plane variation has zero first-order speed perturbation and that the scalar Fourier multiplier of $(-\partial_\theta^2)^\alpha$ on $e^{\pm im\theta}$ is $|m|^{2\alpha}$. Thus (2.4) and the sign statements for $-m^{2\alpha}$ hold for every real $\alpha>0$, not only $\alpha\le1$; the restriction $0<\alpha\le1$ is used only through the archived planar block (1.6)--(1.7).

**Remark 2.3 (What is new).** The archived Theorem 5.1 treats only curves in $\mathbb R^2$ and only the radial planar variation. Theorem 2.1 adds the $(n-2)$ higher-codimension normal blocks, proves their decoupling from the planar metric variation and from tangential reparametrizations, and classifies the full higher-codimension normal kernel and sign pattern. For $n=2$ the theorem reduces exactly to the archived planar result.

## 3. Proof of Theorem 2.1

### 3.1. Geometry of the variation: proof of (2.2) and (2.3)

Let $V=a e_r+b e_\theta+Z$ as in (2.1). Since
\[
e_r'=e_\theta,\qquad e_\theta'=-e_r,\qquad \langle e_r,Z'\rangle=\langle e_\theta,Z'\rangle=0,
\]
we have
\[
\partial_\theta X_\varepsilon
 =e_\theta+\varepsilon\bigl((a'-b)e_r+(a+b')e_\theta+Z'\bigr)+O(\varepsilon^2).
\]
Hence
\[
|\partial_\theta X_\varepsilon|^2
 =1+2\varepsilon\langle e_\theta,(a'-b)e_r+(a+b')e_\theta+Z'\rangle+O(\varepsilon^2)
 =1+2\varepsilon(a+b')+O(\varepsilon^2).
\]
Taking square roots gives (2.2). For a purely out-of-plane variation $V=Z$, (2.2) gives $w_{X_\varepsilon}=1+O(\varepsilon^2)$.

For (2.3), let $b\in C^\infty(\mathbb T)$ and let $\varphi_\varepsilon(\theta)=\theta+\varepsilon b(\theta)$. For $|\varepsilon|$ small, $\varphi_\varepsilon$ is an orientation-preserving diffeomorphism of $\mathbb T$, and
\[
\gamma\circ\varphi_\varepsilon(\theta)
 =\gamma(\theta)+\varepsilon b(\theta)e_\theta(\theta)+O(\varepsilon^2).
\]
By archived Proposition 3.1(1), $F(\gamma\circ\varphi_\varepsilon)=F(\gamma)\circ\varphi_\varepsilon$. Since $F(\gamma)=-e_r(\theta)$ and $e_r(\theta+\varepsilon b)=e_r(\theta)+\varepsilon b e_\theta(\theta)+O(\varepsilon^2)$,
\[
F(\gamma\circ\varphi_\varepsilon)(\theta)
 =-e_r(\theta+\varepsilon b(\theta))
 =-e_r(\theta)-\varepsilon b(\theta)e_\theta(\theta)+O(\varepsilon^2).
\]
Differentiating at $\varepsilon=0$ gives $\delta F[b e_\theta]=-b e_\theta$, proving (2.3). Because $e_\theta$ is orthogonal to $N_\gamma=\mathbb R e_r\oplus P^\perp$, its normal projection vanishes.

### 3.2. Out-of-plane block: proof of (2.4)

Fix $Z:\mathbb T\to P^\perp$ and set $X_\varepsilon=\gamma+\varepsilon Z$. By Section 3.1, $w_{X_\varepsilon}=1+O(\varepsilon^2)$ (indeed $w_{X_\varepsilon}=\sqrt{1+\varepsilon^2|Z'|^2}$). Therefore the metric perturbation of the operator has zero first variation: the family $\widetilde\Delta_{w_{X_\varepsilon}}$ is smooth in $\varepsilon^2$, its zero eigenvalue remains exactly zero with kernel spanned by $w_{X_\varepsilon}^{1/2}$, and its nonzero eigenvalues stay bounded away from zero; hence spectral calculus gives
\[
\widetilde\Delta_{w_{X_\varepsilon}}=L_0+O(\varepsilon^2),\qquad
\frac{d}{d\varepsilon}\Big|_{\varepsilon=0}f(\widetilde\Delta_{w_{X_\varepsilon}})=0,
\qquad L_0=\partial_\theta^2\quad\text{on }L^2(\mathbb T,d\theta),
\]
for every $\alpha>0$, and the conjugating weights satisfy $w_{X_\varepsilon}^{\pm1/2}=1+O(\varepsilon^2)$. From archived Lemma 2.1,
\[
A_{X_\varepsilon}=(-\Delta_{g_{X_\varepsilon}})^\alpha X_\varepsilon
 =f(L_0)\bigl(\gamma+\varepsilon Z\bigr)+O(\varepsilon^2),
\qquad f(\lambda)=(-\lambda)^\alpha,
\]
where $f(L_0)e_0=0$ and $f(L_0)e^{\pm im\theta}=|m|^{2\alpha}e^{\pm im\theta}$. Since $f(L_0)$ is a scalar Fourier multiplier, it preserves the subspace of $P^\perp$-valued functions; its action on $\gamma$ is $\gamma$ (the modes $m=\pm1$ have $|m|^{2\alpha}=1$), while on $\varepsilon Z$ it is $\varepsilon f(L_0)Z$. Thus
\[
F(X_\varepsilon)=-A_{X_\varepsilon}
 =-e_r-\varepsilon f(L_0)Z+O(\varepsilon^2).
\]
Differentiating in $\varepsilon$ gives
\[
\delta F[Z]=-f(L_0)Z\in P^\perp .
\]
On the real modes $Z(\theta)=\cos(m\theta)N$ or $\sin(m\theta)N$ with $N\in P^\perp$, this gives $\delta F[Z]=-m^{2\alpha}Z$ for $m\ge1$, while for $m=0$ the constant function is annihilated by $f(L_0)$, so $\delta F[N]=0$ (translation invariance). Since $Z\in P^\perp\subset N_\gamma$, $\Pi_N\delta F[Z]=\delta F[Z]$, proving (2.4).

### 3.3. Normal block and decoupling: proof of (2.4)--(2.5)

The first variation map $V\mapsto\delta F[V]$ at $\gamma$ is linear in $V$ (equivalently, in the archived formula (5.6), the right-hand side depends linearly on $v_1=V$ and on $h=a+b'$). Decompose $V=a e_r+b e_\theta+Z$ as above. Then
\[
\delta F[V]=\delta F[a e_r]+\delta F[b e_\theta]+\delta F[Z].
\]
The middle term is purely tangential by (2.3), hence contributes zero to $\Pi_N$. The last term is purely in $P^\perp$ by Section 3.2. It remains to identify the normal projection of $\delta F[a e_r]$.

On the planar subspace $\operatorname{span}\{e_1,e_2\}$, the curve $\gamma+\varepsilon a e_r$ is exactly the radial perturbation $(1+\varepsilon a(\theta))e^{i\theta}$ treated in archived Theorem 5.1; all components perpendicular to the plane vanish identically for base curve and variation, so the scalar operator acts identically in the plane. Expanding $a(\theta)=a_0+\sum_{m\ge1}(a_m\cos m\theta+\tilde a_m\sin m\theta)$ and using (1.6) and linearity in $a$,
\[
\Pi_N\,\delta F[a e_r]
 =\Bigl(\mu_0(\alpha)a_0
   +\sum_{m\ge1}\mu_m(\alpha)(a_m\cos m\theta+\tilde a_m\sin m\theta)\Bigr)e_r,
\tag{3.1}
\]
with $\mu_m(\alpha)$ from (1.7). Here the radial normal direction is $e_r$, and possible tangential components of $\delta F[a e_r]$ are discarded by $\Pi_N$ (they are the archived non-normality phenomenon). Combining (3.1) with the $Z$-block proves (2.5).

### 3.4. Signs and zero modes

For $m\ge2$ and $\alpha>0$, both $m-1>0$ and $m+1>0$, so both terms in the numerator of (1.7) are strictly positive and $\mu_m(\alpha)<0$. At $m=1$, direct evaluation gives $\mu_1(\alpha)=0$; at $m=0$, $\mu_0(\alpha)=2\alpha-1$. For every $m\ge1$ and every $\alpha>0$, $-m^{2\alpha}<0$, while $-0^{2\alpha}=0$. Thus all $m\ge2$ modes in the radial block and all $m\ge1$ modes in the $P^\perp$ block are strictly damped; the only zero entries are the $m=1$ radial pair, the $m=0$ constants in $P^\perp$, and the $m=0$ radial mode when $\alpha=\tfrac12$. The first two groups are precisely the two in-plane and $n-2$ out-of-plane ambient translations (indeed $F(\gamma+T)=F(\gamma)$ for every constant $T\in\mathbb R^n$ because constants lie in the kernel of $(-\Delta_{g_{\gamma+T}})^\alpha=(-\Delta_{g_\gamma})^\alpha$). At $\alpha=\tfrac12$ the constant radial mode is the neutral scaling direction of $2\alpha-1=0$, an extra dimension unrelated to ambient translations. This proves item 5.

### 3.5. Scaling: proof of (2.6)

For a circle of radius $R$, $\gamma_R(\theta)=R\gamma(\theta)$ has $w=R$ and arclength $ds=R\,d\theta$, so $\Delta_{g_{\gamma_R}}=R^{-2}\partial_\theta^2$ and hence its spectral fractional powers multiply each Fourier mode by $R^{-2\alpha}|m|^{2\alpha}$. If a physical radial variation $X_\varepsilon=\gamma_R+\varepsilon a e_r$ is written as $X_\varepsilon=R(1+\varepsilon a/R)\gamma$, the archived unit-circle formula gives first variation $R^{1-2\alpha}\mu_m(a/R)=R^{-2\alpha}\mu_m a$ in the radial direction; this is the archived scaling law (5.4). The out-of-plane block similarly gives $-R^{-2\alpha}m^{2\alpha}Z$. This proves (2.6).

## 4. Relation to the archived open point and limitations

Part III's open point 5 asks for separate analysis of higher-order ($\alpha>1$) and higher-codimension variants. The present report settles the higher-codimension linearized spectrum at a circle for all ambient dimensions $n\ge2$ and all $0<\alpha\le1$, and its out-of-plane block extends verbatim to every real $\alpha>0$ because the metric perturbation vanishes to first order. It makes no claim about:
* local or global well-posedness for noncircular curves;
* nonlinear stability/extinction;
* convexity preservation or maximum principles;
* the full $\alpha>1$ nonlinear flow (the archived formula and algebra apply, but no new well-posedness assertion is made here);
* literature priority.

## 5. Computational verification

`verify.py` performs deterministic checks corroborating the proof:

1. exact symbolic verification with SymPy of the speed-variation formula (2.2), including the vanishing of the first-order speed term for purely out-of-plane variations;
2. direct Fourier-spectral discretization of $(-\Delta_{g_X})^\alpha$ on the unit circle in $\mathbb R^4$ for several $\alpha$ and modes $m=0,\dots,5$, verifying the new out-of-plane multipliers $-m^{2\alpha}$ in two independent codimensions, the archived radial multipliers $\mu_m(\alpha)$, the vanishing of normal projection for tangential reparametrizations, the exact translation zero modes, and the radius scaling $R^{-2\alpha}$;
3. exact sign checks of all multipliers in the tested range.

The saved output is in `verification_output.txt` and ends with `ALL CHECKS PASSED`. Observed maximum discrepancies: $6.25\times10^{-6}$ for the out-of-plane multipliers, $2.57\times10^{-6}$ for the radial multipliers, $3.9\times10^{-9}$ for the tangential reparametrization identity, $4.6\times10^{-13}$ for the translation zero modes, and $2.5\times10^{-9}$ for the radius-scaling checks. Numerical checks corroborate the proof above and are not used as a substitute for it.
