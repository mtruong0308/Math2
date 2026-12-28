# Fractional hypersurface shortening at the round sphere: exact extinction, spherical-harmonic linearization, and a full sign theorem on $S^2$

Member `m8`, swarm `smy52qsdd`, direction `d4` (target DG3, using the open points of Part III of the archived volume I and the follow-up report `swarm_smy518nlu_m7`).

## Result in one paragraph

Consider the spectral fractional hypersurface-shortening flow
$\partial_t F=-(-\Delta_{g_F})^\alpha F$ for closed hypersurfaces $F:S^n\to\mathbb R^{n+1}$, with $\alpha>0$ (the archived parabolic range is $0<\alpha\le1$; the computations below use only the spectral fractional power and remain valid for every real $\alpha>0$ at the linearization level). We prove three exact statements at the round sphere $S^n_R\subset\mathbb R^{n+1}$:

1. the concentric spheres $F(t)=R(t)\omega$ solve the flow exactly with
   \[
   R(t)^{2\alpha}=R_0^{2\alpha}-2\alpha\,n^\alpha t,\qquad
   T_\alpha(R_0)=\frac{R_0^{2\alpha}}{2\alpha n^\alpha};
   \]
2. for a radial spherical harmonic perturbation of degree $k$, the normal linearization has exact multiplier $\mu_k(\alpha,n)$, given by closed formulas in the eigenvalues $\lambda_l=l(l+n-1)$ of $-\Delta_{S^n}$ (Theorem 2 below); in particular $\mu_0=n^\alpha(2\alpha-1)$, $\mu_1=0$, and for $0<\alpha\le1$ the classical mean-curvature-flow limit is $\mu_k(1,n)=n-\lambda_k$;
3. for the round surface $S^2\subset\mathbb R^3$ ($n=2$) every non-scaling, non-translation mode satisfies $\mu_k(\alpha,2)<0$ for every $k\ge2$ and every $\alpha>0$; for $n\ge3$ the same holds for every $k\ge n+1$; for $n=1$ the formula reduces exactly to the archived planar curve-shortening spectrum.

The narrow new content is the dimension-$n$ conformal/spherical-harmonic linearization (the archived Part III and the follow-up `m7` treat curves, i.e. a one-dimensional parameter domain), together with the exact sign theorem on the round $S^2$. No short-time existence, nonlinear stability, convexity preservation, or tangential non-normality statement for $n\ge2$ is claimed.

---

## 1. Setting, definitions, and conventions

Let $n\ge1$, let
\[
\omega:S^n\longrightarrow\mathbb R^{n+1},\qquad |\omega|=1,
\]
be the standard embedding of the unit round sphere, and let $g_0=\omega^*g_{\mathbb R^{n+1}}$ be the round metric on $S^n$. We write $\Delta_0=\Delta_{g_0}$ for the Laplace--Beltrami operator on functions on $S^n$ and $\langle\cdot,\cdot\rangle$, $dv_0$ for the round metric and volume form. Recall that
\[
\Delta_0 x_i=-n\,x_i\qquad (i=1,\dots,n+1)
\]
for the coordinate functions $x_i=\omega_i$, and that the eigenvalues of $-\Delta_0$ are
\[
\lambda_l:=l(l+n-1),\qquad l=0,1,2,\dots,
\]
on the space of spherical harmonics of degree $l$ (with $\lambda_0=0$ and $\lambda_1=n$). We put
\[
\rho_l:=\lambda_l^\alpha\quad(l\ge1),\qquad \rho_0:=0
\]
for a fixed $\alpha>0$.

For a smooth closed embedded hypersurface $F:S^n\to\mathbb R^{n+1}$, let $g_F=F^*g_{\mathbb R^{n+1}}$ be the induced metric. For a scalar function or an $\mathbb R^{n+1}$-valued map $F=(F_1,\dots,F_{n+1})$ we define
\[
(-\Delta_{g_F})^\alpha F
 :=\sum_{\lambda_j>0}\lambda_j^\alpha\langle F,\phi_j\rangle_{L^2(dv_{g_F})}\phi_j,
\]
where $-\Delta_{g_F}\phi_j=\lambda_j\phi_j$ and the constant kernel is sent to zero; the operator acts componentwise in a fixed Euclidean orthonormal basis. This is the same convention as in Part III of volume I and in `swarm_smy518nlu_m7`. We write
\[
\mathcal F_\alpha(F):=-(-\Delta_{g_F})^\alpha F .
\]
For $0<\alpha\le1$ the equation $\partial_tF=\mathcal F_\alpha(F)$ is the spectral fractional hypersurface-shortening flow; at $\alpha=1$ it is $F_t=\Delta_{g_F}F$, whose value on a hypersurface is the curvature vector (in particular, for $S^n_R$ it is $-nR^{-2}F$, the classical mean-curvature flow of spheres). For $\alpha>1$ the right-hand side is still a well-defined spectral pseudodifferential operator on smooth functions; we use it only for the algebraic linearization at the round sphere.

For $k\ge0$ and $l\ge0$ we define the divided difference
\[
q_\alpha(l,1):=
\begin{cases}
\dfrac{\lambda_l^\alpha-\lambda_1^\alpha}{\lambda_1-\lambda_l},& l\ne1,\\[2ex]
-\alpha\,\lambda_1^{\alpha-1}=-\alpha\,n^{\alpha-1},& l=1,
\end{cases}
\qquad\text{with }0^\alpha:=0\text{ for }l=0 .
\tag{1.1}
\]
Thus $q_\alpha(0,1)=-n^{\alpha-1}$.

---

## 2. Main theorems

### Theorem 1 (exact evolving round spheres)

Let $n\ge1$, $\alpha>0$, and $R_0>0$. Then the concentric sphere
\[
F(t,\omega)=R(t)\,\omega
\]
solves $\partial_tF=-(-\Delta_{g_F})^\alpha F$ exactly for $0\le t\le T_\alpha(R_0)$, where
\[
\boxed{\ R(t)^{2\alpha}=R_0^{2\alpha}-2\alpha\,n^\alpha t\ },
\qquad
\boxed{\ T_\alpha(R_0)=\frac{R_0^{2\alpha}}{2\alpha\,n^\alpha}\ } .
\tag{2.1}
\]
For $n=1$ this is the archived circle extinction law $R^{2\alpha}=R_0^{2\alpha}-2\alpha t$; for $\alpha=1$ it is the classical sphere extinction time $R_0^2/(2n)$. At $0<\alpha\le\frac12$, $\dot R$ stays bounded as $R\downarrow0$; at $\alpha>\frac12$, $\dot R=-n^\alpha R^{1-2\alpha}\to-\infty$ as $R\downarrow0$.

### Theorem 2 (exact normal linearization at the unit round sphere)

Let $n\ge1$, $\alpha>0$, and let $h:S^n\to\mathbb R$ be a real spherical harmonic of degree $k\ge0$. Consider the radial perturbation
\[
F_\varepsilon(\omega)=\bigl(1+\varepsilon h(\omega)\bigr)\omega,
\qquad |\varepsilon|\ \text{small},
\]
of the unit sphere and define $\mu_k(\alpha,n)$ as the normal-velocity multiplier of the linearized flow:
\[
\big\langle \mathcal F_\alpha(F_\varepsilon)(\omega),\,\omega\big\rangle
 =-n^\alpha+\varepsilon\,\mu_k(\alpha,n)\,h(\omega)+O(\varepsilon^2),
\tag{2.2}
\]
uniformly on $S^n$ (and in every $C^q(S^n)$ norm). Then:

1. For $k=0$:
   \[
   \boxed{\ \mu_0(\alpha,n)=n^\alpha(2\alpha-1)\ }.
   \tag{2.3}
   \]
2. For $k=1$:
   \[
   \boxed{\ \mu_1(\alpha,n)=0\ }.
   \tag{2.4}
   \]
3. For $k=2$:
   \[
   \boxed{\ \mu_2(\alpha,n)=
   -\frac{(n+1)^2}{(n+3)^2}\,\lambda_3^\alpha
   -\left(\frac{4(n+2)}{(n+3)^2}
     -\frac{2\alpha(n-1)(n+2)}{n(n+3)}\right)n^\alpha\ },
   \tag{2.5}
   \]
   where $\lambda_3=3(n+2)$.
4. For $k\ge3$:
   \[
   \boxed{
   \begin{aligned}
   \mu_k(\alpha,n)=-C_k(\alpha,n),\qquad
   C_k(\alpha,n)={}&
   \frac{(k-1)(k+2n)(k+n-1)}
        {k(k+n+1)(2k+n-1)}\,\lambda_{k+1}^{\alpha}\\
   &+\frac{k(k+n)(k-n-1)}
        {(k-2)(k+n-1)(2k+n-1)}\,\lambda_{k-1}^{\alpha}\\
   &+\frac{4(k-1)(k+n)(n-1)}
        {k(k-2)(k+n-1)(k+n+1)}\,n^\alpha .
   \end{aligned}}
   \tag{2.6}
   \]

Here $\lambda_{k\pm1}=(k\pm1)(k\pm1+n-1)$.

**Radius scaling.** For a sphere of radius $R>0$ and a physical radial perturbation $(R+\varepsilon h)\omega$, the normal velocity in (2.2) is
\[
-n^\alpha R^{1-2\alpha}+\varepsilon R^{-2\alpha}\mu_k(\alpha,n)h+O(\varepsilon^2),
\]
so that the multipliers at radius $R$ are $R^{-2\alpha}\mu_k(\alpha,n)$:
\[
\boxed{\ \mu_k(\alpha,n;R)=R^{-2\alpha}\mu_k(\alpha,n)\ }.
\tag{2.7}
\]

### Corollary 3 (signs, stability, classical and planar checks)

Let $\alpha>0$ and $n\ge1$.

1. **Scaling mode.** $\mu_0(\alpha,n)=n^\alpha(2\alpha-1)$ is $<0$ for $0<\alpha<\frac12$, $=0$ for $\alpha=\frac12$, and $>0$ for $\alpha>\frac12$; the sharp transition at $\alpha=\frac12$ is the same as for curves.
2. **Translations.** $\mu_1(\alpha,n)=0$ for every $\alpha>0$, reflecting ambient translation invariance.
3. **Round $S^2$ ($n=2$).** For every $k\ge2$ and every $\alpha>0$,
   \[
   \mu_k(\alpha,2)<0 .
   \tag{2.8}
   \]
   Explicitly,
   \[
   \mu_2(\alpha,2)
   =-\frac{2^\alpha}{25}\bigl(9\cdot 6^\alpha+16-20\alpha\bigr)<0,
   \tag{2.9}
   \]
   and for $k\ge3$,
   \[
   \mu_k(\alpha,2)=
   -\frac{(k-1)(k+4)(k+1)}{k(k+3)(2k+1)}\bigl((k+1)(k+2)\bigr)^\alpha
   -\frac{k(k+2)(k-3)}{(k-2)(k+1)(2k+1)}\bigl((k-1)k\bigr)^\alpha
   -\frac{4(k-1)(k+2)}{k(k-2)(k+1)(k+3)}\,2^\alpha<0 .
   \tag{2.10}
   \]
4. **Higher dimension.** For every $n\ge3$ and every $k\ge n+1$, $\mu_k(\alpha,n)<0$ for all $\alpha>0$.
5. **Round $S^1$ ($n=1$).** For $k\ge2$, (2.5)--(2.6) reduce to the archived planar formula
   \[
   \mu_k(\alpha,1)
   =-\frac{(k-1)(k+1)^{2\alpha}+(k+1)(k-1)^{2\alpha}}{2k},
   \tag{2.11}
   \]
   and $\mu_0=2\alpha-1$, $\mu_1=0$.
6. **Classical limit.** At $\alpha=1$,
   \[
   \mu_k(1,n)=n-\lambda_k=n-k(k+n-1)\qquad(k\ge0),
   \tag{2.12}
   \]
   which is the classical mean-curvature-flow linearization about $S^n$.
7. **Kernel at the unit sphere.** For $n=2$ and $0<\alpha\le1$, the normal kernel consists exactly of the three ambient translations ($k=1$ radial harmonics) plus one radial scaling mode when $\alpha=\frac12$.

---

## 3. Proofs

### 3.1. Proof of Theorem 1

On the sphere of radius $R$, the metric is $g_R=R^2g_0$, hence
$\Delta_{g_R}=R^{-2}\Delta_0$ and the coordinate functions $\omega_i$ are eigenfunctions with
\[
-\Delta_{g_R}\omega_i=\frac{n}{R^2}\,\omega_i .
\]
Therefore, for $F=R\,\omega$ (regarded as the vector of coordinates),
\[
(-\Delta_{g_F})^\alpha F
 =\Bigl(\frac{n}{R^2}\Bigr)^\alpha R\,\omega
 =n^\alpha R^{1-2\alpha}\,\omega .
\]
The flow becomes the radial ODE $\dot R=-n^\alpha R^{1-2\alpha}$. Multiplying by $2\alpha R^{2\alpha-1}$ gives
$\frac{d}{dt}(R^{2\alpha})=-2\alpha n^\alpha$, which integrates to (2.1). The endpoint regularity statement follows from $\dot R=-n^\alpha R^{1-2\alpha}$. $\square$

---

### 3.2. Conformal conjugation and the first metric variation

Let $g_\varepsilon$ be a smooth family of metrics on the closed manifold $S^n$ with
\[
g_\varepsilon=e^{2\varphi_\varepsilon}g_0,\qquad
\varphi_\varepsilon=\varepsilon h+O(\varepsilon^2),
\]
and let $dv_{g_\varepsilon}=e^{n\varphi_\varepsilon}dv_0$. Put
\[
J_\varepsilon:=e^{n\varphi_\varepsilon/2},\qquad
\widetilde\Delta_\varepsilon:=J_\varepsilon\,\Delta_{g_\varepsilon}\,J_\varepsilon^{-1}
\quad\text{on }L^2(S^n,dv_0).
\tag{3.1}
\]
Then $\widetilde\Delta_\varepsilon$ is self-adjoint on $L^2(S^n,dv_0)$ and
\[
(-\Delta_{g_\varepsilon})^\alpha
 =J_\varepsilon^{-1}\,(-\widetilde\Delta_\varepsilon)^\alpha\,J_\varepsilon .
\tag{3.2}
\]
This is the $n$-dimensional version of archived Lemma 2.1 (for $n=1$ it is exactly (2.2) there).

**Lemma 3.1 (first variation of the conjugated Laplacian).** With the notation above,
\[
\dot{\widetilde\Delta}_h f
 :=\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0}
   \widetilde\Delta_\varepsilon f
 =-2h\,\Delta_0f-2\langle\nabla h,\nabla f\rangle_0
  -\frac n2(\Delta_0h)f .
\tag{3.3}
\]
Here $\nabla$ and $\langle\cdot,\cdot\rangle_0$ are the round gradient and metric.

*Proof.* For scalar functions $f,u$ the Dirichlet form of $-\Delta_{g_\varepsilon}$ is
\[
\langle-\Delta_{g_\varepsilon}f,u\rangle_{L^2(dv_{g_\varepsilon})}
 =\int_{S^n}e^{(n-2)\varphi_\varepsilon}
   \langle\nabla_0 f,\nabla_0 u\rangle_0\,dv_0 .
\]
Put $f=e^{-n\varphi_\varepsilon/2}F$, $u=e^{-n\varphi_\varepsilon/2}U$. Then the same form is
\[
a_\varepsilon(F,U)=\int_{S^n}e^{-2\varphi_\varepsilon}
\Big[\langle\nabla F,\nabla U\rangle
-\frac n2\big(U\langle\nabla F,\nabla\varphi_\varepsilon\rangle
                 +F\langle\nabla U,\nabla\varphi_\varepsilon\rangle\bigr)
+\frac{n^2}{4}FU|\nabla\varphi_\varepsilon|^2\Big]dv_0 .
\]
Differentiating at $\varepsilon=0$ with $\varphi_\varepsilon=\varepsilon h+O(\varepsilon^2)$ gives
\[
a_1(F,U)=\int_{S^n}\Big[-2h\langle\nabla F,\nabla U\rangle
-\frac n2\big(U\langle\nabla F,\nabla h\rangle
              +F\langle\nabla U,\nabla h\rangle\big)\Big]dv_0 .
\]
Using $\operatorname{div}\nabla F=\Delta_0F$ on the closed manifold $S^n$ and integrating by parts,
\[
-2\int h\langle\nabla F,\nabla U\rangle
 =\int U\big(2\langle\nabla h,\nabla F\rangle+2h\Delta_0F\big)\,dv_0,
\]
and
\[
-\frac n2\int F\langle\nabla U,\nabla h\rangle
 =\frac n2\int U\big(\langle\nabla F,\nabla h\rangle+F\Delta_0h\big)\,dv_0 .
\]
The two mixed gradient terms have opposite signs and cancel, hence
\[
a_1(F,U)=\int U\Big(2h\Delta_0F+2\langle\nabla h,\nabla F\rangle
                 +\frac n2(\Delta_0h)F\Big)dv_0 .
\]
Since $a_\varepsilon(F,U)=\langle-\widetilde\Delta_\varepsilon F,U\rangle_{dv_0}$, this proves (3.3). $\square$

Now let $F_\varepsilon=(1+\varepsilon h)\omega$ be a radial graph over the unit sphere. Its induced metric is
\[
g_\varepsilon=(1+\varepsilon h)^2g_0+\varepsilon^2\,dh\otimes dh .
\]
To first order it is conformal with $\varphi_\varepsilon=\log(1+\varepsilon h)=\varepsilon h+O(\varepsilon^2)$, and
\[
J_\varepsilon=1+\frac n2\varepsilon h+O(\varepsilon^2),\qquad
J_\varepsilon^{-1}=1-\frac n2\varepsilon h+O(\varepsilon^2).
\tag{3.4}
\]
Writing $F_\varepsilon=F_0+\varepsilon F_1+O(\varepsilon^2)$ with $F_0=\omega$ and $F_1=h\omega$, formula (3.2) gives
\[
\delta A:=\left.\frac d{d\varepsilon}\right|_{\varepsilon=0}
(-\Delta_{g_{F_\varepsilon}})^\alpha F_\varepsilon
 =-\frac n2 h\,(-\Delta_0)^\alpha F_0
  +\mathbb D f(\Delta_0)[\dot{\widetilde\Delta}_h]F_0
  +(-\Delta_0)^\alpha\Big(F_1+\frac n2 hF_0\Big),
\tag{3.5}
\]
where $f(\mu)=(-\mu)^\alpha$ on $\mu\le0$ (with $f(0)=0$). This is the $n$-dimensional analogue of the archived formula (5.6).

**Lemma 3.2 (divided-difference derivative).** Let $E$ be the symmetric operator (3.3). For every vector-valued function whose components lie in the degree-$1$ eigenspace $V_1=\operatorname{span}\{x_1,\dots,x_{n+1}\}$ of $\Delta_0$, and every $l\ge0$,
\[
\Pi_l\,\mathbb D f(\Delta_0)[E]v
 =q_\alpha(l,1)\,\Pi_l(Ev),
\tag{3.6}
\]
where $\Pi_l$ is the orthogonal projection onto the spherical harmonics of degree $l$ in $L^2(S^n,dv_0)$ and $q_\alpha$ is defined in (1.1).

*Proof.* The zero eigenvalue of $\widetilde\Delta_\varepsilon$ is simple and remains zero (with eigenvector $J_\varepsilon1$), while all nonzero eigenvalues stay bounded away from $0$ for $|\varepsilon|$ small. Choose a smooth scalar function $\chi$ on $\mathbb R$ with $\chi=1$ on $[-M,-\delta]$ and $\chi=0$ in a neighborhood of $0$, where the spectrum of $\Delta_0$ and of all $\widetilde\Delta_\varepsilon$ (for $|\varepsilon|$ small) lies in $[-M,0]$ with nonzero part in $[-M,-\delta]$. Set $g(\mu)=\chi(\mu)(-\mu)^\alpha$ for $\mu<0$ and $g=0$ near $0$. Then $g$ is $C^\infty$ on $\mathbb R$ and $g(\widetilde\Delta_\varepsilon)=f(\widetilde\Delta_\varepsilon)$ for all small $\varepsilon$ (both sides vanish on the zero eigenspace and agree on the nonzero spectrum). The standard spectral divided-difference formula
\[
g^{[1]}(\mu_l,\mu_1)=\frac{g(\mu_l)-g(\mu_1)}{\mu_l-\mu_1},
\qquad \mu_l=-\lambda_l,\ \mu_1=-\lambda_1=-n,
\]
gives for $l\ne1$ the value
\[
\frac{\lambda_l^\alpha-\lambda_1^\alpha}{-\lambda_l+\lambda_1}
 =\frac{\lambda_l^\alpha-\lambda_1^\alpha}{\lambda_1-\lambda_l}
 =q_\alpha(l,1),
\]
with the value at $l=1$ equal to $g'(-n)=f'(-n)=-\alpha n^{\alpha-1}$, and at $l=0$ equal to
$(g(0)-g(-n))/(0+n)=-n^{\alpha-1}$. Thus (3.6) holds for all $l\ge0$. $\square$

---

### 3.3. Solid-harmonic algebra and the projected variation

Let $h$ be a real spherical harmonic of degree $k\ge1$. It is the restriction to $S^n$ of a homogeneous harmonic polynomial $H_k$ of degree $k$ in $\mathbb R^{n+1}$ (a solid harmonic). Write $x=(x_1,\dots,x_{n+1})\in\mathbb R^{n+1}$, $r^2=|x|^2$, and identify $x$ with $\omega$ on $S^n$.

**Lemma 3.3 (product decomposition).** For every $i=1,\dots,n+1$,
\[
x_iH_k(x)=p_i(x)+r^2\,q_i(x),
\tag{3.7}
\]
where
\[
q_i(x):=\frac{\partial_iH_k(x)}{n+2k-1},
\qquad
p_i(x):=x_iH_k(x)-r^2q_i(x)
\tag{3.8}
\]
are homogeneous harmonic polynomials of degrees $k-1$ and $k+1$, respectively. On $S^n$, where $r^2=1$,
\[
(h\omega)_i=p_i+q_i,\qquad
\sum_{i=1}^{n+1}x_i q_i=\frac{k}{n+2k-1}\,h,
\qquad
\sum_{i=1}^{n+1}x_i p_i=\frac{n+k-1}{n+2k-1}\,h .
\tag{3.9}
\]

*Proof.* Since $\Delta_{\mathbb R^{n+1}}H_k=0$ and $\Delta_{\mathbb R^{n+1}}x_i=0$, we have $\Delta(x_iH_k)=2\partial_iH_k$. For a homogeneous polynomial $Q_j$ of degree $j$ in $N=n+1$ variables,
\[
\Delta(r^2Q_j)=2(N+2j)Q_j
\tag{3.10}
\]
as follows from $\nabla r^2=2x$, $\Delta r^2=2N$ and $x\cdot\nabla Q_j=jQ_j$. With $j=k-1$ and $N=n+1$, (3.10) gives
$\Delta(r^2q_i)=2(n+2k-1)q_i=2\partial_iH_k=\Delta(x_iH_k)$; thus $p_i$ is harmonic. Homogeneity is clear, and $\partial_iH_k$ is harmonic because derivatives commute with $\Delta$. On $S^n$, (3.7) gives $(h\omega)_i=p_i+q_i$; the scalar products with $x$ follow from Euler's identity
$\sum_i x_i\partial_iH_k=kH_k$:
\[
\sum_i x_iq_i=\frac{kH_k}{n+2k-1},\qquad
\sum_i x_ip_i=\sum_i x_i^2H_k-\sum_i x_iq_i
 =h-\frac{k}{n+2k-1}h=\frac{n+k-1}{n+2k-1}h.
\]
$\square$

We now compute $E\omega=(\dot{\widetilde\Delta}_h x_i)_{i=1}^{n+1}$. Since
\[
\Delta_0x_i=-n x_i,\qquad
\nabla h=\nabla_{\mathbb R^{n+1}}H_k-kh\,\omega\quad\text{on }S^n,
\]
where the second identity uses homogeneity of $H_k$, we have
\[
\langle\nabla h,\nabla x_i\rangle_0
 =\partial_iH_k-kh\,x_i .
\]
Inserting into (3.3) and using $\Delta_0h=-\lambda_kh$ gives
\[
E x_i
 =2n h x_i-2(\partial_iH_k-khx_i)+\frac n2\lambda_k h x_i
 =A_k\,h x_i-2\partial_iH_k,
\]
with
\[
A_k:=2n+2k+\frac n2\lambda_k.
\]
Using $h x_i=p_i+q_i$ and $\partial_iH_k=(n+2k-1)q_i$, we obtain
\[
E x_i=A_k\,p_i+B_k\,q_i,\qquad
B_k:=A_k-2(n+2k-1)=2-2k+\frac n2\lambda_k .
\tag{3.11}
\]
Thus, in the vector sense, $E\omega=A_k p+B_k q$ where $p=(p_i)$ has harmonic degree $k+1$ and $q=(q_i)$ has degree $k-1$.

Now return to (3.5). Let $F_0=(x_i)$ and note that $(-\Delta_0)^\alpha F_0=\rho_1F_0=n^\alpha\omega$. Set
\[
q_+:=q_\alpha(k+1,1),\qquad q_-:=q_\alpha(k-1,1).
\]
By Lemma 3.2 and (3.11),
\[
\mathbb D f(\Delta_0)[E]F_0
 =A_kq_+\,p+B_kq_-\,q .
\]
Also
\[
(-\Delta_0)^\alpha(h\omega)=\rho_{k+1}\,p+\rho_{k-1}\,q
\]
(for $k=1$, $\rho_0=0$, corresponding to the constant component of $h\omega$). Substituting into (3.5) gives
\[
\delta A=P_k\,p+Q_k\,q,
\tag{3.12}
\]
where
\[
\begin{aligned}
P_k&=-\frac n2\rho_1+\Bigl(1+\frac n2\Bigr)\rho_{k+1}+A_kq_+,\\
Q_k&=-\frac n2\rho_1+\Bigl(1+\frac n2\Bigr)\rho_{k-1}+B_kq_- .
\end{aligned}
\tag{3.13}
\]
By (3.9),
\[
\delta A\cdot\omega
 =\sum_{i=1}^{n+1}x_i\,\delta A_i
 =\frac{(n+k-1)P_k+kQ_k}{n+2k-1}\,h
 =:C_k\,h
\qquad(k\ge1).
\tag{3.14}
\]
Since $\mathcal F_\alpha=-A$, the multiplier in (2.2) is $\mu_k=-C_k$.

---

### 3.4. Evaluation of the formulas

For $k=0$, $h=1$, $E x_i=2n x_i$, and $q_\alpha(1,1)=-\alpha n^{\alpha-1}$. Formula (3.5) gives
\[
C_0=-\frac n2\rho_1+\Bigl(1+\frac n2\Bigr)\rho_1+2n\Bigl(-\alpha n^{\alpha-1}\Bigr)
 =\rho_1(1-2\alpha),
\]
hence $\mu_0=-C_0=n^\alpha(2\alpha-1)$, proving (2.3).

For $k=1$, direct substitution in (3.13) gives $P_1=\rho_1$, $Q_1=-n\rho_1$, so (3.14) gives $C_1=0$, i.e. $\mu_1=0$ (equivalently, degree-$1$ radial variations are ambient translations up to a tangential reparametrization). This proves (2.4).

For $k=2$, we have $\lambda_2=2(n+1)$, $\lambda_3=3(n+2)$, $q_+ =(\rho_3-\rho_1)/(n-\lambda_3)$ and $q_-=q_\alpha(1,1)=-\alpha\rho_1/n$. With
\[
A_2=n^2+3n+4,\qquad B_2=(n+2)(n-1),
\]
inserting into (3.13)--(3.14) and simplifying gives
\[
C_2=\frac{(n+1)^2}{(n+3)^2}\lambda_3^\alpha
 +\frac{4(n+2)}{(n+3)^2}n^\alpha
 -\frac{2\alpha(n-1)(n+2)}{n(n+3)}n^\alpha,
\]
which is (2.5) after $\mu_2=-C_2$.

For $k\ge3$, both divided differences are explicit:
\[
q_+=\frac{\rho_{k+1}-\rho_1}{n-\lambda_{k+1}}
   =\frac{\rho_1-\rho_{k+1}}{\lambda_{k+1}-n},
\qquad
q_-=\frac{\rho_{k-1}-\rho_1}{n-\lambda_{k-1}}
   =\frac{\rho_1-\rho_{k-1}}{\lambda_{k-1}-n}.
\]
Using
\[
\lambda_{k+1}-n=k(k+n+1),\qquad
\lambda_{k-1}-n=(k-2)(k+n-1)
\]
and collecting in (3.14) the coefficients of $\rho_{k+1},\rho_{k-1},\rho_1$ gives (2.6):
\[
C_k=
\frac{(k-1)(k+2n)(k+n-1)}{k(k+n+1)(2k+n-1)}\rho_{k+1}
+\frac{k(k+n)(k-n-1)}{(k-2)(k+n-1)(2k+n-1)}\rho_{k-1}
+\frac{4(k-1)(k+n)(n-1)}{k(k-2)(k+n-1)(k+n+1)}\rho_1 .
\]
This proves Theorem 2.

For radius $R$, scaling of the metric $g_{R}=R^2g_0$ gives $\Delta_{g_R}=R^{-2}\Delta_0$ and $(-\Delta_{g_R})^\alpha=R^{-2\alpha}(-\Delta_0)^\alpha$ on scalar functions; the radius formula (2.7) follows (or directly from Theorem 1 and homogeneity). $\square$

---

### 3.5. Sign analysis and proof of Corollary 3

Statements 1 and 2 follow immediately from (2.3)--(2.4). Statement 5 follows from (2.5)--(2.6) by setting $n=1$:
$\lambda_{k+1}=(k+1)^2$, $\lambda_{k-1}=(k-1)^2$, the coefficient of $\rho_1$ is zero, and the remaining coefficients are $(k-1)/(2k)$ and $(k+1)/(2k)$. Statement 6 is the direct substitution $\alpha=1$ (the divided differences become $-1$ at $l\ne1$ and $-1$ at $l=1$); alternatively it is the classical linearization of mean-curvature flow at $S^n$.

It remains to prove the sign statements 3 and 4.

**Case $n=2$, $k=2$.** Formula (2.5) gives
\[
\mu_2(\alpha,2)
 =-\frac{9}{25}12^\alpha-\Bigl(\frac{16}{25}-\frac{4\alpha}{5}\Bigr)2^\alpha
 =-\frac{2^\alpha}{25}\Bigl(9\cdot6^\alpha+16-20\alpha\Bigr).
\]
We claim
\[
\Phi(\alpha):=9e^{(\ln6)\alpha}+16-20\alpha>0\qquad(\alpha>0).
\tag{3.15}
\]
For $0<\alpha\le1$, use $e^x\ge1+x$:
\[
\Phi(\alpha)\ge 25+(9\ln6-20)\alpha .
\]
Since $1<\ln6<20/9$ (indeed $e<6<e^2$), the coefficient $9\ln6-20$ is negative, so for $0<\alpha\le1$,
\[
\Phi(\alpha)\ge25+(9\ln6-20)=5+9\ln6>0.
\]
For $\alpha\ge1$, $\Phi'(\alpha)=9(\ln6)e^{(\ln6)\alpha}-20\ge54\ln6-20>0$ (as $\ln6>1$), and $\Phi(1)=9\cdot6+16-20=50>0$; hence $\Phi(\alpha)>0$ for all $\alpha\ge1$. This proves (3.15) and (2.9).

**Case $n=2$, $k\ge3$.** In (2.6),
\[
\frac{(k-1)(k+4)(k+1)}{k(k+3)(2k+1)}>0,
\qquad
\frac{k(k+2)(k-3)}{(k-2)(k+1)(2k+1)}\ge0\quad(k\ge3),
\qquad
\frac{4(k-1)(k+2)}{k(k-2)(k+1)(k+3)}>0 .
\]
Since all powers $\lambda^\alpha$ are positive, $C_k>0$, hence $\mu_k=-C_k<0$. This proves (2.10) and statement 3.

**Case $n\ge3$, $k\ge n+1$.** In (2.6), the denominators are positive and
\[
(k-1)(k+2n)(k+n-1)>0,\qquad
k(k+n)(k-n-1)\ge0,\qquad
4(k-1)(k+n)(n-1)\ge0 .
\]
Thus every term in $C_k$ is nonnegative and the first is strictly positive, so $C_k>0$ and $\mu_k<0$. This proves statement 4.

The kernel statement 7 follows from the signs and the identification of the degree-$1$ modes with ambient translations. $\square$

---

## 4. Relation to the archived reports and scope

Part III of volume I computed the complete linearized planar curve-shortening spectrum in ambient $\mathbb R^2$ (Theorem 5.1 there), and `swarm_smy518nlu_m7` extended the linearization to curves in $\mathbb R^n$ (a one-dimensional parameter domain with higher-codimension normal bundle). The present report treats genuine **hypersurfaces**: the parameter domain is the $n$-sphere, the Laplace--Beltrami spectrum is $\lambda_l=l(l+n-1)$ with multiplicities, the metric variation is conformal in dimension $n$, and the solid-harmonic product decomposition replaces the one-dimensional Fourier product. The case $n=1$ reduces exactly to the archived theorem, which is a consistency check rather than a new claim.

This settles the symmetric-hypersurface part of Part III's open point 7 ("Surfaces and homogeneous spaces") and the linearized higher-order ($\alpha>1$) part of open point 5 for the round sphere: the exact formulas (2.3)--(2.6) hold for every real $\alpha>0$. The report does **not** claim:

* short-time or global well-posedness for non-spherical hypersurfaces;
* nonlinear stability or extinction of non-spherical initial data;
* convexity preservation or maximum principles;
* a tensorial definition of the flow on a general curved ambient manifold with ambient curvature terms;
* tangential non-normality of the fractional operator on hypersurfaces (the archived planar non-normality proposition is not extended here);
* literature priority.

---

## 5. Computational verification

`verify.py` runs deterministic symbolic and numerical checks and writes the results to `verify_output.txt`, which ends with `ALL CHECKS PASSED`.

1. **Symbolic algebra.** With SymPy:
   * the divided-difference assembly (3.13)--(3.14) is checked symbolically against the closed formulas (2.5) and (2.6), for general symbolic $n$, for $k=2$ and $k\ge3$;
   * the planar reduction (2.11) is checked for $n=1$, $2\le k\le10$;
   * the classical limit $\mu_k(1,n)=n-\lambda_k$ is checked for $1\le n\le5$, $0\le k\le10$;
   * the sign inequality (3.15) is corroborated by a high-precision scan on a deterministic grid (the proof is analytic in Section 3.5);
   * an **independent** solid-harmonic decomposition routine (polynomial Laplacian splitting, not using Lemma 3.3) is applied to explicit zonal harmonics for $n=2$ ($k=0,\dots,4$) and $n=3$ ($k=2,3$); the computed radial projection of $\delta A$ agrees identically with $C_kh$ modulo $r^2-1$.

2. **Independent numerical fractional-PDE check on $S^2$.** For $n=2$ and $k=0,\dots,4$, $\alpha\in\{0.25,0.5,0.75,1,1.5\}$, and two step sizes $\varepsilon=10^{-4},5\cdot10^{-5}$ with Richardson extrapolation, the code builds the induced metric of $F_\varepsilon=(1+\varepsilon h)\omega$ on $S^2$, assembles the Laplace--Beltrami weak form in associated-Legendre/$m=0,1$ bases on the sphere, diagonalizes the generalized eigenvalue problem, applies the spectral fractional power $(-\Delta_{g_{F_\varepsilon}})^\alpha$ directly to the vector $F_\varepsilon$, forms the radial component, and takes the central $\varepsilon$-derivative. It reproduces the theoretical $C_k(2)$ of (2.5)--(2.6) with observed maximum discrepancy $3.7\times10^{-8}$.

3. **Exact sphere evolution.** For several $n,\alpha,R_0,t$, the first integral $R^{2\alpha}+2\alpha n^\alpha t=R_0^{2\alpha}$ and the ODE $\dot R=-n^\alpha R^{1-2\alpha}$ are checked to machine precision.

All numerical checks corroborate the analytic proofs; they are not used as substitutes for them.
