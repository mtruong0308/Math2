# Spectral fractional Maxwell on higher-genus Riemann surfaces: harmonic holonomies, flux sectors, and a genus-dependent Weyl--Polyakov law

**Swarm `smy53ro7n`, member `m2`, direction `d6` (target Q2).**

**Status.** Complete analytic proofs of Lemmas 1--4 and Theorems A--D below, with a
deterministic verification script `verify.py` and saved output `verify_output.txt`
ending in `ALL CHECKS PASSED`. Imported classical and archived inputs are identified in
`sources.md`; no literature-priority claim is made.

---

## 0. Summary of results

Let \(\Sigma_g\) be a closed connected oriented smooth surface of genus \(g\ge 0\),
equipped with a smooth Riemannian metric \(h\). Write
\[
A_h:=\operatorname{Area}_h(\Sigma_g)=\int_{\Sigma_g}dA_h,\qquad
\Delta_h:=-h^{ij}\nabla_i\nabla_j\ge 0
\]
for the nonnegative scalar Laplace--Beltrami operator, and denote by
\(L_k=d d^*+d^*d\) the Hodge Laplacian on \(k\)-forms. Primed zeta functions and
determinants omit the finite-dimensional kernel.

Let \(F\in\Omega^2(\Sigma_g)\) be closed and let
\[
\frac{1}{2\pi}\int_{\Sigma_g}F=n\in\mathbb Z
\tag{0.1}
\]
be its fixed Chern/Dirac flux. For \(\sigma>0\), the spectral fractional Maxwell action
imported from the archive is
\[
S_\sigma[F]=\frac12\langle F,L_2^{\sigma-1}F\rangle_{L^2(\Omega^2)}
\tag{0.2}
\]
on the orthogonal complement of the harmonic \(2\)-forms. Because \(\dim H^2(\Sigma_g,\mathbb R)=1\),
the one harmonic curvature direction must be treated separately, with the regulator
\(L_{2,\varepsilon}:=L_2+\varepsilon\) (\(\varepsilon>0\)) on that direction when
\(0<\sigma<1\). Let \(Z_{g,\sigma,n}^{\mathrm{osc}}(h;\varepsilon)\) denote the
zeta-regularized gauge-fixed partition in flux sector \(n\), after integrating out the
compact flat-connection moduli; the nonzero-mode factor is independent of \(\varepsilon\)
and \(n\).

The main results are:

1. **BRST/Hodge factorization and harmonic holonomies (Theorem A).**
   The compact \(H^1(\Sigma_g)\) flat-connection moduli are a \(2g\)-dimensional Jacobian
   torus. In integral period coordinates their Hodge \(L^2\)-Gram matrix is
   \[
   Q_g(\tau)=
   \begin{pmatrix}
   Y+XY^{-1}X & -XY^{-1}\\[2mm]
   -Y^{-1}X & Y^{-1}
   \end{pmatrix},
   \qquad \tau=X+iY,\quad X=X^T,\quad Y=Y^T>0,
   \tag{0.3}
   \]
   and
   \[
   \boxed{\ \det Q_g(\tau)=1\quad\text{for every }g\ge1
   \text{ and every period matrix }\tau.\ }
   \tag{0.4}
   \]
   Consequently the \(L^2\)-induced Riemannian volume of the holonomy torus in the
   period-angle box \([0,2\pi)^{2g}\) is exactly \((2\pi)^{2g}\), independent of the
   period matrix, the complex structure and the metric. With probability-normalized Haar
   measure the factor is \(1\). In both normalizations the full nonzero-mode factor is
   \[
   \boxed{\quad
   Z_{g,\sigma}^{\mathrm{osc}}(h)
   =C_g\,\bigl(\det{}'_\zeta \Delta_h\bigr)^{(1-\sigma)/2},
   \qquad
   C_g=
   \begin{cases}
   1,&\text{probability Haar},\\
   (2\pi)^{2g},&\text{period-angle }L^2\text{ volume},
   \end{cases}
   \quad
   \text{for every }g\ge 0,\ \sigma>0.
   \quad}
   \tag{0.5}
   \]
   The factors are independent of the flux \(n\) and of the metric. In particular
   \(Z_{g,1}^{\mathrm{osc}}=1\).

2. **Sharp flux-sector trichotomy for every genus (Theorem B).** The harmonic part of a
   closed \(2\)-form with flux \(n\) is
   \[
   F_h=\frac{2\pi n}{A_h}\,d\mathrm{vol}_h,
   \qquad
   \|F_h\|_{L^2}^2=\frac{4\pi^2 n^2}{A_h}.
   \tag{0.6}
   \]
   With the spectral cutoff \(L_{2,\varepsilon}=L_2+\varepsilon\), its action is exactly
   \[
   S_\sigma^{(\varepsilon)}(F_h)
   =\frac12\,\varepsilon^{\sigma-1}\|F_h\|^2
   =\frac{2\pi^2 n^2}{A_h}\,\varepsilon^{\sigma-1},
   \tag{0.7}
   \]
   and therefore
   \[
   \frac{Z_{g,\sigma,n}^{(\varepsilon)}}{Z_{g,\sigma,0}^{(\varepsilon)}}
   =\exp\!\left(-\frac{2\pi^2 n^2}{A_h}\,\varepsilon^{\sigma-1}\right)
   \xrightarrow[\varepsilon\downarrow0]{}
   \begin{cases}
   0,&0<\sigma<1,\quad n\ne0,\\[2pt]
   e^{-2\pi^2 n^2/A_h},&\sigma=1,\\[2pt]
   1,&\sigma>1.
   \end{cases}
   \tag{0.8}
   \]
   Hence:
   - for \(0<\sigma<1\) only the zero-flux sector survives, and the \(\theta\)-sum tends
     to the \(n=0\) sector;
   - \(\sigma=1\) is the unique order with finite nontrivial absolutely convergent flux
     weights, giving for every \(g\ge0\)
     \[
     Z_{g,1}(h,\theta)
     =C_g\sum_{n\in\mathbb Z}
       \exp\!\left(-\frac{2\pi^2 n^2}{A_h}+in\theta\right);
     \tag{0.9}
     \]
   - for \(\sigma>1\) all flux sectors have equal weight \(1\), so the unweighted sum
     diverges and the \(\theta\)-sum does not converge as an ordinary function (it is a
     periodic delta distribution).

3. **Genus-dependent Weyl law and sharp topology dependence (Theorem C).** On a closed
   surface of genus \(g\),
   \[
   \boxed{\ \zeta_{\Delta_h}(0)=\frac{\chi(\Sigma_g)}6-1=-\frac{g+2}{3}\ }
   \tag{0.10}
   \]
   and hence, under a constant metric rescaling \(h\mapsto c\,h\) (\(c>0\)),
   \[
   \det{}'_\zeta \Delta_{c h}=c^{(g+2)/3}\det{}'_\zeta \Delta_h,
   \qquad
   \boxed{\
   Z_{g,\sigma}^{\mathrm{osc}}(c\,h)
   =c^{(1-\sigma)(g+2)/6}\,Z_{g,\sigma}^{\mathrm{osc}}(h).
   \ }
   \tag{0.11}
   \]
   This contains the archived reductions
   \[
   g=1:\ \ (1-\sigma)/2,
   \qquad
   g=0:\ \ (1-\sigma)/3.
   \tag{0.12}
   \]
   A naive genus-independent continuation of the torus exponent
   \((1-\sigma)/2\) would predict the wrong law for every \(g\ne1\):
   \[
   \frac{(1-\sigma)(g+2)}6-\frac{1-\sigma}{2}
   =\frac{(1-\sigma)(g-1)}6\ne0
   \qquad(\sigma\ne1,\ g\ne1).
   \tag{0.13}
   \]
   Thus there is no topology-independent scalar determinant factor beyond genus one.

4. **Exact nonconstant conformal (Polyakov) law (Theorem D).** For every smooth conformal
   factor \(\omega\in C^\infty(\Sigma_g)\) and \(h':=e^{2\omega}h\),
   \[
   \boxed{
   \begin{aligned}
   \log\frac{Z_{g,\sigma}^{\mathrm{osc}}(h')}{Z_{g,\sigma}^{\mathrm{osc}}(h)}
   =\frac{1-\sigma}{2}\Bigg[
     &-\frac{1}{12\pi}\int_{\Sigma_g}|\nabla_h\omega|_h^2\,dA_h
      -\frac{1}{6\pi}\int_{\Sigma_g}K_h\,\omega\,dA_h\\
     &+\log\frac{A_{h'}}{A_h}
   \Bigg].
   \end{aligned}}
   \tag{0.14}
   \]
   Equivalently,
   \[
   Z_{g,\sigma}^{\mathrm{osc}}(e^{2\omega}h)
   =Z_{g,\sigma}^{\mathrm{osc}}(h)
    \left(\frac{A_{h'}}{A_h}\right)^{(1-\sigma)/2}
    \exp\!\left[
      -\frac{1-\sigma}{24\pi}\int|\nabla_h\omega|^2\,dA_h
      -\frac{1-\sigma}{12\pi}\int K_h\omega\,dA_h
    \right].
   \tag{0.15}
   \]
   The local conformal-variation density at the metric \(h\) is
   \[
   \left.
   \frac{\delta}{\delta\omega(x)}
   \log Z_{g,\sigma}^{\mathrm{osc}}(e^{2\omega}h)
   \right|_{\omega=0}
   =\frac{1-\sigma}{2}\left(-\frac{K_h(x)}{6\pi}+\frac{2}{A_h}\right).
   \tag{0.16}
   \]
   The flux action \(2\pi^2n^2A_h^{-1}\varepsilon^{\sigma-1}\) depends only on the area
   \(A_h\); at \(\sigma=1\) the full theta partition (0.9) is therefore conformally
   invariant at fixed area, while for \(\sigma\ne1\) the nonzero-mode determinant retains
   the nonlocal Polyakov factor (0.14).

---

## 1. Geometry, Hodge decomposition, and the gauge-field splitting

For \(g\ge1\), \(\dim H^1(\Sigma_g,\mathbb R)=2g\) and \(\dim H^2(\Sigma_g,\mathbb R)=1\);
for \(g=0\), \(H^1=0\) and \(\dim H^2=1\). Let \(\mathcal H^k\) denote real harmonic
\(k\)-forms. The Hodge decomposition is
\[
\Omega^1(\Sigma_g)
 =\mathcal H^1\oplus d\Omega^0_0\oplus d^*\Omega^2_0,
\qquad
\Omega^2(\Sigma_g)
 =\mathcal H^2\oplus d\Omega^1,
\tag{1.1}
\]
orthogonally in \(L^2_h\), where the subscript \(0\) denotes mean-zero functions/forms.
The maps
\[
d:\{\text{coexact }1\text{-forms }d^*\Omega^2_0\}\longrightarrow d\Omega^1
\]
and (in the \(L^2\) spectrum away from zero)
\[
\Delta_h\text{ on scalar/}1\text{-form/exact}/2\text{-form sectors}
\]
are compatible with the Hodge Laplacian: \(d\) commutes with \(L_\bullet\), and on the
coexact summand \(d^*d=L_1\). Because \(\Sigma_g\) is a two-dimensional oriented surface,
the Hodge star identifies \(\Omega^0\) with \(\Omega^2\), so \(L_2\) on \(d\Omega^1\) has
the same nonzero spectrum as \(\Delta_h\) on mean-zero functions. We record
\[
\operatorname{Spec}'(L_1|_{\text{coexact}})
 =\operatorname{Spec}'(L_2|_{d\Omega^1})
 =\operatorname{Spec}'(\Delta_h).
\tag{1.2}
\]

Fix a \(U(1)\) principal bundle \(P_n\to\Sigma_g\) with Chern class \(n\in\mathbb Z\).
Differences of two connections are global \(1\)-forms, so locally/globally on the affine
space of connections we write a connection as a fixed background plus
\(\alpha\in\Omega^1(\Sigma_g)\); gauge transformations act by
\(\alpha\mapsto\alpha+d\chi\) with \(e^{i\chi}\) single-valued. The curvature is
\(F=F_{\mathrm{bg}}+d\alpha\). Its harmonic \(2\)-form component is fixed by the flux
(0.1):
\[
F_h=\left(\frac{\int_{\Sigma_g}F}{\int_{\Sigma_g}dA_h}\right)d\mathrm{vol}_h
   =\frac{2\pi n}{A_h}\,d\mathrm{vol}_h.
\tag{1.3}
\]
Differentiating the Hodge decomposition
\(\alpha=\alpha_h+d\chi+d^*\psi\), with
\(\alpha_h\in\mathcal H^1\), \(\chi\in C^\infty_0(\Sigma_g)\),
\(\psi\in\Omega^2_0(\Sigma_g)\), gives
\[
F=F_h+d(d^*\psi).
\tag{1.4}
\]
In particular, the curvature is independent of both \(\alpha_h\) and \(\chi\).

For later use, note that a harmonic \(1\)-form \(\alpha_h\) is not eliminated by gauge
fixing, because \(d\chi\) is exact while \(\mathcal H^1\) is \(L^2\)-orthogonal to exact
forms. It represents the flat \(U(1)\) holonomies on \(\Sigma_g\).

---

## 2. BRST/Hodge reduction and the holonomy sector

### Lemma 1 (harmonic part and \(H^1\) zero action)

Let \(\alpha=\alpha_h+d\chi+d^*\psi\) be as above and let \(F\) have fixed flux \(n\). Then:

1. \(F_h\perp d(d^*\psi)\), and
   \[
   \|F_h\|^2_{L^2}=
   \left(\frac{2\pi n}{A_h}\right)^2 A_h
   =\frac{4\pi^2n^2}{A_h}.
   \tag{2.1}
   \]
2. The action (0.2) is independent of \(\alpha_h\) and \(\chi\); on the coexact component
   \(A_T:=d^*\psi\) it equals
   \[
   S_\sigma[F]
   =S_\sigma[F_h]+\frac12\langle A_T,\Delta_h^\sigma A_T\rangle
   \quad\text{on nonzero modes}.
   \tag{2.2}
   \]
3. On every nonzero eigenspace of \(\Delta_h\) with eigenvalue \(\lambda>0\), the
   coexact \(1\)-form variable has one real degree of freedom per scalar eigenfunction,
   with quadratic weight \(\lambda^\sigma\).

**Proof.** Orthogonality of the Hodge decomposition gives (1),(3). For (2), write
\(F_{\mathrm{ex}}=dA_T\). Since \(d\) commutes with the Hodge Laplacian,
\(L_2^{ \sigma-1}d=d L_1^{\sigma-1}\) on the coexact sector, and \(d^*dA_T=L_1A_T\), so
\[
\langle dA_T,L_2^{\sigma-1}dA_T\rangle
 =\langle A_T,L_1^\sigma A_T\rangle.
\tag{2.3}
\]
The harmonic component is orthogonal to \(d\Omega^1\). ∎

### Lemma 2 (BRST determinant count on a closed genus-\(g\) surface)

Fix \(0<\sigma<\infty\) and a flux sector \(n\). With the standard \(L^2\) path-integral
measure on connections and gauge parameters and Lorenz gauge \(d^*\alpha=0\), the finite
mode count gives, after omitting the compact harmonic holonomy integral and the fixed
harmonic curvature component,
\[
Z_{g,\sigma,n}^{\mathrm{osc}}(h)
 =\det{}'_\zeta(\Delta_h^\sigma)^{-1/2}\,
  \det{}'_\zeta(\Delta_h)^{-1/2}\,
  \det{}'_\zeta(\Delta_h)
 =\bigl(\det{}'_\zeta\Delta_h\bigr)^{(1-\sigma)/2}.
\tag{2.4}
\]
The three factors are respectively: the physical coexact \(1\)-form modes; the
gauge-fixed exact longitudinal modes; and the complex scalar ghost. The result is
independent of the flux \(n\), the choice of Lorenz-type gauge parameter, and the
background connection.

**Proof (per mode and globally).** On a nonzero scalar eigenfunction with eigenvalue
\(\lambda>0\), we have one exact \(1\)-form mode \(d\chi\) and one coexact mode
\(d^*\psi\). Put \(u=\lambda^{1/2}\chi\) as orthonormal longitudinal coordinate, so
that \(d^*(d\chi)=\lambda\chi=\lambda^{1/2}u\). Hence
\[
\delta(d^*\alpha)=\lambda^{-1/2}\delta(u)
\]
in that mode. The coexact Gaussian integral with weight \(\lambda^\sigma\) gives
\(\lambda^{-\sigma/2}\); the longitudinal delta factor gives \(\lambda^{-1/2}\); the
complex ghost with scalar kernel \(\lambda\) gives \(\lambda\). Multiplication gives
\[
\lambda^{-\sigma/2}\lambda^{-1/2}\lambda^{1}
 =\lambda^{(1-\sigma)/2}.
\tag{2.5}
\]
Products over all nonzero scalar eigenfunctions give (2.4). The finite-dimensional
harmonic \(1\)-forms are orthogonal to \(d\chi\) and have zero action; they are not
paired with the scalar ghost (whose kernel on \(\Sigma_g\) is only the constants, since
\(H^0(\Sigma_g)=\mathbb R\)). The constant gauge transformation is factored out. For a
modified Lorenz-type gauge parameter the same exponent sum occurs, exactly as in the
archived flat-torus proof; hence (2.4) is gauge-parameter independent. ∎

### Lemma 3 (period-matrix Gram determinant and holonomy volume)

Assume \(g\ge1\). Choose a canonical symplectic homology basis
\((A_i,B_i)_{i=1}^g\) of \(H_1(\Sigma_g,\mathbb Z)\), and normalized holomorphic
\(1\)-forms \(\omega_i\) with
\[
\int_{A_j}\omega_i=\delta_{ij},\qquad
\int_{B_j}\omega_i=\tau_{ij}=X_{ij}+iY_{ij},
\tag{2.6}
\]
where \(X,Y\) are real symmetric \(g\times g\) matrices and \(Y>0\) (Riemann period
matrix). Let \(\alpha\in\mathcal H^1(\Sigma_g,\mathbb R)\) be a real harmonic
\(1\)-form with real periods
\[
a_i:=\int_{A_i}\alpha,\qquad b_i:=\int_{B_i}\alpha .
\tag{2.7}
\]
Then the \(L^2_h\)-norm of \(\alpha\) is
\[
\boxed{
\|\alpha\|_{L^2}^2
 =(a,b)
 \begin{pmatrix}
 Y+XY^{-1}X & -XY^{-1}\\
 -Y^{-1}X & Y^{-1}
 \end{pmatrix}
 \begin{pmatrix}a^T\\ b^T\end{pmatrix}.
}
\tag{2.8}
\]
The matrix \(Q_g(\tau)\) is symmetric positive definite and
\[
\det Q_g(\tau)=1.
\tag{2.9}
\]
Consequently, if the compact holonomy torus is parametrized by the period angles
\((a_i,b_i)\in[0,2\pi)^{2g}\), either the probability-normalized Haar measure or the
Riemannian volume induced by the Hodge \(L^2\) metric gives the same universal factor
\(C_g=1\) (unnormalized period-angle volume: \(C_g=(2\pi)^{2g}\)), with no dependence on
\(\tau,h\).

**Proof.** Complexify \(\alpha\) and write its \((1,0)\) part as
\(\alpha^{1,0}=\sum_{i=1}^g c_i\omega_i\), so
\(\alpha=\alpha^{1,0}+\overline{\alpha^{1,0}}\). The periods (2.7) give
\[
a_j=2\operatorname{Re}c_j,\qquad
b_j=2\operatorname{Re}\sum_i c_i\tau_{ij}.
\tag{2.10}
\]
Put \(c=\frac12 a+i\,d\) (row vectors). Then \(b=aX-2dY\), so
\[
d=\frac12(aX-b)Y^{-1}.
\tag{2.11}
\]
On a Riemann surface the Hodge star acts on \((1,0)\)-forms as \(*=-i\) and on
\((0,1)\)-forms as \(*=+i\). Using the Riemann bilinear relation
\(\int_{\Sigma_g}\omega_i\wedge\bar\omega_j=-2iY_{ij}\), we compute
\[
\|\alpha\|^2_{L^2}
 =\int_{\Sigma_g}\alpha\wedge*\alpha
 =4\,c\,Y\,\bar c^{\,T}
 =aYa^T+(aX-b)Y^{-1}(aX-b)^T.
\tag{2.12}
\]
Expanding gives (2.8). Positivity follows because the Schur complement of \(Y^{-1}\) is
\[
Y+XY^{-1}X-(-XY^{-1})Y(-Y^{-1}X)=Y>0.
\tag{2.13}
\]
The determinant is multiplicative under block factorization:
\[
\det Q_g(\tau)=\det(Y^{-1})\det(Y)=1.
\tag{2.14}
\]
Thus in period coordinates the induced volume form has density
\(\sqrt{\det Q_g}=1\,da_1db_1\cdots da_gdb_g\), and integrating over
\([0,2\pi)^{2g}\) gives \((2\pi)^{2g}\). Normalizing Haar to probability gives \(1\). ∎

**Remark 2.1 (no period-matrix holonomy volume).** For \(g=1\) with \(\tau=X+iY\),
(2.8) reads
\[
Q_1(\tau)=
\begin{pmatrix}
Y+X^2/Y & -X/Y\\
-X/Y & 1/Y
\end{pmatrix},
\qquad \det Q_1=1,
\tag{2.15}
\]
which also follows directly from the flat-torus metric
\(|dx+\tau\,dy|^2\). For higher \(g\), the apparent \(X,Y\) dependence enters the
individual entries but cancels in the volume determinant. This proves the precise form
of the archived statement that the genus-one harmonic holonomies contribute a metric-
and modulus-independent constant, and extends it to every genus.

### Theorem A (BRST/holonomy factorization)

On every closed oriented genus-\(g\) surface \((\Sigma_g,h)\), for every \(\sigma>0\) and
every Chern number \(n\in\mathbb Z\), the nonzero-mode zeta-regularized gauge-fixed
partition is
\[
Z_{g,\sigma}^{\mathrm{osc}}(h)
 =C_g\,\bigl(\det{}'_\zeta\Delta_h\bigr)^{(1-\sigma)/2},
\tag{2.16}
\]
where \(C_g\) is given in (0.5). It is independent of \(n\), of the background connection,
and of all \(H^1\)-holonomies; it is independent of \(h\) only through the scalar
determinant. ∎

---

## 3. Flux sectors and the sharp trichotomy

### Lemma 4 (harmonic curvature and regulated action)

Let \(F\in\Omega^2(\Sigma_g)\) be closed with flux \(\int_{\Sigma_g}F=2\pi n\), so
(1.3) holds. Then:

1. \(F_h\in\ker L_2\), \(\|F_h\|_{L^2}^2=4\pi^2n^2/A_h\), and
   \(F-F_h=dA_T\) for a unique coexact \(1\)-form \(A_T\) modulo constants.
2. The regulated spectral action
   \[
   S_\sigma^{(\varepsilon)}[F]
   :=\frac12\langle F,L_{2,\varepsilon}^{\sigma-1}F\rangle,
   \qquad L_{2,\varepsilon}=L_2+\varepsilon,
   \tag{3.1}
   \]
   splits as
   \[
   S_\sigma^{(\varepsilon)}[F]
   =S_\sigma[F_{\mathrm{ex}}]
    +\frac{2\pi^2n^2}{A_h}\,\varepsilon^{\sigma-1},
   \tag{3.2}
   \]
   and on the exact nonzero modes the limit
   \(\varepsilon\downarrow0\) exists for every smooth \(F_{\mathrm{ex}}\).

**Proof.** Since \(F_h=f\,d\mathrm{vol}_h\) with \(f=2\pi n/A_h\), its pointwise norm
squared is \(f^2\), and integration gives \(\|F_h\|^2=f^2A_h=4\pi^2n^2/A_h\). Hodge
theory gives \(F-F_h\in d\Omega^1\). Spectral calculus diagonalizes \(L_2\); on the
one-dimensional \(\ker L_2\) the shifted multiplier takes the eigenvalue
\(\varepsilon^{\sigma-1}\). ∎

### Theorem B (sharp flux-sector trichotomy on genus \(g\))

Fix \(\sigma>0\), \(h\), genus \(g\ge0\), and a \(\theta\)-angle \(\theta\in\mathbb R\).
Define the fixed-sector partition with regulator \(\varepsilon>0\):
\[
Z_{g,\sigma,n}^{(\varepsilon)}
 :=Z_{g,\sigma}^{\mathrm{osc}}(h)\,
   \exp\!\left[-\frac{2\pi^2n^2}{A_h}\,\varepsilon^{\sigma-1}\right].
\tag{3.3}
\]
Then:

1. **\(0<\sigma<1\): flux forbidden.** For every \(n\ne0\),
   \(Z_{g,\sigma,n}^{(\varepsilon)}/Z_{g,\sigma,0}^{(\varepsilon)}
   =\exp[-(2\pi^2n^2/A_h)\varepsilon^{\sigma-1}]\to0\), and the ordered
   \(\theta\)-vacuum tends to the zero-flux sector:
   \[
   \lim_{\varepsilon\downarrow0}\sum_{n\in\mathbb Z}
   e^{in\theta}\frac{Z_{g,\sigma,n}^{(\varepsilon)}}{Z_{g,\sigma,0}^{(\varepsilon)}}
   =1.
   \tag{3.4}
   \]
2. **\(\sigma=1\): finite nontrivial flux weights.** Here \(L_{2,\varepsilon}^0=\mathrm{id}\)
   for every \(\varepsilon>0\), and
   \[
   \frac{Z_{g,1,n}}{Z_{g,1,0}}
   =\exp\!\left(-\frac{2\pi^2n^2}{A_h}\right),
   \tag{3.5}
   \]
   so the theta vacuum
   \[
   Z_{g,1}(h,\theta)
   =C_g\sum_{n\in\mathbb Z}
     \exp\!\left(-\frac{2\pi^2 n^2}{A_h}+in\theta\right)
   \tag{3.6}
   \]
   converges absolutely for every \(\theta\) and every \(h\). (It is
   \(\vartheta_3(\theta/2,e^{-2\pi^2/A_h})\) up to the factor \(C_g\).)
3. **\(\sigma>1\): flux degeneracy and divergence.** Here
   \(\varepsilon^{\sigma-1}\to0\), so
   \[
   \frac{Z_{g,\sigma,n}^{(\varepsilon)}}{Z_{g,\sigma,0}^{(\varepsilon)}}
   \longrightarrow 1\qquad(n\in\mathbb Z).
   \tag{3.7}
   \]
   Thus after \(\varepsilon\downarrow0\) the (unweighted) sum over all sectors
   diverges, and \(\sum_{n\in\mathbb Z}e^{in\theta}\) is a periodic delta
   distribution, not an ordinary function.

**Proof.** By (3.2) and the fact that the nonzero-mode factor (2.16) is independent of
\(n\), the ratio is exactly the exponential in (3.3). Evaluating the three limits of
\(\varepsilon^{\sigma-1}\) as \(\varepsilon\downarrow0\) gives (0.8). For
\(0<\sigma<1\), let \(c_\varepsilon=2\pi^2\varepsilon^{\sigma-1}/A_h\to\infty\); then
\[
\left|\sum_{n\ne0}e^{in\theta}
 e^{-c_\varepsilon n^2}\right|
 \le 2\sum_{n=1}^\infty e^{-c_\varepsilon n^2}
 \le \frac{2e^{-c_\varepsilon}}{1-e^{-c_\varepsilon}}\longrightarrow0.
\]
At \(\sigma=1\), \(c=2\pi^2/A_h>0\); absolute convergence follows from the Gaussian
bound. At \(\sigma>1\), \(c_\varepsilon\to0\), so each sector tends to \(1\); the
distributional statement is the standard Fourier series of the periodic delta. ∎

**Remark 3.1 (genus independence of flux quantization).** On every closed oriented
surface \(H^2(\Sigma_g,\mathbb R)\cong\mathbb R\) is one-dimensional, so there is only
one integer magnetic flux \(n\) and one \(\theta\)-angle even when \(g\ge2\). The
higher-genus novelty is entirely in the \(2g\)-dimensional \(H^1\)-holonomy sector and in
the genus dependence of the nonzero-mode determinant (Theorem C), not in an enlarged
flux lattice.

---

## 4. Conformal and Weyl laws on genus \(g\)

### 4.1 The zeta value at zero

Let \(\Delta_h\) be the nonnegative scalar Laplacian on \((\Sigma_g,h)\). The
Minakshisundaram--Pleijel/heat-kernel expansion gives
\[
\operatorname{Tr}e^{-t\Delta_h}
 =\frac{A_h}{4\pi t}
  +\frac{1}{4\pi}\int_{\Sigma_g}\frac{R_h}{6}\,dA_h+O(t)
 =:\frac{A_h}{4\pi t}+a_2+O(t).
\tag{4.1}
\]
Because \(\dim\ker\Delta_h=1\) (constant functions), the standard Mellin continuation
yields
\[
\zeta_{\Delta_h}(0)=a_2-1
 =\frac{1}{24\pi}\int_{\Sigma_g}R_h\,dA_h-1
 =\frac{\chi(\Sigma_g)}6-1
 =-\frac{g+2}{3},
\tag{4.2}
\]
using Gauss--Bonnet \(\int_{\Sigma_g}R_h\,dA_h=4\pi\chi(\Sigma_g)\) and
\(\chi(\Sigma_g)=2-2g\). In particular,
\[
g=0:\ \zeta_{\Delta}(0)=-\frac23,\qquad
g=1:\ \zeta_{\Delta}(0)=-1,\qquad
g=2:\ \zeta_{\Delta}(0)=-\frac43.
\tag{4.3}
\]

### Theorem C (genus-dependent constant-Weyl law)

If \(h\mapsto c\,h\) with \(c>0\), then \(\Delta_{c h}=c^{-1}\Delta_h\) as differential
operators on scalar functions, so \(\zeta_{\Delta_{ch}}(s)=c^{s}\zeta_{\Delta_h}(s)\)
and
\[
\log\det{}'_\zeta\Delta_{c h}
 =-\zeta'_{\Delta_{c h}}(0)
 =-\zeta'_{\Delta_h}(0)-\log c\,\zeta_{\Delta_h}(0)
 =\log\det{}'_\zeta\Delta_h+\frac{g+2}{3}\log c.
\tag{4.4}
\]
Thus \(\det'_\zeta\Delta_{ch}=c^{(g+2)/3}\det'_\zeta\Delta_h\). Using (2.16), with
\(C_g\) independent of scale, yields the constant-Weyl law
\[
Z_{g,\sigma}^{\mathrm{osc}}(c h)
 =c^{(1-\sigma)(g+2)/6}Z_{g,\sigma}^{\mathrm{osc}}(h).
\tag{4.5}
\]
This proves Theorem C. ∎

### 4.2 Polyakov conformal formula and its fractional consequence

We recall/derive the classical Polyakov determinant formula. The first conformal
variation of the zeta determinant of the scalar Laplacian on a closed surface is
\[
\left.\frac{d}{dt}\right|_{t=0}
 \log\det{}'_\zeta\Delta_{e^{2t\omega}h}
 =\int_{\Sigma_g}
  \left(-\frac{K_h}{6\pi}+\frac{2}{A_h}\right)\omega\,dA_h .
\tag{4.6}
\]
Indeed, the local trace anomaly of a real scalar field in two dimensions is
\(-K/(6\pi)=-R/(12\pi)\) for \(\log\det\), and omitting the constant zero mode adds the
volume normalization \(2/A_h\), so that for constant \(\omega=c\) one obtains
\(2(g+2)c/3\), in agreement with (4.4) for \(e^{2c}h\).

Now put \(h_t=e^{2t\omega}h\), \(A_t=\operatorname{Area}_{h_t}\), and recall the
two-dimensional conformal curvature identity (for \(\Delta_h\ge0\))
\[
K_{e^{2u}h}=e^{-2u}\bigl(K_h+\Delta_h u\bigr).
\tag{4.7}
\]
Hence \(K_{h_t}dA_{h_t}=(K_h+t\Delta_h\omega)dA_h\), and \(A_t'=\;2\int\omega e^{2t\omega}dA_h\).
Applying (4.6) along the path \(t\mapsto e^{2t\omega}h\) and integrating in \(t\) gives
\[
\begin{aligned}
\log\frac{\det{}'_\zeta\Delta_{e^{2\omega}h}}{\det{}'_\zeta\Delta_h}
&=\int_0^1\left[
  -\frac{1}{6\pi}\int_{\Sigma_g}(K_h+t\Delta_h\omega)\omega\,dA_h
  +\frac{2}{A_t}\int_{\Sigma_g}\omega e^{2t\omega}\,dA_h
 \right]dt\\
&=-\frac{1}{6\pi}\int K_h\omega\,dA_h
  -\frac{1}{12\pi}\int\omega\Delta_h\omega\,dA_h
  +\int_0^1\frac{A_t'}{A_t}\,dt\\
&=-\frac{1}{12\pi}\int|\nabla_h\omega|_h^2\,dA_h
  -\frac{1}{6\pi}\int K_h\omega\,dA_h
  +\log\frac{A_{e^{2\omega}h}}{A_h},
\end{aligned}
\tag{4.8}
\]
where \(\int\omega\Delta_h\omega\,dA_h=\int|\nabla_h\omega|^2\,dA_h\) and the last
integral is \(\log(A_{e^{2\omega}h}/A_h)\). This is the classical Polyakov formula.

Combining (4.8) with \(Z_{g,\sigma}^{\mathrm{osc}}\propto
(\det'_\zeta\Delta_h)^{(1-\sigma)/2}\) gives (0.14)--(0.15). Equation (0.16) follows
by taking the first variation of (0.14) at \(\omega=0\).

### Theorem D (nonconstant Polyakov conformal law)

For every \(g\ge0\), every metric \(h\) on \(\Sigma_g\), every \(\sigma>0\), and every
smooth \(\omega\),
\[
\log\frac{Z_{g,\sigma}^{\mathrm{osc}}(e^{2\omega}h)}
         {Z_{g,\sigma}^{\mathrm{osc}}(h)}
 =\frac{1-\sigma}{2}\left[
 -\frac{1}{12\pi}\int|\nabla_h\omega|^2\,dA_h
 -\frac{1}{6\pi}\int K_h\omega\,dA_h
 +\log\frac{A_{e^{2\omega}h}}{A_h}
 \right].
\tag{4.9}
\]
The local density is (0.16). In particular, at constant \(\omega=c\),
\[
Z_{g,\sigma}^{\mathrm{osc}}(e^{2c}h)
 =e^{(1-\sigma)(g+2)c/3}Z_{g,\sigma}^{\mathrm{osc}}(h),
\tag{4.10}
\]
equivalent to (4.5). At \(\sigma=1\), \(Z_{g,1}^{\mathrm{osc}}\equiv1\) and the full
flux theta partition (3.6) changes under conformal rescaling only through
\(A_{e^{2\omega}h}\); it is therefore conformally invariant at fixed area on every
genus. ∎

**Remark 4.1 (sharp failure of naive genus-independent factorization).** From (4.5),
the genus-dependent Weyl exponent is \(p_g=(1-\sigma)(g+2)/6\). The archived genus-one
torus value is \(p_1=(1-\sigma)/2\), and the sphere value is \(p_0=(1-\sigma)/3\).
Their difference is
\[
p_g-p_1=\frac{(1-\sigma)(g-1)}6,
\tag{4.11}
\]
which vanishes only when \(\sigma=1\) (where the nonzero-mode partition is trivial) or
\(g=1\). Hence there is no single genus-independent exponent extending the torus
formula to all closed surfaces. This is the precise topological obstruction to naive
factorization beyond genus one.

---

## 5. Reductions and comparison with archived cases

### 5.1 Genus zero

For \(g=0\), (2.16) and (4.8) reduce to
\[
Z_{0,\sigma}^{\mathrm{osc}}(h)
 =\bigl(\det{}'_\zeta\Delta_h\bigr)^{(1-\sigma)/2},
\tag{5.1}
\]
and the constant metric scaling exponent is \((1-\sigma)/3\). For the round sphere of
area \(4\pi R^2\) this is exactly the archived \(R^{2(1-\sigma)/3}\) law, and the flux
weights at \(\sigma=1\) are \(\exp[-\pi n^2/(2R^2)]\), matching the archived \(S^2\)
result. The present report does not re-prove those archived determinant constants; it
recovers them as the \(g=0\) specialization. The only new \(g=0\) statement here is the
general nonconstant conformal formula (4.9) for the spectral (not BGW) fractional
Maxwell operator.

### 5.2 Genus one

For \(g=1\), the period matrix is a single \(\tau=X+iY\in\mathbb H\), and Lemma 3 gives
\[
\det Q_1(\tau)=1,\qquad \text{holonomy }L^2\text{-volume}=(2\pi)^2,
\tag{5.2}
\]
independent of \(\tau\). The nonzero-mode partition is
\[
Z_{1,\sigma}^{\mathrm{osc}}(h_\tau)
 =\bigl(\det{}'_\zeta\Delta_{h_\tau}\bigr)^{(1-\sigma)/2}.
\tag{5.3}
\]
For a flat torus metric \(g_{\tau,A}\) of area \(A\), the archived Kronecker-limit
determinant \(\det'_\zeta\Delta=A\,Y\,|\eta(\tau)|^4\) gives
\[
Z_{1,\sigma}^{\mathrm{osc}}(g_{\tau,A})
 =\bigl(A\,Y\,|\eta(\tau)|^4\bigr)^{(1-\sigma)/2},
\qquad
Z_{1,\sigma}^{\mathrm{osc}}(c\,g_{\tau,A})
 =c^{(1-\sigma)/2}Z_{1,\sigma}^{\mathrm{osc}}(g_{\tau,A}),
\tag{5.4}
\]
which is the archived torus law. The new general result adds nontrivial flux sectors
through (3.3)--(3.6) and the higher-genus extension.

### 5.3 Higher genus \(g\ge2\)

The determinant \(\det'_\zeta\Delta_h\) is a genuine spectral invariant depending on the
conformal structure and metric, but (2.16) expresses the complete fractional gauge
partition in terms of it, (4.9) gives the exact change under every conformal factor in
the same conformal class, and (4.5)/(4.3) gives exact universal scaling and zeta values.
No closed elementary formula for \(\det'_\zeta\Delta_h\) on an arbitrary genus-\(g\)
Riemann surface is claimed or needed.

---

## 6. What is proved, what is imported, and what is not claimed

**New results proved here.**

1. General-genus BRST/Hodge factorization of the spectral fractional Maxwell partition
   with the \(2g\)-dimensional harmonic holonomy sector (Lemmas 1, 2; Theorem A).
2. Exact period-coordinate Gram matrix \(Q_g(\tau)\) for harmonic \(1\)-forms and the
   determinant identity \(\det Q_g(\tau)=1\), yielding the universal \(L^2\) holonomy
   volume \((2\pi)^{2g}\) (Lemma 3).
3. General-genus harmonic-curvature norm and regulated flux action (Lemma 4), and the
   sharp flux-sector trichotomy/theta-vacuum for every genus (Theorem B).
4. Heat-kernel evaluation \(\zeta_{\Delta_h}(0)=-(g+2)/3\), genus-dependent constant-Weyl
   exponent \((1-\sigma)(g+2)/6\), and the sharp failure of a genus-independent torus
   exponent away from \(g=1,\sigma=1\) (Theorem C and Remark 4.1).
5. Exact nonconstant Polyakov conformal variation and local anomaly density for the
   spectral fractional Maxwell partition on every genus (Theorem D, including (4.6)--(4.9)).
6. Deterministic symbolic/numerical verification in `verify.py`.

**Imported/archived (not new).** The spectral fractional Maxwell action and its
flat-torus BRST convention; the genus-zero/g=1 special determinant constants used for
comparison; Hodge decomposition; the topology of \(U(1)\) bundles and period matrices;
Riemann bilinear relations; heat-kernel coefficients; Gauss--Bonnet; the
Polyakov/OOPS first-variation formula for \(\det'_\zeta\Delta\). All are listed in
`sources.md`.

**Not claimed.**

- No claim of literature priority or of a complete classification of all possible
  curved completions (notably, no BGW-type completion on higher genus is constructed
  here).
- No claim about non-Abelian, interacting, or charged-matter fractional gauge theories.
- No claim about nonconstant conformal factors changing the complex structure
  (Teichmüller/Beltrami deformations); the Polyakov law (4.9) is for conformal
  rescalings within one conformal class.
- No claim that the genus-\(g\) scalar determinant has an elementary closed form for
  \(g\ge2\); only its exact appearances in the partition, its zeta value at zero, its
  constant-Weyl scaling, and its relative Polyakov variation are proved.
- No Lorentzian, unitarity, or reflection-positivity statement.

---

## 7. Deterministic verification (`verify.py`)

`verify.py` uses `mpmath` at fixed precision, `sympy` for symbolic identities, and fixed
deterministic numerical matrices/finite sums. It checks:

1. the Gauss--Bonnet/heat-kernel formula
   \(\zeta_{\Delta_h}(0)=\chi/6-1=-(g+2)/3\) for \(g=0,\ldots,5\);
2. symbolic cancellation of the BRST per-mode exponents
   \(\lambda^{-\sigma/2}\lambda^{-1/2}\lambda=\lambda^{(1-\sigma)/2}\);
3. the flux norm \(4\pi^2n^2/A\), the regulated action
   \(2\pi^2n^2A^{-1}\varepsilon^{\sigma-1}\), its three limits, and the archived
   \(S^2\) specialization;
4. absolute convergence/truncation of the \(\sigma=1\) theta sum;
5. symbolic \(\det Q_2(\tau)=1\) and numerical positive definiteness and determinant
   \(1\) for explicit period matrices of genera \(1,2,3,4\);
6. the genus-one direct flat-torus Gram matrix comparison;
7. the constant-Weyl exponent from the Polyakov formula for several genera and
   \(\sigma\), including the \(g=0,1\) archived reductions and the nonzero difference
   \((1-\sigma)(g-1)/6\);
8. the first-variation/local-density formula and its integral for a round sphere;
9. the Symanzik/Polyakov cocycle consistency of (4.9) on a two-dimensional volume/length
   check and the scale limit.

The saved output is in `verify_output.txt` and ends with `ALL CHECKS PASSED`.
