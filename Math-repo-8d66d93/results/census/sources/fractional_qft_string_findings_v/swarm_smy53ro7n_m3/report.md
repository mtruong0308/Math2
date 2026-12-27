# Second shape variation of the zeta-regularized Steklov determinant on a planar annulus

**Swarm `smy53ro7n`, member `m3` (direction `d5`, target Q8).**

## 0. Summary of results

Let \(\Omega\subset\mathbb C\) be a bounded doubly connected domain with \(C^\infty\) boundary and the Euclidean metric. Let \(\Lambda_\Omega\) be its Steklov (Dirichlet-to-Neumann) operator, acting on functions on \(\partial\Omega\), and let \(h(\Omega)>0\) be the conformal modulus of \(\Omega\), i.e. the unique \(h>0\) such that \(\Omega\) is conformally equivalent to the round annulus \(A_h=\{1<|w|<e^h\}\). Write \(L(\partial\Omega)\) for the total Euclidean length of \(\partial\Omega\), and \(\det'_\zeta\) for the zeta-regularized determinant with the one-dimensional constant kernel removed.

The first result is a direct consequence of two imported inputs (the conformal invariance of Guillarmou–Guillopé and the archived round-annulus determinant): for every smooth doubly connected planar domain,
\[
  \det{}'_\zeta\Lambda_\Omega
   \;=\;\frac{2\pi\,L(\partial\Omega)}{h(\Omega)},
  \qquad
  \det{}'_\zeta(\Lambda_\Omega^\gamma)
   \;=\;\left(\frac{2\pi\,L(\partial\Omega)}{h(\Omega)}\right)^\gamma
   \quad(\gamma>0).
  \tag{0.1}
\]
The new content of this report is the exact second shape variation of (0.1) around a round annulus.

Let \(0<a<b\), put \(h=\log(b/a)\), and let \(f\in C^\infty(\mathbb S^1;\mathbb R)\) have Fourier expansion
\[
  f(\theta)=\sum_{n\in\mathbb Z} f_n e^{in\theta},
  \qquad f_{-n}=\overline{f_n}.
\]
For sufficiently small \(|\varepsilon|\), set
\[
  \Omega_\varepsilon
  :=\{(r,\theta):\ a<r<b+\varepsilon f(\theta)\}.
\]
Let \(L(\varepsilon):=L(\partial\Omega_\varepsilon)\) and let \(h(\varepsilon):=h(\Omega_\varepsilon)\).

**Theorem (second shape variation).** For every \(\gamma>0\),
\[
  \begin{aligned}
  h(\varepsilon)
   &=h+\frac{\varepsilon f_0}{b}
     -\frac{\varepsilon^2}{b^2}\Bigg[
        \frac{f_0^2}{2}
        +\sum_{n\ne0}\left(|n|\coth(|n|h)+\frac12\right)|f_n|^2
      \Bigg]
     +O(\varepsilon^3),
  \\[1ex]
  \log\det{}'_\zeta\!\left(\Lambda_{\Omega_\varepsilon}^{\gamma}\right)
   &-\log\det{}'_\zeta\!\left(\Lambda_{\Omega_0}^{\gamma}\right)
   =\gamma\Bigg\{
      \varepsilon f_0\left(\frac{1}{a+b}-\frac{1}{b h}\right)
   \\
   &\hspace{2.5cm}
     +\varepsilon^2\Bigg[
       -\frac{f_0^2}{2(a+b)^2}
       +\frac{f_0^2}{2b^2}\left(\frac1h+\frac1{h^2}\right)
   \\
   &\hspace{4.5cm}
       +\sum_{n\ne0}\left(
          \frac{n^2}{2b(a+b)}
          +\frac{|n|\coth(|n|h)+\frac12}{h b^2}
        \right)|f_n|^2
     \Bigg]\Bigg\}
     +O(\varepsilon^3).
  \end{aligned}
  \tag{0.2}
\]
The sums converge absolutely because \(f\in C^\infty(\mathbb S^1)\). In terms of the real Fourier coefficients
\(f(\theta)=c+\sum_{n\ge1}(A_n\cos n\theta+B_n\sin n\theta)\), one has \(f_0=c\), \(f_{\pm n}=(A_n\mp iB_n)/2\), and
\(\sum_{n\ne0}|f_n|^2=\sum_{n\ge1}(A_n^2+B_n^2)/2\), with the corresponding sums weighted by \(n^2\) or \(\coth(|n|h)\).

Two corollaries are immediate.

1. **Strict local minimum for mean-zero deformations.** If \(f_0=0\), then
   \[
     \log\frac{\det{}'_\zeta(\Lambda_{\Omega_\varepsilon}^{\gamma})}
                    {\det{}'_\zeta(\Lambda_{\Omega_0}^{\gamma})}
     =\gamma\,\varepsilon^2
       \sum_{n\ne0}
       \left[
         \frac{n^2}{2b(a+b)}
         +\frac{|n|\coth(|n|h)+\frac12}{h b^2}
       \right]|f_n|^2
       +O(\varepsilon^3)>0
   \tag{0.3}
   \]
   for all sufficiently small \(\varepsilon\ne0\) with \(f\not\equiv0\). Every coefficient is strictly positive, so the round annulus is a strict local minimum of \(\det'_\zeta\Lambda^\gamma\) in this mean-zero, fixed-inner-circle family.

2. **Simply connected disk corollary.** If \(\Omega\subset\mathbb C\) is bounded, simply connected and has \(C^\infty\) boundary, then \(\det'_\zeta\Lambda_\Omega=L(\partial\Omega)\) and
   \(\det'_\zeta(\Lambda_\Omega^\gamma)=L(\partial\Omega)^\gamma\). In particular, for
   \(D_\varepsilon=\{r<1+\varepsilon f(\theta)\}\) with \(\int_0^{2\pi}f\,d\theta=0\),
   \[
     \log\det{}'_\zeta(\Lambda_{D_\varepsilon}^{\gamma})
      -\log\det{}'_\zeta(\Lambda_{D_0}^{\gamma})
      =\gamma\,\frac{\varepsilon^2}{2}
        \sum_{n\ne0}n^2|f_n|^2+O(\varepsilon^3).
   \tag{0.4}
   \]

The proof is given in §§2–5. All imported facts are separated in §1 and listed in `sources.md`.

---

## 1. Definitions and imported inputs

### 1.1. Steklov operator, zeta determinant, fractional powers

For a compact Riemannian surface \(M\) with smooth boundary and \(g\) Euclidean or conformal, the Dirichlet-to-Neumann operator \(\Lambda=\Lambda_g\) is defined as follows: for \(f\in C^\infty(\partial M)\), let \(u\) solve
\[
  \Delta_g u=0\quad\text{in }M,\qquad u|_{\partial M}=f,
\]
and set \(\Lambda f:=\partial_\nu u|_{\partial M}\), where \(\nu\) is the outward unit normal. By Green's identity,
\[
  \int_{\partial M}f\,\Lambda f\,ds
  =\int_M |\nabla u|^2\,dV\ge0,
\]
so \(\Lambda\) is self-adjoint and nonnegative on \(L^2(\partial M,ds)\), and \(\ker\Lambda=\mathbb R\) (constants). It is an elliptic pseudodifferential operator of order \(1\) with positive principal symbol.

For \(\gamma>0\), \(\Lambda^\gamma\) is defined by the spectral theorem, and the zeta functions
\[
  \zeta_\Lambda(s)=\operatorname{Tr}'(\Lambda^{-s}),\qquad
  \zeta_{\Lambda^\gamma}(s)=\operatorname{Tr}'(\Lambda^{-\gamma s})
  =\zeta_\Lambda(\gamma s)
\]
continue meromorphically to \(s=0\) with no pole there. With
\(\det'_\zeta A:=\exp(-\zeta_A'(0))\), one has
\[
  \det{}'_\zeta(\Lambda^\gamma)
  =\exp\!\bigl(-\gamma\zeta_\Lambda'(0)\bigr)
  =\bigl(\det{}'_\zeta\Lambda\bigr)^\gamma.
  \tag{1.1}
\]

### 1.2. Conformal modulus of a doubly connected planar domain

By the uniformization theorem for doubly connected domains, a bounded smooth doubly connected domain \(\Omega\subset\mathbb C\) is conformally equivalent to a unique round annulus \(A_{1,e^h}=\{1<|w|<e^h\}\), \(h>0\). The number \(h=h(\Omega)\) is its conformal modulus. Equivalently, \(A_{a,b}\) has \(h=\log(b/a)\).

### 1.3. Imported inputs (not re-proved here)

**(I1) Guillarmou–Guillopé conformal invariance.** For every compact orientable Riemannian surface \((M,g)\) with smooth boundary,
\[
  \frac{\det{}'_\zeta\Lambda_g}{L_g(\partial M)}
\]
depends only on the conformal class of \(g\). This is Theorem 1.1 of C. Guillarmou and L. Guillopé, *The determinant of the Dirichlet-to-Neumann map for surfaces with boundary*, Int. Math. Res. Not. IMRN 2007, no. 22, Art. ID rnm099, arXiv:math/0701727 (also quoted as an imported theorem in the archived report `results/fractional_qft_string_findings_iv/swarm_smy52f1ow_m5/report.md`, §7).

**(I2) Archived round-annulus determinant.** For the round annulus \(A_{a,b}=\{a<|z|<b\}\) with its Euclidean metric,
\[
  \det{}'_\zeta\Lambda_{A_{a,b}}
  =\frac{4\pi^2(a+b)}{\log(b/a)}.
  \tag{1.2}
\]
This is Proposition 5 of the archived accepted report `results/fractional_qft_string_findings_iv/swarm_smy52f1ow_m5/report.md`; it is used here as an imported input and is not re-proved.

**(I3) Standard analytic facts.** We use: the unique solvability and smooth dependence of the Dirichlet problem for the Laplacian on a smooth annulus under a smooth boundary perturbation (after pullback to a fixed annulus); the divergence theorem; Fourier expansion and Parseval's identity on \(\mathbb S^1\); and the radial harmonic solutions in (3.5) below. These are elementary elliptic PDE and Fourier facts.

---

## 2. Exact determinant on any smooth doubly connected planar domain

**Proposition 2.1.** Let \(\Omega\subset\mathbb C\) be bounded, doubly connected, with \(C^\infty\) boundary and Euclidean metric. Let \(h(\Omega)\) be its conformal modulus and \(L(\partial\Omega)\) its boundary length. Then for every \(\gamma>0\),
\[
  \det{}'_\zeta(\Lambda_\Omega^\gamma)
  =\left(\frac{2\pi\,L(\partial\Omega)}{h(\Omega)}\right)^\gamma.
  \tag{2.1}
\]

**Proof.** Let \(\phi:\Omega\to A_h\), \(h=h(\Omega)\), be a conformal map. The pullback metric \(g':=\phi^*g_{\mathrm{Euc}}\) on \(A_h\) is conformal to the Euclidean metric \(g_{\mathrm{Euc}}\) on \(A_h\). By (I1),
\[
  \frac{\det{}'_\zeta\Lambda_\Omega}{L_{\mathrm{Euc}}(\partial\Omega)}
  =\frac{\det{}'_\zeta\Lambda_{A_h,g_{\mathrm{Euc}}}}
         {L_{g_{\mathrm{Euc}}}(\partial A_h)}.
\]
For \(A_h=A_{1,e^h}\), formula (I2) gives
\[
  \det{}'_\zeta\Lambda_{A_{1,e^h}}
  =\frac{4\pi^2(1+e^h)}{h},
  \qquad
  L(\partial A_{1,e^h})=2\pi(1+e^h),
\]
so the quotient is \(2\pi/h\). Hence
\(\det{}'_\zeta\Lambda_\Omega=2\pi L(\partial\Omega)/h(\Omega)\).
Raising to the power \(\gamma\) and using (1.1) yields (2.1). \(\square\)

**Remark 2.2.** For the round annulus \(A_{a,b}\), \(h=\log(b/a)\) and \(L=2\pi(a+b)\), so (2.1) recovers (1.2). Formula (2.1) makes explicit that, among planar doubly connected domains, the zeta determinant is controlled exactly by two geometric quantities: total boundary length and conformal modulus. This is the starting point for the shape expansion below.

---

## 3. Boundary length and modulus expansions

Fix \(0<a<b\), put \(h=\log(b/a)\), and let \(f\in C^\infty(\mathbb S^1;\mathbb R)\) with Fourier coefficients \(f_n\) as in §0. For \(|\varepsilon|\) so small that \(b+\varepsilon f(\theta)>a\) for all \(\theta\), let
\[
  \Omega_\varepsilon=\{(r,\theta): a<r<R_\varepsilon(\theta)\},
  \qquad R_\varepsilon(\theta):=b+\varepsilon f(\theta).
\]
The domain \(\Omega_\varepsilon\) is a smooth doubly connected planar domain, and its conformal modulus \(h(\varepsilon)\) is well-defined. We compute \(L(\varepsilon)\) and \(h(\varepsilon)\) to second order in \(\varepsilon\).

### 3.1. Perimeter expansion

The boundary is the union of the fixed inner circle \(r=a\) and the outer curve \(r=R_\varepsilon(\theta)\). Therefore
\[
  L(\varepsilon)
   =2\pi a+\int_0^{2\pi}
      \sqrt{R_\varepsilon(\theta)^2+R_\varepsilon'(\theta)^2}\,d\theta,
   \qquad R_\varepsilon'(\theta)=\varepsilon f'(\theta).
\]
Since \(R_\varepsilon>0\),
\[
  \sqrt{R_\varepsilon^2+\varepsilon^2(f')^2}
   =R_\varepsilon+\frac{\varepsilon^2(f')^2}{2R_\varepsilon}
     +O(\varepsilon^4)
   =b+\varepsilon f+\frac{\varepsilon^2(f')^2}{2b}+O(\varepsilon^3),
\]
where the \(O(\varepsilon^3)\) is uniform in \(\theta\) (and differentiable in \(\varepsilon\)). Integrating,
\[
  \int_0^{2\pi} f\,d\theta=2\pi f_0,
  \qquad
  \int_0^{2\pi}(f')^2\,d\theta
    =2\pi\sum_{n\in\mathbb Z}n^2|f_n|^2,
\]
we obtain
\[
  L(\varepsilon)
   =2\pi(a+b)+2\pi\varepsilon f_0
    +\frac{\pi\varepsilon^2}{b}\sum_{n\ne0}n^2|f_n|^2
    +O(\varepsilon^3).
  \tag{3.1}
\]
Absolute convergence of the sum follows from \(f\in C^\infty\).

### 3.2. Modulus as capacity: \(h(\varepsilon)=2\pi/E(\varepsilon)\)

Let \(u_\varepsilon\) be the harmonic function in \(\Omega_\varepsilon\) satisfying
\[
  \Delta u_\varepsilon=0\quad\text{in }\Omega_\varepsilon,
  \qquad
  u_\varepsilon=0\quad\text{on }r=a,
  \qquad
  u_\varepsilon=1\quad\text{on }r=R_\varepsilon(\theta),
\]
and let
\[
  E(\varepsilon):=\int_{\Omega_\varepsilon}|\nabla u_\varepsilon|^2\,dA.
\]
Under a conformal map from \(\Omega_\varepsilon\) to a round annulus \(A_{\rho,1}\) of modulus \(h(\varepsilon)=\log(1/\rho)\), the Dirichlet energy is invariant in two dimensions, and the boundary values \(0,1\) are preserved. On the round annulus, the harmonic function with these boundary values is \(\log(r/\rho)/h(\varepsilon)\), whose energy is
\[
  \int_\rho^1\int_0^{2\pi}
    \left|\nabla\frac{\log(r/\rho)}{h(\varepsilon)}\right|^2
    r\,d\theta\,dr
  =\int_0^{2\pi}\int_\rho^1
    \frac{1}{h(\varepsilon)^2 r^2}\,r\,dr\,d\theta
  =\frac{2\pi}{h(\varepsilon)}.
\]
Therefore
\[
  h(\varepsilon)=\frac{2\pi}{E(\varepsilon)}.
  \tag{3.2}
\]
By the divergence theorem and the boundary values of \(u_\varepsilon\),
\[
  E(\varepsilon)
   =\int_{\partial\Omega_\varepsilon}u_\varepsilon\,\partial_\nu u_\varepsilon\,ds
   =\int_{r=R_\varepsilon(\theta)}\partial_\nu u_\varepsilon\,ds,
  \tag{3.3}
\]
where \(\nu\) is the outward normal and the inner boundary contributes zero.

### 3.3. Perturbation of the harmonic function and flux expansion

For the expansion below we use standard domain-perturbation calculus. Pull \(u_\varepsilon\) back to the fixed annulus \(a\le r\le b\) via the diffeomorphism \((s,\theta)\mapsto(a+s(R_\varepsilon(\theta)-a),\theta)\). The pulled-back Laplacian is uniformly elliptic with \(C^\infty\) coefficients depending smoothly on \(\varepsilon\), so by elliptic regularity the pulled-back solution has a \(C^2\) Taylor expansion in \(\varepsilon\) up to the boundary. Translating the Eulerian coefficients back at \(\varepsilon=0\) gives harmonic functions \(u_1,u_2\) on the reference annulus \(a\le r\le b\), so we may expand
\[
  u_\varepsilon=u_0+\varepsilon u_1+\varepsilon^2 u_2+O(\varepsilon^3)
\]
in \(C^2\) up to the boundary, with \(u_j(a,\theta)=0\). The Taylor expansion of the outer boundary condition \(u_\varepsilon(R_\varepsilon(\theta),\theta)=1\), using \(R_\varepsilon=b+\varepsilon f\), gives
\[
  u_0(b)=1,\qquad
  u_1(b,\theta)=-f(\theta)u_{0,r}(b),\qquad
  u_2(b,\theta)=-f(\theta)u_{1,r}(b)-\frac{f(\theta)^2}{2}u_{0,rr}(b).
  \tag{3.4}
\]
Here
\[
  u_0(r)=\frac{\log(r/a)}{h},
  \qquad
  u_0'(b)=\frac{1}{hb},
  \qquad
  u_0''(b)=-\frac{1}{hb^2},
  \qquad
  u_0'''(b)=\frac{2}{hb^3}.
  \tag{3.5}
\]

We now expand the flux integral (3.3). On the outer curve \(r=R(\theta)=R_\varepsilon(\theta)\), \(ds=\sqrt{R^2+R'^2}\,d\theta\). Since \(u_\varepsilon(R(\theta),\theta)=1\), differentiation with respect to \(\theta\) gives \(u_\theta=-R'u_r\) along the curve. Hence
\[
  \partial_\nu u_\varepsilon\,ds
   =\frac{R^2+R'^2}{R}\,u_{\varepsilon,r}(R(\theta),\theta)\,d\theta.
  \tag{3.6}
\]
Write \(R=b+\varepsilon f\), \(R'=\varepsilon f'\). Then
\[
  \frac{R^2+R'^2}{R}
   =b+\varepsilon f+\frac{\varepsilon^2(f')^2}{b}+O(\varepsilon^3),
\]
and
\[
  u_{\varepsilon,r}(R(\theta),\theta)
   =u_0'(b)
    +\varepsilon\bigl(f u_0''(b)+u_{1,r}(b,\theta)\bigr)
    +\varepsilon^2\left(
       \frac{f^2}{2}u_0'''(b)+f u_{1,rr}(b,\theta)+u_{2,r}(b,\theta)
     \right)
    +O(\varepsilon^3).
\]
Substitute these into (3.6).

* At order \(0\), the integral is \(2\pi b u_0'(b)=2\pi/h=E(0)\).

* At order \(\varepsilon\), the integrand is
  \(b(fu_0''+u_{1,r})+fu_0'=b u_{1,r}\), because \(b u_0''=-u_0'\). Thus
  \[
    E_1:=\int_0^{2\pi}b\,u_{1,r}(b,\theta)\,d\theta.
    \tag{3.7}
  \]

* At order \(\varepsilon^2\), the integrand is
  \[
    b\left(\frac{f^2}{2}u_0'''+f u_{1,rr}+u_{2,r}\right)
    +f\bigl(fu_0''+u_{1,r}\bigr)
    +\frac{(f')^2}{b}u_0'.
  \]
  The pure \(u_0\) terms cancel:
  \(b(f^2/2)u_0'''=f^2/(hb^2)\), \(f^2u_0''=-f^2/(hb^2)\), and
  \((f')^2u_0'/b=(f')^2/(hb^2)\). Using the polar Laplacian identity
  \[
    u_{1,rr}+\frac1b u_{1,r}+\frac{1}{b^2}u_{1,\theta\theta}=0
  \]
  at \(r=b\), we have \(b f u_{1,rr}+f u_{1,r}=-(f/b)u_{1,\theta\theta}\). Since
  \(u_1(b,\theta)=-f(\theta)/(hb)\) by (3.4)–(3.5), we get
  \(u_{1,\theta\theta}(b)=-f''/(hb)\), so
  \(-(f/b)u_{1,\theta\theta}=ff''/(hb^2)\). Integrating over \(\theta\),
  \(\int ff''\,d\theta=-\int(f')^2\,d\theta\), which cancels the remaining
  \((f')^2/(hb^2)\) term. Therefore
  \[
    E_2:=\int_0^{2\pi} b\,u_{2,r}(b,\theta)\,d\theta.
    \tag{3.8}
  \]
  Consequently,
  \[
    E(\varepsilon)=\frac{2\pi}{h}+\varepsilon E_1+\varepsilon^2 E_2+O(\varepsilon^3).
    \tag{3.9}
  \]

### 3.4. Evaluation of \(E_1\) and \(E_2\)

We need the radial derivative at \(r=b\) of a harmonic function \(w\) on \(a<r<b\) with \(w(a,\theta)=0\) and \(w(b,\theta)=g(\theta)=\sum g_n e^{in\theta}\). Separating variables gives
\[
  w(r,\theta)
   =g_0\frac{\log(r/a)}{h}
    +\sum_{n\ne0}g_n\,
      \frac{\sinh\bigl(|n|\log(r/a)\bigr)}{\sinh(|n|h)}e^{in\theta}.
\]
Its radial derivative at \(r=b\) has Fourier coefficients
\[
  w_{,r}(b)_n=\frac{\kappa_n}{b}g_n,
  \qquad
  \kappa_0:=\frac1h,\qquad
  \kappa_n:=|n|\coth(|n|h)\quad(n\ne0).
  \tag{3.10}
\]

For \(u_1\), the boundary data from (3.4)–(3.5) is
\(g^{(1)}(\theta)=-f(\theta)/(hb)\), so \(g^{(1)}_n=-f_n/(hb)\). Hence, by (3.10),
\[
  (u_{1,r}(b))_n=-\frac{\kappa_n}{h b^2}f_n
  \qquad(n\in\mathbb Z).
  \tag{3.11}
\]
In particular, the zero mode gives
\[
  E_1=\int_0^{2\pi}b\,u_{1,r}(b,\theta)\,d\theta
     =2\pi b\,(u_{1,r}(b))_0
     =-\frac{2\pi f_0}{h^2 b}.
  \tag{3.12}
\]

For \(u_2\), (3.4)–(3.5) gives the boundary value
\[
  g^{(2)}(\theta)=u_2(b,\theta)
   =-f(\theta)u_{1,r}(b,\theta)+\frac{f(\theta)^2}{2hb^2}.
\]
Let \(g^{(2)}_0\) be its mean. By Parseval, \(\langle f^2\rangle=\sum_{n\in\mathbb Z}|f_n|^2\) and
\[
  \bigl\langle -f\,u_{1,r}(b)\bigr\rangle
  =-\sum_{n\in\mathbb Z}\overline{f_n}\,(u_{1,r}(b))_n
  =\sum_{n\in\mathbb Z}\frac{\kappa_n}{h b^2}|f_n|^2.
\]
Together with the second term,
\[
  g^{(2)}_0
   =\frac{1}{h b^2}\sum_{n\in\mathbb Z}
       \left(\kappa_n+\frac12\right)|f_n|^2.
  \tag{3.13}
\]
The zero Fourier mode of \(u_2\) is \(g^{(2)}_0\log(r/a)/h\), whose derivative at \(b\) is \(g^{(2)}_0/(hb)\); all nonzero modes integrate to zero. Therefore
\[
  E_2=\int_0^{2\pi}b\,u_{2,r}(b,\theta)\,d\theta
     =\frac{2\pi}{h}\,g^{(2)}_0
     =\frac{2\pi}{h^2b^2}\sum_{n\in\mathbb Z}
        \left(\kappa_n+\frac12\right)|f_n|^2,
  \tag{3.14}
\]
with \(\kappa_0=1/h\) and \(\kappa_n=|n|\coth(|n|h)\) for \(n\ne0\).

Combining (3.9), (3.12), (3.14) yields
\[
  E(\varepsilon)
   =\frac{2\pi}{h}
    -\frac{2\pi f_0}{h^2b}\,\varepsilon
    +\frac{2\pi}{h^2b^2}
      \left[
        \left(\frac1h+\frac12\right)f_0^2
        +\sum_{n\ne0}\left(\kappa_n+\frac12\right)|f_n|^2
      \right]\varepsilon^2
    +O(\varepsilon^3).
  \tag{3.15}
\]

### 3.5. Expansion of the modulus

From \(h(\varepsilon)=2\pi/E(\varepsilon)\) and (3.15),
\[
  h(\varepsilon)=h+\varepsilon\frac{f_0}{b}+\varepsilon^2 h_2+O(\varepsilon^3),
\]
where
\[
  h_2
   =\frac{h^3 E_1^2}{4\pi^2}-\frac{h^2 E_2}{2\pi}
   =-\frac1{b^2}\left[
       \frac{f_0^2}{2}
       +\sum_{n\ne0}\left(|n|\coth(|n|h)+\frac12\right)|f_n|^2
     \right].
  \tag{3.16}
\]
This proves the first assertion in (0.2). For a pure uniform shift \(f\equiv c\), it reduces to
\(\log((b+\varepsilon c)/a)=h+\varepsilon c/b-\varepsilon^2c^2/(2b^2)+O(\varepsilon^3)\), as it must.

---

## 4. Expansion of the zeta determinant

By Proposition 2.1,
\[
  \det{}'_\zeta(\Lambda_{\Omega_\varepsilon})
   =\frac{2\pi L(\varepsilon)}{h(\varepsilon)},
  \qquad
  \det{}'_\zeta(\Lambda_{\Omega_\varepsilon}^{\gamma})
   =\left(\frac{2\pi L(\varepsilon)}{h(\varepsilon)}\right)^\gamma.
\]
Write
\[
  L(\varepsilon)=L_0+\varepsilon L_1+\varepsilon^2 L_2+O(\varepsilon^3),
  \qquad
  h(\varepsilon)=h+\varepsilon h_1+\varepsilon^2 h_2+O(\varepsilon^3),
\]
where, from (3.1),
\[
  L_0=2\pi(a+b),\qquad
  L_1=2\pi f_0,\qquad
  L_2=\frac{\pi}{b}\sum_{n\ne0}n^2|f_n|^2,
\]
and, from (3.16),
\[
  h_1=\frac{f_0}{b},\qquad
  h_2=-\frac1{b^2}\left[
       \frac{f_0^2}{2}
       +\sum_{n\ne0}\left(|n|\coth(|n|h)+\frac12\right)|f_n|^2
     \right].
\]
Expanding \(\log(L(\varepsilon)/h(\varepsilon))\) to second order gives
\[
  \log\frac{L(\varepsilon)}{L_0}
   =\varepsilon\frac{L_1}{L_0}
    +\varepsilon^2\left(\frac{L_2}{L_0}-\frac{L_1^2}{2L_0^2}\right)
    +O(\varepsilon^3),
\]
\[
  \log\frac{h(\varepsilon)}{h}
   =\varepsilon\frac{h_1}{h}
    +\varepsilon^2\left(\frac{h_2}{h}-\frac{h_1^2}{2h^2}\right)
    +O(\varepsilon^3).
\]
Subtracting and substituting the coefficients above yields
\[
  \begin{aligned}
  \log\det{}'_\zeta\!\left(\Lambda_{\Omega_\varepsilon}^{\gamma}\right)
   &-\log\det{}'_\zeta\!\left(\Lambda_{\Omega_0}^{\gamma}\right)
   =\gamma\left[
     \varepsilon f_0\left(\frac{1}{a+b}-\frac{1}{bh}\right)
   \right.\\
   &\quad+\varepsilon^2\left(
     -\frac{f_0^2}{2(a+b)^2}
     +\frac{f_0^2}{2b^2}\left(\frac1h+\frac1{h^2}\right)
   \right.\\
   &\quad\left.\left.
     +\sum_{n\ne0}\left(
        \frac{n^2}{2b(a+b)}
        +\frac{|n|\coth(|n|h)+\frac12}{h b^2}
      \right)|f_n|^2
   \right)\right]+O(\varepsilon^3).
  \end{aligned}
\]
This is precisely (0.2).

If \(f_0=0\), the order-\(\varepsilon\) term vanishes and every summand at order \(\varepsilon^2\) is strictly positive. Hence (0.3) holds, proving the strict local-minimum statement. The convergence of all series follows from \(f\in C^\infty(\mathbb S^1)\), which implies \(|f_n|=O((1+|n|)^{-N})\) for every \(N\); in particular \(\sum |n|^2|f_n|^2\) and \(\sum (|n|+1)|f_n|^2\) converge.

---

## 5. Simply connected disk corollary

Let \(\Omega\) be bounded, simply connected and \(C^\infty\)-smooth in \(\mathbb C\). It is conformally equivalent to the unit disk \(\mathbb D\). By (I1),
\[
  \frac{\det{}'_\zeta\Lambda_\Omega}{L(\partial\Omega)}
  =\frac{\det{}'_\zeta\Lambda_{\mathbb D}}{L(\partial\mathbb D)}.
\]
The Steklov eigenvalues of the unit disk are \(0\) and \(n\) with multiplicity \(2\) for every \(n\ge1\). Hence
\[
  \zeta_{\mathbb D}(s)=2\zeta_R(s),
  \qquad
  \zeta_{\mathbb D}(0)=-1,
  \qquad
  \zeta_{\mathbb D}'(0)=-\log(2\pi),
\]
so \(\det{}'_\zeta\Lambda_{\mathbb D}=2\pi\). Since \(L(\partial\mathbb D)=2\pi\), the normalized determinant of the disk equals \(1\), and therefore
\[
  \det{}'_\zeta\Lambda_\Omega=L(\partial\Omega),
  \qquad
  \det{}'_\zeta(\Lambda_\Omega^\gamma)=L(\partial\Omega)^\gamma.
  \tag{5.1}
\]
For \(D_\varepsilon=\{r<1+\varepsilon f(\theta)\}\) with \(\int_0^{2\pi}f\,d\theta=0\), the perimeter expansion (3.1) with \(b=1\) and no inner boundary gives
\[
  L(\partial D_\varepsilon)=2\pi+\pi\varepsilon^2\sum_{n\ne0}n^2|f_n|^2+O(\varepsilon^3).
\]
Taking logarithms and using (5.1) yields (0.4).

---

## 6. What is proved, imported, and not claimed

**Proved here (new relative to archived reports).**
* The exact doubly connected determinant identity (2.1), as a consequence of (I1)–(I2).
* The perimeter expansion (3.1) and modulus expansion (3.16), including all constants.
* The second shape-variation formula (0.2) for \(\log\det'_\zeta(\Lambda^\gamma)\) under nonconstant boundary deformations \(r=b+\varepsilon f(\theta)\).
* The strict local-minimum statement (0.3) for mean-zero deformations.
* The simply connected determinant/determinant-shape formulas (5.1) and (0.4).

**Imported.** Guillarmou–Guillopé conformal invariance (I1); the archived round-annulus determinant (I2); elementary zeta, Fourier and elliptic PDE facts (I3).

**Not claimed.**
* No statement is made about domains of genus \(\ge1\) or higher-dimensional boundaries.
* No second variation is computed for simultaneous deformations of both boundary components, nor for general non-radial/non-star-shaped perturbations beyond the \(O(\varepsilon^2)\) formula for the family \(\Omega_\varepsilon\).
* No global minimization or isoperimetric inequality is asserted; (0.3) is a local statement within the fixed-inner-circle family.
* No literature-priority claim is made. The finite-element computation in `verify.py` is numerical corroboration only, not part of the proof.

---

## 7. Deterministic verification

The script `verify.py` runs 22 checks and ends with `ALL CHECKS PASSED`:

* symbolic verification with SymPy of the perimeter expansion, the radial harmonic solutions, the modulus expansion (3.15)–(3.16), the logdet expansion (0.2), the exact uniform-shift check, the disk corollary, and positivity of the quadratic weights;
* 50-digit mpmath evaluation of the Fourier sums for the concrete example \(a=1,b=2,f(\theta)=0.3+0.8\cos\theta+0.25\cos2\theta\);
* an independent finite-element solution (`skfem`, \(P_2\) elements, \(12\times256\) structured mesh) of the full nonlinear Dirichlet problem on \(\Omega_\varepsilon\) at \(\varepsilon=0,\pm0.002\), checking \(h(\varepsilon)\), perimeter, and \(\log\det'_\zeta\Lambda_{\Omega_\varepsilon}\) against the formulas; the observed errors are below \(5\times10^{-4}\) for the second coefficients and below \(2\times10^{-5}\) for \(h_2\).

The saved output is in `verify_output.txt`.
