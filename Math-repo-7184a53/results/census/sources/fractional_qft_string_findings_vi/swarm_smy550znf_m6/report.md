# Second shape variation of the Steklov determinant on a planar annulus under simultaneous deformations of both boundary components

**Swarm `smy550znf`, member `m6` (direction `d1`, target: QFT3 extension).**

## 0. Summary of results

Let \(0<a<b\), put \(h:=\log(b/a)\), and let
\[
  A_{a,b}:=\{(r,\theta):\ a<r<b\}
\]
be the round planar annulus with its Euclidean metric. Let \(\Lambda_{\Omega}\) denote the Steklov (Dirichlet-to-Neumann) operator of a smooth planar domain \(\Omega\), and let \(h(\Omega)\) be its conformal modulus. We use the archived determinant identity
\[
  \det{}'_\zeta(\Lambda_\Omega^\gamma)
   =\left(\frac{2\pi\,L(\partial\Omega)}{h(\Omega)}\right)^\gamma
   \qquad(\gamma>0),
  \tag{0.1}
\]
where \(L(\partial\Omega)\) is the Euclidean boundary length and \(\det'_\zeta\) is the zeta-regularized determinant with the constant kernel removed (see §1.1 for the precise imported statement).

Let \(f,g\in C^\infty(\mathbb S^1;\mathbb R)\) have Fourier expansions
\[
  f(\theta)=\sum_{n\in\mathbb Z}f_n e^{in\theta},
  \qquad
  g(\theta)=\sum_{n\in\mathbb Z}g_n e^{in\theta},
  \qquad f_{-n}=\overline{f_n},\quad g_{-n}=\overline{g_n}.
\]
For sufficiently small \(|\varepsilon|\), set
\[
  \Omega_\varepsilon
   :=\{(r,\theta):\ a+\varepsilon g(\theta)<r<b+\varepsilon f(\theta)\}.
\]
Let \(L(\varepsilon):=L(\partial\Omega_\varepsilon)\) and let \(h(\varepsilon):=h(\Omega_\varepsilon)\). The main result is the complete second-order expansion of \(\log\det'_\zeta(\Lambda_{\Omega_\varepsilon}^\gamma)\) for simultaneous motion of both boundary components.

Define, for \(n\in\mathbb Z\),
\[
  c_0:=d_0:=\frac1h,
  \qquad
  c_n:=|n|\coth(|n|h),
  \qquad
  d_n:=|n|\operatorname{csch}(|n|h)
  \quad(n\ne0).
  \tag{0.2}
\]
Put \(S:=a+b\).

**Theorem A (simultaneous second shape variation).** For every \(\gamma>0\),
\[
  \log\det{}'_\zeta\!\left(\Lambda_{\Omega_\varepsilon}^{\gamma}\right)
  -\log\det{}'_\zeta\!\left(\Lambda_{A_{a,b}}^{\gamma}\right)
  =\gamma\bigl[\varepsilon\,\Phi_1+\varepsilon^2\,\Phi_2+O(\varepsilon^3)\bigr],
  \tag{0.3}
\]
where
\[
  \Phi_1
   =\frac{g_0+f_0}{a+b}
    -\frac1h\left(\frac{f_0}{b}-\frac{g_0}{a}\right)
   =g_0\left(\frac1{a+b}+\frac1{ah}\right)
    +f_0\left(\frac1{a+b}-\frac1{bh}\right),
  \tag{0.4}
\]
and
\[
  \Phi_2=Q_0(x,y)+\sum_{n\ne0}Q_n,
  \qquad x:=\frac{g_0}{a},\quad y:=\frac{f_0}{b},
  \tag{0.5}
\]
with the constant-mode term
\[
  Q_0(x,y)
   =-\frac12\left(\frac{a x+b y}{a+b}\right)^2
    +\frac{y^2-x^2}{2h}
    +\frac{(y-x)^2}{2h^2}
  \tag{0.6}
\]
and, for \(n\ne0\),
\[
  Q_n
   :=\alpha_n|g_n|^2+\beta_n|f_n|^2
     -\frac{d_n}{hab}\bigl(\overline{f_n}g_n+\overline{g_n}f_n\bigr),
  \tag{0.7}
\]
\[
  \alpha_n:=\frac{n^2}{2(a+b)a}+\frac{c_n-\frac12}{h a^2},
  \qquad
  \beta_n:=\frac{n^2}{2(a+b)b}+\frac{c_n+\frac12}{h b^2}.
  \tag{0.8}
\]
All series converge absolutely for \(f,g\in C^\infty(\mathbb S^1)\); the sum in (0.5) is over \(\mathbb Z\setminus\{0\}\) and \(Q_{-n}=Q_n\). Equivalently, the accompanying first and second variations of \(L\) and \(h\) are
\[
  \begin{aligned}
  L(\varepsilon)
   &=2\pi(a+b)+2\pi\varepsilon(g_0+f_0)\\
   &\quad+\pi\varepsilon^2\left[
      \frac1a\sum_{n\ne0}n^2|g_n|^2
     +\frac1b\sum_{n\ne0}n^2|f_n|^2
     \right]+O(\varepsilon^3),
  \end{aligned}
  \tag{0.9}
\]
and \(h(\varepsilon)=h+\varepsilon h_1+\varepsilon^2 h_2+O(\varepsilon^3)\) with
\[
  \begin{aligned}
  h_1&=\frac{f_0}{b}-\frac{g_0}{a},\\
  h_2&=\frac1h\left(\frac{g_0}{a}-\frac{f_0}{b}\right)^2
   -\sum_{n\in\mathbb Z}\Bigg[
      \left(\frac{c_n}{b^2}+\frac{1}{2b^2}\right)|f_n|^2
     +\left(\frac{c_n}{a^2}-\frac{1}{2a^2}\right)|g_n|^2\\
  &\hspace{3.6cm}
      -\frac{d_n}{ab}\bigl(\overline{f_n}g_n+\overline{g_n}f_n\bigr)
     \Bigg].
  \end{aligned}
  \tag{0.10}
\]

**Theorem B (mode classification and sharp obstruction).**

1. *Nonconstant modes.* For every \(0<a<b\), \(h=\log(b/a)\) and \(n\ne0\), the Hermitian \(2\times2\) mode matrix of \(Q_n\) is strictly positive definite. Explicitly, \(\alpha_n,\beta_n>0\) and
   \[
     \Delta_n:=\alpha_n\beta_n-\frac{d_n^2}{4h^2a^2b^2}
     =\frac{n^4}{4(a+b)^2ab}
      +\frac{n^2}{2h a^2b^2}\left(c_n+\frac{a-b}{2(a+b)}\right)
      +\frac{3c_n^2+n^2-1}{4h^2a^2b^2}>0.
     \tag{0.11}
   \]
   Every term on the right is strictly positive.
2. *Constant modes.* Write
   \[
     Q_0(x,y)=\frac12\begin{pmatrix}x&y\end{pmatrix}
     \begin{pmatrix}A&C\\C&B\end{pmatrix}
     \begin{pmatrix}x\\y\end{pmatrix},
     \tag{0.12}
   \]
   with
   \[
     A=-\frac{a^2}{S^2}-\frac1h+\frac1{h^2},\quad
     B=-\frac{b^2}{S^2}+\frac1h+\frac1{h^2},\quad
     C=-\frac{ab}{S^2}-\frac1{h^2}.
   \]
   Its \(2\times2\) Hessian \(M_0:=\frac12\left(\begin{smallmatrix}A&C\\C&B\end{smallmatrix}\right)\) has
   \[
     \det M_0=\frac{h\tanh(h/2)-2}{4h^2},
     \qquad
     \operatorname{tr}M_0=\frac{4-h^2\left(1+\tanh^2(h/2)\right)}{4h^2}.
     \tag{0.13}
   \]
   Let \(h_c\) be the unique positive solution of
   \[
     h_c\tanh(h_c/2)=2,
     \qquad
     h_c=2.3993572805154676678327396972822838885229175768372\ldots,
     \tag{0.14}
   \]
   so \(2<h_c<3\). Then the eigenvalues \(\lambda_-<\lambda_+\) of \(M_0\) satisfy
   \[
     \lambda_-<0\quad\text{for all }h>0,
     \qquad
     \lambda_+>0\ (h<h_c),\quad
     \lambda_+=0\ (h=h_c),\quad
     \lambda_+<0\ (h>h_c).
     \tag{0.15}
   \]
   At \(h=h_c\), \(A=B=C=-\frac14\), \(M_0=-\frac18\left(\begin{smallmatrix}1&1\\1&1\end{smallmatrix}\right)\), the null vector is \((x,y)=(1,-1)\), and
   \(Q_0=-\frac18(x+y)^2\). Consequently the Hessian of \(\log\det'_\zeta\Lambda^\gamma\) at the round annulus has Morse index \(1\) for \(0<h\le h_c\) and \(2\) for \(h>h_c\) (the remaining infinitely many nonconstant modes are strictly positive).
3. *Covariant mean-zero minimum.* If \(g_0=f_0=0\) and \((f,g)\not\equiv(0,0)\), then
   \[
     \log\det{}'_\zeta\!\left(\Lambda_{\Omega_\varepsilon}^{\gamma}\right)
     -\log\det{}'_\zeta\!\left(\Lambda_{A_{a,b}}^{\gamma}\right)
     =\gamma\,\varepsilon^2\sum_{n\ne0}Q_n+O(\varepsilon^3)>0
     \tag{0.16}
   \]
   for all sufficiently small \(\varepsilon\ne0\). Thus the round annulus is a strict local minimum of \(\det'_\zeta(\Lambda^\gamma)\) against simultaneous mean-zero deformations of *both* boundary circles.
4. *Sharp non-extremality in the full space.* The coefficient of \(g_0\) in \(\Phi_1\) is
   \[
     \frac{\partial\Phi_1}{\partial g_0}
     =\frac1{a+b}+\frac1{ah}>0
     \tag{0.17}
   \]
   for every \(a,b,h>0\). Hence no round annulus is a critical point of \(\log\det'_\zeta(\Lambda^\gamma)\) in the full two-boundary deformation space; in particular it is neither a local minimum nor a local maximum. This remains true even if one ignores the nonzero first variation, because the Hessian \(M_0\) always has a strictly negative eigenvalue by (0.15).

The proof is given in §§1–4. All imported results are isolated in §1 and listed in `sources.md`.

---

## 1. Definitions and imported inputs

### 1.1. Steklov operator, zeta determinant, and the archived determinant formula

For a compact planar domain \(\Omega\) with smooth boundary and Euclidean metric, the Dirichlet-to-Neumann operator \(\Lambda_\Omega\) is defined by \(\Lambda_\Omega f=\partial_\nu u|_{\partial\Omega}\), where \(\Delta u=0\) in \(\Omega\), \(u|_{\partial\Omega}=f\), and \(\nu\) is the outward unit normal. It is self-adjoint and nonnegative on \(L^2(\partial\Omega,ds)\) with kernel the constants, and it is an elliptic pseudodifferential operator of order \(1\).

For \(\gamma>0\), \(\Lambda^\gamma\) is defined by the spectral theorem, and
\[
  \det{}'_\zeta(\Lambda^\gamma)
   =\exp\bigl(-\gamma\zeta_\Lambda'(0)\bigr)
   =\bigl(\det{}'_\zeta\Lambda\bigr)^\gamma.
  \tag{1.1}
\]
By the uniformization theorem for doubly connected planar domains, \(\Omega\) is conformally equivalent to a unique round annulus \(A_{1,e^{h(\Omega)}}\); the number \(h(\Omega)>0\) is the conformal modulus. For \(A_{a,b}\), \(h(A_{a,b})=\log(b/a)\).

We use the following imported results (not re-proved here):

**(I1) Guillarmou–Guillopé conformal invariance.** For a compact orientable surface with smooth boundary, \(\det'_\zeta\Lambda_g/L_g(\partial M)\) depends only on the conformal class of the metric \(g\) (C. Guillarmou and L. Guillopé, *The determinant of the Dirichlet-to-Neumann map for surfaces with boundary*, IMRN 2007, arXiv:math/0701727, Theorem 1.1).

**(I2) Archived determinant identity.** For every bounded smooth doubly connected planar domain \(\Omega\),
\[
  \det{}'_\zeta\Lambda_\Omega=\frac{2\pi\,L(\partial\Omega)}{h(\Omega)},
  \qquad
  \det{}'_\zeta(\Lambda_\Omega^\gamma)
   =\left(\frac{2\pi\,L(\partial\Omega)}{h(\Omega)}\right)^\gamma.
  \tag{1.2}
\]
This is the main identity (0.1) of the archived accepted report `results/fractional_qft_string_findings_v/swarm_smy53ro7n_m3/report.md` (swarm `smy53ro7n`, member `m3`), obtained there from (I1) and the round-annulus determinant (Proposition 5 of the archived report `results/fractional_qft_string_findings_iv/swarm_smy52f1ow_m5/report.md`).

**(I3) Capacity representation and smooth perturbation.** If \(u_\varepsilon\) is harmonic in \(\Omega_\varepsilon\) with \(u_\varepsilon=0\) on the inner boundary and \(u_\varepsilon=1\) on the outer boundary, then
\[
  E(\varepsilon):=\int_{\Omega_\varepsilon}|\nabla u_\varepsilon|^2\,dA
  =\int_{\partial\Omega_\varepsilon}u_\varepsilon\,\partial_\nu u_\varepsilon\,ds
  =\int_{\partial_{\mathrm{out}}\Omega_\varepsilon}\partial_\nu u_\varepsilon\,ds,
  \qquad
  h(\varepsilon)=\frac{2\pi}{E(\varepsilon)}.
  \tag{1.3}
\]
Indeed, \(E(\varepsilon)=\int_{\partial\Omega_\varepsilon}u_\varepsilon\partial_\nu u_\varepsilon ds\) by Green's identity; the inner boundary contributes \(0\) and the outer boundary contributes \(1\) times the flux. Under a conformal map to a round annulus of modulus \(h(\varepsilon)\), Dirichlet energy is invariant and the boundary values \(0,1\) are preserved; on the round annulus the harmonic function is \(\log(r/\rho)/h(\varepsilon)\) with energy \(2\pi/h(\varepsilon)\). This is the same elementary argument as in the archived report, included for completeness.

Finally, for smooth \(f,g\), the map \((r,\theta)\mapsto a+\varepsilon g(\theta)+(r-a)(b+\varepsilon f(\theta)-\varepsilon g(\theta))/(b-a)\) is a diffeomorphism from the reference annulus \(a\le r\le b\) onto \(\overline{\Omega_\varepsilon}\) depending smoothly on \(\varepsilon\) for small \(|\varepsilon|\). The pullback of the Laplacian is uniformly elliptic with \(C^\infty\) coefficients depending smoothly on \(\varepsilon\); elliptic regularity (Schauder estimates) implies that \(E(\varepsilon)\) and \(h(\varepsilon)\) are \(C^\infty\) in \(\varepsilon\) near \(0\), and that the Eulerian expansion used in §2.3 is valid in \(C^2\) up to the boundary. We use this standard perturbation fact without further comment.

---

## 2. Perimeter, capacity, and conformal modulus to second order

### 2.1. Perimeter expansion

For a curve \(r=R(\theta)\), the arc-length element is
\(\sqrt{R(\theta)^2+R'(\theta)^2}\,d\theta\). On the inner boundary \(R=a+\varepsilon g\), on the outer boundary \(R=b+\varepsilon f\). Since \(R>0\) for small \(|\varepsilon|\),
\[
  \sqrt{R^2+R'^2}
   =R+\frac{R'^2}{2R}+O(\varepsilon^4)
   =(a+\varepsilon g)+\frac{\varepsilon^2(g')^2}{2a}+O(\varepsilon^3)
\]
uniformly in \(\theta\) (with a uniform \(O(\varepsilon^3)\) since \(R\) stays bounded away from \(0\)). Integrating and using
\[
  \int_0^{2\pi} h(\theta)\,d\theta=2\pi h_0,
  \qquad
  \int_0^{2\pi}(h'(\theta))^2\,d\theta
   =2\pi\sum_{n\in\mathbb Z}n^2|h_n|^2,
\]
we obtain (0.9):
\[
  \begin{aligned}
  L(\varepsilon)
   &=2\pi(a+b)+2\pi\varepsilon(g_0+f_0)\\
   &\quad+\pi\varepsilon^2\left[
      \frac1a\sum_{n\ne0}n^2|g_n|^2
     +\frac1b\sum_{n\ne0}n^2|f_n|^2
     \right]+O(\varepsilon^3).
  \end{aligned}
  \tag{2.1}
\]
The sums converge absolutely because \(g,f\in C^\infty(\mathbb S^1)\) have rapidly decaying Fourier coefficients. Set
\[
  L_0:=2\pi(a+b),\qquad
  L_1:=2\pi(g_0+f_0),\qquad
  L_2:=\pi\left[
      \frac1a\sum_{n\ne0}n^2|g_n|^2
     +\frac1b\sum_{n\ne0}n^2|f_n|^2
     \right].
  \tag{2.2}
\]

### 2.2. Perturbation of the harmonic function and the flux

Let \(u_\varepsilon\) solve
\[
  \Delta u_\varepsilon=0\quad\text{in }\Omega_\varepsilon,\qquad
  u_\varepsilon=0\quad\text{on }r=a+\varepsilon g(\theta),\qquad
  u_\varepsilon=1\quad\text{on }r=b+\varepsilon f(\theta).
\]
Set \(u_0(r):=\log(r/a)/h\). We have
\[
  u_0(a)=0,\quad u_0(b)=1,\quad
  u_0'(r)=\frac1{hr},\quad
  u_0'(a)=\frac1{ha},\quad u_0'(b)=\frac1{hb},
\]
\[
  u_0''(a)=-\frac1{ha^2},\quad
  u_0''(b)=-\frac1{hb^2},\quad
  u_0'''(b)=\frac{2}{hb^3}.
  \tag{2.3}
\]
Expand \(u_\varepsilon=u_0+\varepsilon u_1+\varepsilon^2u_2+O(\varepsilon^3)\) in the Eulerian sense, with each \(u_j\) harmonic on \(a<r<b\). Taylor-expanding the boundary conditions at \(r=a+\varepsilon g\) and \(r=b+\varepsilon f\) gives the \(n\)-th coefficient boundary data
\[
  u_1(a,\theta)=-\frac{g(\theta)}{ha},\qquad
  u_1(b,\theta)=-\frac{f(\theta)}{hb},
  \tag{2.4}
\]
\[
  u_2(a,\theta)=\frac{g(\theta)^2}{2ha^2}-g(\theta)\,u_{1,r}(a,\theta),
  \qquad
  u_2(b,\theta)=\frac{f(\theta)^2}{2hb^2}-f(\theta)\,u_{1,r}(b,\theta).
  \tag{2.5}
\]

On the outer curve \(r=R(\theta)=b+\varepsilon f(\theta)\), let \(ds=\sqrt{R^2+R'^2}\,d\theta\). Since the outward normal is proportional to \(R e_r-R'e_\theta\) and \(u_\varepsilon(R(\theta),\theta)=1\) implies \(u_\theta=-R'u_r\) along the curve,
\[
  \partial_\nu u_\varepsilon\,ds
   =\frac{R^2+R'^2}{R}\,u_{\varepsilon,r}(R(\theta),\theta)\,d\theta.
  \tag{2.6}
\]
Using (1.3), (2.3), and expanding \(R=b+\varepsilon f\), \(R'=\varepsilon f'\),
\[
  \frac{R^2+R'^2}{R}=b+\varepsilon f+\frac{\varepsilon^2(f')^2}{b}+O(\varepsilon^3),
\]
\[
  u_{\varepsilon,r}(R,\theta)
   =u_0'(b)+\varepsilon\bigl(fu_0''(b)+u_{1,r}(b,\theta)\bigr)
    +\varepsilon^2\left(
       \frac{f^2}{2}u_0'''(b)+f u_{1,rr}(b,\theta)+u_{2,r}(b,\theta)
     \right)+O(\varepsilon^3).
\]
The order-\(\varepsilon\) integrand equals
\[
  b\bigl(fu_0''(b)+u_{1,r}(b)\bigr)+f u_0'(b)=b\,u_{1,r}(b),
\]
because \(b u_0''(b)=-u_0'(b)\). The order-\(\varepsilon^2\) integrand is
\[
  b\left(\frac{f^2}{2}u_0'''+f u_{1,rr}+u_{2,r}\right)
  +f\left(fu_0''+u_{1,r}\right)
  +\frac{(f')^2}{b}u_0'.
\tag{2.7}
\]
Its pure \(u_0\)-part integrates to
\[
  \int_0^{2\pi}\left(
    \frac{f^2}{hb^2}-\frac{f^2}{hb^2}+\frac{(f')^2}{hb^2}
  \right)d\theta
  =\frac{1}{hb^2}\int_0^{2\pi}(f')^2\,d\theta.
\]
The mixed \(f,u_1\) part is
\[
  \int_0^{2\pi}f\bigl(b u_{1,rr}(b)+u_{1,r}(b)\bigr)\,d\theta.
\]
Since \(u_1\) is harmonic on the annulus,
\(b u_{1,rr}(b,\theta)+u_{1,r}(b,\theta)=-\frac1b u_{1,\theta\theta}(b,\theta)\).
Using \(u_1(b,\theta)=-f(\theta)/(hb)\) and two integrations by parts on \(\mathbb S^1\),
\[
  \int_0^{2\pi}f\left(-\frac1b u_{1,\theta\theta}(b)\right)d\theta
  =-\frac1b\int_0^{2\pi}f(\theta)\,u_{1,\theta\theta}(b,\theta)\,d\theta
  =-\frac1b\int_0^{2\pi}f''(\theta)\,u_1(b,\theta)\,d\theta
\]
\[
  =\frac{1}{hb^2}\int_0^{2\pi}f(\theta)f''(\theta)\,d\theta
  =-\frac{1}{hb^2}\int_0^{2\pi}(f'(\theta))^2\,d\theta,
\]
which cancels the pure \(u_0\)-part. Therefore, with
\[
  E_1:=\int_0^{2\pi} b\,u_{1,r}(b,\theta)\,d\theta,\qquad
  E_2:=\int_0^{2\pi} b\,u_{2,r}(b,\theta)\,d\theta,
  \tag{2.8}
\]
we have the exact expansion
\[
  E(\varepsilon)=\frac{2\pi}{h}+\varepsilon E_1+\varepsilon^2E_2+O(\varepsilon^3).
  \tag{2.9}
\]

### 2.3. Fourier Dirichlet-to-Neumann block on an annulus

Let \(w\) be harmonic on \(a<r<b\) with boundary values
\(w(a,\theta)=\sum A_ne^{in\theta}\) and \(w(b,\theta)=\sum B_ne^{in\theta}\).
For \(n=0\), the radial solution is
\(w_0(r)=A_0+(B_0-A_0)\log(r/a)/h\), so
\[
  w_0'(a)=\frac{B_0-A_0}{ha},\qquad
  w_0'(b)=\frac{B_0-A_0}{hb}.
\]
For \(n\ne0\), put \(k:=|n|\). Writing \(w_n(r)=\alpha r^k+\beta r^{-k}\) and solving the two boundary equations gives
\[
  w_n'(a)=\frac1a\left[-c_nA_n+d_nB_n\right],
  \qquad
  w_n'(b)=\frac1b\left[c_nB_n-d_nA_n\right],
  \tag{2.10}
\]
where \(c_n=k\coth(kh)\) and \(d_n=k\operatorname{csch}(kh)\) (using \(b/a=e^h\)). With the convention \(c_0=d_0=1/h\), formula (2.10) holds for every \(n\in\mathbb Z\):
\[
  (w_r(a))_n=\frac1a\bigl(-c_nA_n+d_nB_n\bigr),
  \qquad
  (w_r(b))_n=\frac1b\bigl(c_nB_n-d_nA_n\bigr).
  \tag{2.11}
\]
In particular, the mean radial derivative at \(b\) is determined by the zero modes:
\[
  \int_0^{2\pi}b\,w_r(b,\theta)\,d\theta
  =2\pi\bigl(B_0-A_0\bigr)/h.
  \tag{2.12}
\]

### 2.4. Evaluation of \(E_1\) and \(E_2\)

For \(u_1\), boundary data (2.4) give \(A_n=-g_n/(ha)\), \(B_n=-f_n/(hb)\). Thus
\[
  (u_{1,r}(a))_n
   =\frac1h\left(\frac{c_n}{a^2}g_n-\frac{d_n}{ab}f_n\right),
  \qquad
  (u_{1,r}(b))_n
   =\frac1h\left(-\frac{c_n}{b^2}f_n+\frac{d_n}{ab}g_n\right).
  \tag{2.13}
\]
By (2.12) with \(A_0=-g_0/(ha)\), \(B_0=-f_0/(hb)\),
\[
  E_1
   =\frac{2\pi}{h}\left(\frac{g_0}{a}-\frac{f_0}{b}\right)\frac1h
   =\frac{2\pi}{h^2}\left(\frac{g_0}{a}-\frac{f_0}{b}\right).
  \tag{2.14}
\]

Next, let \(A^{(2)}(\theta):=u_2(a,\theta)\) and \(B^{(2)}(\theta):=u_2(b,\theta)\). From (2.5),
\[
  A^{(2)}_0=\frac{1}{2ha^2}\langle g^2\rangle
            -\langle g\,u_{1,r}(a)\rangle,
  \qquad
  B^{(2)}_0=\frac{1}{2hb^2}\langle f^2\rangle
            -\langle f\,u_{1,r}(b)\rangle,
  \tag{2.15}
\]
where \(\langle h\rangle=(2\pi)^{-1}\int_0^{2\pi}h(\theta)d\theta\). For real functions, Parseval gives \(\langle f^2\rangle=\sum|f_n|^2\), \(\langle g^2\rangle=\sum|g_n|^2\), and
\(\langle g\,w\rangle=\sum_n\overline{g_n}w_n\). Inserting (2.13),
\[
  A^{(2)}_0
   =\frac1h\sum_{n\in\mathbb Z}\left[
      \left(\frac{1}{2a^2}-\frac{c_n}{a^2}\right)|g_n|^2
      +\frac{d_n}{ab}\overline{g_n}f_n
     \right],
  \tag{2.16}
\]
\[
  B^{(2)}_0
   =\frac1h\sum_{n\in\mathbb Z}\left[
      \left(\frac{1}{2b^2}+\frac{c_n}{b^2}\right)|f_n|^2
      -\frac{d_n}{ab}\overline{f_n}g_n
     \right].
  \tag{2.17}
\]
Here \(\sum d_n\overline{f_n}g_n=\sum d_n\overline{g_n}f_n\in\mathbb R\) because \(f,g\) are real and \(d_{-n}=d_n\). Applying (2.12) to \(u_2\),
\[
  E_2
   =\frac{2\pi}{h}\bigl(B^{(2)}_0-A^{(2)}_0\bigr)
   =\frac{2\pi}{h^2}\sum_{n\in\mathbb Z}\left[
      \left(\frac{c_n}{b^2}+\frac{1}{2b^2}\right)|f_n|^2
     +\left(\frac{c_n}{a^2}-\frac{1}{2a^2}\right)|g_n|^2
     -\frac{d_n}{ab}\bigl(\overline{f_n}g_n+\overline{g_n}f_n\bigr)
     \right].
  \tag{2.18}
\]

### 2.5. Expansion of the modulus

From \(h(\varepsilon)=2\pi/E(\varepsilon)\), \(E_0=2\pi/h\), and (2.9),
\[
  h_1=-\frac{E_1}{E_0^2}\,2\pi=-\frac{h^2E_1}{2\pi},\qquad
  h_2=\frac{h^3E_1^2}{4\pi^2}-\frac{h^2E_2}{2\pi}.
  \tag{2.19}
\]
Substituting (2.14) and (2.18) gives (0.10):
\[
  h_1=\frac{f_0}{b}-\frac{g_0}{a},
\]
\[
  h_2=\frac1h\left(\frac{g_0}{a}-\frac{f_0}{b}\right)^2
  -\sum_{n\in\mathbb Z}\left[
      \left(\frac{c_n}{b^2}+\frac{1}{2b^2}\right)|f_n|^2
     +\left(\frac{c_n}{a^2}-\frac{1}{2a^2}\right)|g_n|^2
     -\frac{d_n}{ab}\bigl(\overline{f_n}g_n+\overline{g_n}f_n\bigr)
     \right].
  \tag{2.20}
\]
As a consistency check, for a pure uniform simultaneous shift \(f\equiv f_0\), \(g\equiv g_0\) (all \(n\ne0\) coefficients zero), (2.20) reduces to
\[
  h_1=\frac{f_0}{b}-\frac{g_0}{a},\qquad
  h_2=\frac{g_0^2}{2a^2}-\frac{f_0^2}{2b^2},
\]
which is exactly the expansion of \(\log((b+\varepsilon f_0)/(a+\varepsilon g_0))\). The check is included symbolically in `verify.py`.

---

## 3. The second variation of the zeta determinant

By (1.2),
\[
  \log\det{}'_\zeta(\Lambda_{\Omega_\varepsilon}^{\gamma})
   =\gamma\left[\log(2\pi)+\log L(\varepsilon)-\log h(\varepsilon)\right].
\]
Let \(L(\varepsilon)=L_0+\varepsilon L_1+\varepsilon^2L_2+O(\varepsilon^3)\) and \(h(\varepsilon)=h+\varepsilon h_1+\varepsilon^2h_2+O(\varepsilon^3)\). Expanding logarithms,
\[
  \log\frac{L(\varepsilon)}{L_0}
   =\varepsilon\frac{L_1}{L_0}
    +\varepsilon^2\left(\frac{L_2}{L_0}-\frac{L_1^2}{2L_0^2}\right)+O(\varepsilon^3),
\]
\[
  \log\frac{h(\varepsilon)}{h}
   =\varepsilon\frac{h_1}{h}
    +\varepsilon^2\left(\frac{h_2}{h}-\frac{h_1^2}{2h^2}\right)+O(\varepsilon^3).
\]
Subtracting gives (0.3)–(0.5), with
\[
  \Phi_1=\frac{L_1}{L_0}-\frac{h_1}{h}
   =\frac{g_0+f_0}{a+b}-\frac1h\left(\frac{f_0}{b}-\frac{g_0}{a}\right),
\]
and
\[
  \Phi_2=\frac{L_2}{L_0}-\frac{L_1^2}{2L_0^2}
        -\frac{h_2}{h}+\frac{h_1^2}{2h^2}.
  \tag{3.1}
\]
Let us split \(\Phi_2\) into its constant (\(n=0\)) and nonconstant (\(n\ne0\)) parts.

### 3.1. Constant modes

Put \(x=g_0/a\), \(y=f_0/b\), so \(g_0=ax\), \(f_0=by\). The \(n=0\) part of \(h_2\) in (2.20) is, since \(c_0=d_0=1/h\),
\[
  h_{2,0}
   =\frac1h(x-y)^2
    -\left(\frac1h+\frac12\right)y^2
    -\left(\frac1h-\frac12\right)x^2
    +\frac2hxy
   =\frac{x^2-y^2}{2}.
  \tag{3.2}
\]
Since \(L_2\) involves \(n^2\), it has no \(n=0\) contribution. Substituting \(h_1=y-x\), (3.2), and \(L_1/L_0=(ax+by)/(a+b)\) into (3.1) gives
\[
  \Phi_{2,0}
   =-\frac12\left(\frac{ax+by}{a+b}\right)^2
    -\frac{x^2-y^2}{2h}
    +\frac{(y-x)^2}{2h^2}
   =Q_0(x,y),
  \tag{3.3}
\]
which proves (0.6).

### 3.2. Nonconstant modes

For \(n\ne0\),
\[
  \Phi_{2,n}
   =\frac{1}{2(a+b)}\left(\frac{n^2}{a}|g_n|^2+\frac{n^2}{b}|f_n|^2\right)
    +\frac1h\left[
      \left(\frac{c_n}{a^2}-\frac{1}{2a^2}\right)|g_n|^2
     +\left(\frac{c_n}{b^2}+\frac{1}{2b^2}\right)|f_n|^2
     -\frac{d_n}{ab}\bigl(\overline{f_n}g_n+\overline{g_n}f_n\bigr)
    \right].
\]
This is exactly \(Q_n\) in (0.7)–(0.8). Summing over \(n\ne0\) gives (0.5) and proves Theorem A. \(\square\)

---

## 4. Positivity of nonconstant modes and the constant-mode Hessian

### 4.1. Strict positivity of every nonconstant mode

Fix \(n\ne0\) and \(k=|n|\ge1\). Put \(c:=c_n=k\coth(kh)>k\ge1\) and \(d:=d_n=k\operatorname{csch}(kh)>0\). The identities
\[
  c^2-d^2=k^2=n^2
  \tag{4.1}
\]
follow from \(\coth^2-\operatorname{csch}^2=1\). The coefficients in (0.8) are
\[
  \alpha_n=\frac{n^2}{2(a+b)a}+\frac{c-\frac12}{ha^2},
  \qquad
  \beta_n=\frac{n^2}{2(a+b)b}+\frac{c+\frac12}{hb^2}.
\]
Since \(c>k\ge1>\frac12\), both \(\alpha_n\) and \(\beta_n\) are strictly positive. The mode form is the Hermitian form
\[
  Q_n=\begin{pmatrix}\overline{g_n}&\overline{f_n}\end{pmatrix}
  \begin{pmatrix}\alpha_n&-\frac{d}{2hab}\\-\frac{d}{2hab}&\beta_n\end{pmatrix}
  \begin{pmatrix}g_n\\f_n\end{pmatrix},
\]
whose determinant is
\[
  \Delta_n=\alpha_n\beta_n-\frac{d^2}{4h^2a^2b^2}.
\]
Expanding,
\[
  \begin{aligned}
  \Delta_n
   &=\frac{n^4}{4(a+b)^2ab}
     +\frac{n^2}{2h}\left[
        \frac{c+\frac12}{(a+b)ab^2}
       +\frac{c-\frac12}{(a+b)a^2b}
      \right]
     +\frac{c^2-\frac14-\frac{d^2}{4}}{h^2a^2b^2}\\
   &=\frac{n^4}{4(a+b)^2ab}
     +\frac{n^2}{2h a^2b^2}
      \left[c+\frac{a-b}{2(a+b)}\right]
     +\frac{3c^2+n^2-1}{4h^2a^2b^2},
  \end{aligned}
\]
using (4.1) in the last term. Now
\[
  c+\frac{a-b}{2(a+b)}>1-\frac12=\frac12>0,
  \qquad
  3c^2+n^2-1>3\cdot1+1-1=3>0,
\]
and the first term is positive as well. Hence \(\Delta_n>0\), so \(Q_n\) is strictly positive definite. Since \(f,g\) are real, \(Q_{-n}=Q_n\), and because \(f_n,g_n\) decay faster than any power of \(|n|\), the sum \(\sum_{n\ne0}Q_n\) converges absolutely. This proves part 1 of Theorem B.

### 4.2. Constant modes: exact determinant, trace, and eigenvalue classification

From (0.6),
\[
  Q_0(x,y)=\frac12\left[
    \left(-\frac{a^2}{S^2}-\frac1h+\frac1{h^2}\right)x^2
   +2\left(-\frac{ab}{S^2}-\frac1{h^2}\right)xy
   +\left(-\frac{b^2}{S^2}+\frac1h+\frac1{h^2}\right)y^2
  \right],
\]
with \(S=a+b\). This gives the matrix entries \(A,B,C\) in (0.12) and \(M_0=\frac12\left(\begin{smallmatrix}A&C\\C&B\end{smallmatrix}\right)\). Direct computation gives
\[
  \det M_0=\frac{AB-C^2}{4}
   =-\frac{h(a-b)+2(a+b)}{4h^2(a+b)},
  \qquad
  \operatorname{tr}M_0=\frac{A+B}{2}
   =-\frac{h^2(a^2+b^2)-2(a+b)^2}{2h^2(a+b)^2}.
\]
Since \(b/a=e^h\), we have
\[
  \frac{a-b}{a+b}=-\tanh(h/2),
  \qquad
  \frac{a^2+b^2}{(a+b)^2}=\frac{1+\tanh^2(h/2)}{2}.
\]
Substituting yields (0.13):
\[
  \det M_0=\frac{h\tanh(h/2)-2}{4h^2},
  \qquad
  \operatorname{tr}M_0=\frac{4-h^2\bigl(1+\tanh^2(h/2)\bigr)}{4h^2}.
\]

Set \(F(h):=h\tanh(h/2)\). For \(h>0\),
\[
  F'(h)=\tanh(h/2)+\frac h2\operatorname{sech}^2(h/2)>0,
  \qquad F(0)=0,\quad F(h)\to\infty\ (h\to\infty).
\]
Thus \(F(h)=2\) has a unique positive root \(h_c\). Since \(F(2)=2\tanh(1)<2\) (because \(\tanh(1)<1\)) and \(F(3)=3\tanh(3/2)>2\), we have \(2<h_c<3\). Numerically,
\[
  h_c=2.3993572805154676678327396972822838885229175768372\ldots
\]

Now \(\det M_0=[F(h)-2]/(4h^2)\), so:

* If \(0<h<h_c\), then \(\det M_0<0\); the two eigenvalues of \(M_0\) have opposite signs. In particular \(\lambda_-<0<\lambda_+\).
* If \(h=h_c\), then \(F(h_c)=2\) and \(T:=\tanh(h_c/2)=2/h_c\). At this value,
  \[
    A=-\frac{(1-T)^2}{4}-\frac1h+\frac1{h^2}=-\frac14,
    \quad
    B=-\frac{(1+T)^2}{4}+\frac1h+\frac1{h^2}=-\frac14,
  \]
  \[
    C=-\frac{1-T^2}{4}-\frac1{h^2}=-\frac14.
  \]
  Hence \(M_0=-\frac18\left(\begin{smallmatrix}1&1\\1&1\end{smallmatrix}\right)\), whose eigenvalues are \(0\) and \(-\frac14\). The eigenvector for \(0\) is \((1,-1)\), and \(Q_0(x,y)=-\frac18(x+y)^2\). Also \(\operatorname{tr}M_0=-\frac14\).
* If \(h>h_c\), then \(h>2\), so \(h^2(1+\tanh^2(h/2))>4\) and \(\operatorname{tr}M_0<0\). Together with \(\det M_0>0\), this implies both eigenvalues are negative, so \(\lambda_-<\lambda_+<0\).

This proves (0.15) and the stated kernel at \(h=h_c\). The full second-variation Hessian of \(\log\det'_\zeta\Lambda^\gamma\) at the round annulus therefore has infinitely many positive nonconstant modes and constant-mode negative index equal to \(1\) for \(h\le h_c\) and \(2\) for \(h>h_c\) (in particular, the constant-mode block never has both eigenvalues positive). This proves part 2 of Theorem B.

### 4.3. Mean-zero simultaneous deformations and the non-extremality obstruction

If \(g_0=f_0=0\), then (0.4) gives \(\Phi_1=0\), and (3.2) gives \(h_{2,0}=0\), so \(Q_0=0\) by (3.2)–(3.3), or directly \(Q_0(0,0)=0\). Thus
\[
  \log\det{}'_\zeta(\Lambda_{\Omega_\varepsilon}^{\gamma})
   -\log\det{}'_\zeta(\Lambda_{A_{a,b}}^{\gamma})
  =\gamma\,\varepsilon^2\sum_{n\ne0}Q_n+O(\varepsilon^3).
\]
By the strict positivity proved in §4.1, the sum is strictly positive whenever \((f,g)\) is not constant zero (with \(g_0=f_0=0\), any nonzero nonconstant mode contributes strictly positively). This gives (0.16) and part 3 of Theorem B. Setting \(g\equiv0\) recovers the archived one-boundary mean-zero formula of the prior report, while the mixed deformation is new.

Finally, from (0.4),
\[
  \Phi_1=g_0\left(\frac1{a+b}+\frac1{ah}\right)
        +f_0\left(\frac1{a+b}-\frac1{bh}\right),
\]
so \(\partial\Phi_1/\partial g_0>0\) for all \(a,b,h>0\). Hence \(\nabla\Phi_1\neq0\): at the round annulus, \(\log\det'_\zeta(\Lambda^\gamma)\) is not stationary in the full two-boundary deformation space. Since the function is smooth and the deformation family is open around \(\varepsilon=0\), it cannot have a local minimum or maximum there. This is the sharp obstruction in part 4 of Theorem B: the majorant direction is the inner uniform translation (e.g. \(g_0>0\), \(f_0=0\)), along which the determinant increases linearly in \(\varepsilon\). Moreover, even after one attempts to remove the linear term, the constant-mode Hessian \(M_0\) always has a negative eigenvalue, as shown above. \(\square\)

---

## 5. Relation to the archived results and scope

* The archived single-boundary report (`smy53ro7n_m3`) fixed the inner circle and deformed only the outer boundary \(r=b+\varepsilon f(\theta)\), and it explicitly stated in its "Not claimed" section: *"No second variation is computed for simultaneous deformations of both boundary components."* The present report fills exactly that gap.
* Setting \(g\equiv0\) in (0.6)–(0.8) reduces \(Q_n\) to the archived weight
  \[
    \frac{n^2}{2b(a+b)}+\frac{|n|\coth(|n|h)+\frac12}{hb^2}
  \]
  for every \(n\ne0\), and \(Q_0(0,f_0/b)\) to the archived constant-outer-shift coefficient; this is checked symbolically in `verify.py`. Nothing archived is re-proved: the determinant identity (1.2) is imported as (I2).
* The new content is: the exact simultaneous two-boundary formula (0.3)–(0.10), including all mixed \(f\)-\(g\) terms; the strict positivity proof (0.11) for every nonconstant Fourier mode; the exact constant-mode Hessian determinant/trace formulas (0.13), the critical modulus \(h_c\) (0.14), the eigenvalue classification (0.15), the local minimum statement (0.16), and the non-extremality/criticality obstruction (0.17).
* **Not claimed.** No global isoperimetric or global extremality statement is made; no higher-genus or higher-dimensional domain is treated; no non-radial deformation outside the smooth radial-graph family \(r\in(a+\varepsilon g,b+\varepsilon f)\) is considered (any smooth small deformation of the two boundary curves can be put in this form after a tangential reparametrization, but this is not used quantitatively); no literature-priority claim is made.

---

## 6. Deterministic verification

`verify.py` runs 35 checks in three blocks and its saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.

1. **Symbolic checks (SymPy).** It verifies the imported normalized round-annulus determinant, the simultaneous perimeter expansion (2.1), the radial Fourier Dirichlet-to-Neumann block (2.11) for \(n=0,1,2\), the hyperbolic identity \(c_n^2-d_n^2=n^2\) (entering \(c^2-d^2/4-1/4=(3c^2+n^2-1)/4\)), the closed determinant identity (0.11), the exact uniform-shift first and second variations (0.4) and (0.6), the constant-mode determinant/trace formulas (0.13), the \(h_c\) matrix entries \(A=B=C=-\frac14\), and the reduction to the archived single-boundary weights.
2. **High-precision checks (mpmath, 60 digits).** It computes \(h_c\) as the root of \(h\tanh(h/2)=2\) and verifies the printed value, checks \(2<h_c<3\), evaluates the full mixed two-boundary formulas \(E_1,E_2,h_1,h_2,\Phi_1,\Phi_2\) for the concrete deformation used in the FEM check below, verifies reality of the cross sum, and verifies strict positivity of nonconstant mode matrices and the eigenvalue classification (0.15) on a grid of moduli including \(h_c\).
3. **Independent finite-element corroboration (scikit-fem).** A \(P_2\) finite-element solution of the full nonlinear Dirichlet problem on a \(20\times384\) structured mesh is computed for the genuinely mixed two-boundary deformation
   \[
     f(\theta)=0.2+2(0.15\cos\theta-0.10\sin\theta)+2(0.08)\cos2\theta,
   \]
   \[
     g(\theta)=-0.1+2(0.12\cos\theta+0.09\sin\theta)-2(0.05)\cos2\theta
   \]
   at \(\varepsilon=0,\pm0.002\). The observed discrepancies are below \(1.2\times10^{-4}\) for \(E_2\) (which includes the mixed \(f\)-\(g\) cross term), \(10^{-5}\) for \(h_2\), \(2\times10^{-5}\) for the log-determinant second coefficient \(\Phi_2\), and \(3\times10^{-8}\) for perimeter variations. A second mean-zero simultaneous deformation confirms \(\Phi_1\approx1.3\times10^{-7}\) and \(\Phi_2>0\). The FEM computation is numerical corroboration only; it is not part of the proof.

The file `sources.md` separates classical, archived, and new material.
