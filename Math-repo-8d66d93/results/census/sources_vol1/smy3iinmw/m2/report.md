# Fractional flow along timelike geodesics and congruences: base-point obstructions, Mittag-Leffler Jacobi focusing, and a fractional Raychaudhuri blow-up theorem

**Member:** `m2` (swarm `smy3iinmw`)  
**Scope/status:** Rigorous, self-contained results in a controlled model setting. The homogeneous fractional geodesic equation is completely classified. Exact solutions and zero/conjugate-point theorems are proved for a proper-time Caputo deformation of geodesic deviation in constant-curvature spacetimes (de Sitter/anti-de Sitter), and an explicit finite-time focusing theorem is proved for a Caputo deformation of the Raychaudhuri equation. The model is not claimed to replace Einstein gravity; all obstructions and limits to general relativity are stated explicitly. Flat-spacetime proper-time friction, fractional oscillators, variational proper-time mechanics and kinetic theory are not repeated; those are already treated in `results/relativistic_mechanics_findings.tex`.

## Conventions and definitions

We use units $c=1$, signature $(-,+,+,+)$, and Riemann convention
$$
[\nabla_\mu,\nabla_\nu]V^\rho=R^\rho{}_{\sigma\mu\nu}V^\sigma ,
\qquad
\nabla_\mu g_{\nu\rho}=0 .
$$
For a timelike curve $\gamma(\tau)$ parametrized by proper time, $u^\mu=\dot\gamma^\mu$ and $g_{\mu\nu}u^\mu u^\nu=-1$. Along a timelike geodesic we use a parallel-propagated orthonormal frame $e_a$ with $e_0=u$.

### Definition 1.1 (Caputo derivative)
For $n=\lceil\alpha\rceil$ (noninteger $\alpha>0$) and $f\in AC^n[a,b)$,
\begin{equation}
 {}^C D_{a+}^{\alpha} f(t)
 =\frac{1}{\Gamma(n-\alpha)}
   \int_a^t (t-s)^{n-\alpha-1}f^{(n)}(s)\,ds,\qquad t>a .
 \label{eq:caputo}
\end{equation}
Thus for $0<\alpha<1$, $n=1$; for $1<\alpha<2$, $n=2$. For integer $\alpha=1$ or $2$, $D_{a+}^{\alpha}=d^\alpha/dt^\alpha$. The lower limit $a$ is part of the definition.

The two-parameter Mittag-Leffler function is the entire function
\begin{equation}
 E_{\alpha,\beta}(z)=\sum_{k=0}^{\infty}\frac{z^k}{\Gamma(\alpha k+\beta)},
 \qquad \alpha>0,\quad \beta\in\mathbb C .
 \label{eq:ML}
\end{equation}

### Definition 1.2 (Covariant Caputo derivative along a curve)
Let $\gamma:[0,L]\to M$ be timelike and let $P_{\tau\leftarrow s}$ denote parallel transport along $\gamma$ from $s$ to $\tau$. For a vector field $V$ along $\gamma$, define
\begin{align}
 {}^C D_{0+}^{\alpha,\nabla}V(\tau)
 &=\frac{1}{\Gamma(1-\alpha)}
   \int_0^\tau(\tau-s)^{-\alpha}P_{\tau\leftarrow s}\bigl(\nabla_uV(s)\bigr)\,ds,
   &&0<\alpha<1,
 \label{eq:covcap1}\\[1mm]
 {}^C D_{0+}^{\alpha,\nabla}V(\tau)
 &=\frac{1}{\Gamma(2-\alpha)}
   \int_0^\tau(\tau-s)^{1-\alpha}P_{\tau\leftarrow s}\bigl(\nabla_u^2V(s)\bigr)\,ds,
   &&1<\alpha<2.
 \label{eq:covcap2}
\end{align}
Equivalently, if $V=V^a e_a$ in a parallel frame, then
${}^C D_{0+}^{\alpha,\nabla}V=({}^C D_{0+}^{\alpha}V^a)e_a$.
This definition is independent of the choice of parallel orthonormal frame and is locally Lorentz-covariant along a fixed oriented timelike curve. It depends on the base event $\gamma(0)$ and on proper-time normalization.

### Dimensional convention and the fractional length scale
For a second-order tidal operator $\mathcal K$ of dimension $\mathrm{length}^{-2}$, an equation of fractional order $\alpha$ needs a length scale $\ell$:
\begin{equation}
 {}^C D_{0+}^{\alpha,\nabla}\xi+\ell^{\,2-\alpha}\mathcal K\xi=0,
 \qquad [\ell]=L .
 \label{eq:generalJacobian}
\end{equation}
Indeed $[D_\tau^\alpha]=L^{-\alpha-[\text{field}]}$ and $[\ell^{2-\alpha}\mathcal K]=L^{-\alpha}$. For $\alpha=2$ the scale cancels; for $\alpha\ne2$ it does not. This is not a coordinate artifact: it is a dimensional obstruction to a scale-free fractional replacement of the second-order Jacobi equation.

## 1. Structural obstructions along worldlines

### Proposition 1.1 (scaling, base-point defect and failure of the Leibniz rule)
Let $f$ be sufficiently regular and $a>0$, $b\in\mathbb R$.

1. Under an increasing affine reparametrization $t'=a t+b$, with $g(t')=f((t'-b)/a)$ and corresponding lower limit $a_0'=a a_0+b$,
   \begin{equation}
    {}^C D_{a_0'+}^{\alpha}g(t')
      =a^{-\alpha}\,{}^C D_{a_0+}^{\alpha}f\!\left(\frac{t'-b}{a}\right).
    \label{eq:affinescaling}
   \end{equation}
2. For $0<\alpha<1$, changing the lower limit changes the derivative of a nonconstant function. With $f(s)=s$,
   \begin{equation}
    {}^C D_{c+}^{\alpha}s\big|_{s=t}
      =\frac{(t-c)^{1-\alpha}}{\Gamma(2-\alpha)},\qquad t>c,
    \label{eq:base1}
   \end{equation}
   so $c=0$ and $c=b>0$ give different values at the same $t>b$.
3. For $1<\alpha<2$, affine functions have zero Caputo derivative, but with $f(s)=s^2$
   \begin{equation}
    {}^C D_{c+}^{\alpha}(s^2)\big|_{s=t}
      =\frac{2(t-c)^{2-\alpha}}{\Gamma(3-\alpha)},\qquad t>c,
    \label{eq:base2}
   \end{equation}
   which again depends on $c$.
4. For $0<\alpha<1$ the Caputo derivative fails the Leibniz rule. At $t>0$,
   \begin{equation}
    {}^C D_{0+}^{\alpha}(t^2)-2t\,{}^C D_{0+}^{\alpha}(t)
      =\frac{2(\alpha-1)}{(2-\alpha)\Gamma(2-\alpha)}t^{2-\alpha}
      \ne0,\qquad \alpha\ne1 .
    \label{eq:leibnizdefect}
   \end{equation}

**Proof.** Formula (1) follows by substituting $s'=as+b$ in \eqref{eq:caputo} and using $g^{(n)}(s')=a^{-n}f^{(n)}(s)$ for $n=1$ or $2$; the powers combine as $a^{-n}a^{n-\alpha}=a^{-\alpha}$. Formula (2) is
$\Gamma(1-\alpha)^{-1}\int_c^t(t-s)^{-\alpha}ds=(t-c)^{1-\alpha}/((1-\alpha)\Gamma(1-\alpha))=(t-c)^{1-\alpha}/\Gamma(2-\alpha)$.
Formula (3) uses $f''=2$ and
$\Gamma(2-\alpha)^{-1}\int_c^t(t-s)^{1-\alpha}2\,ds=2(t-c)^{2-\alpha}/((2-\alpha)\Gamma(2-\alpha))$.
For (4), $f(s)=s^2$ has $f'(s)=2s$, so
${}^C D_{0+}^{\alpha}(s^2)|_t=2t^{2-\alpha}/\Gamma(3-\alpha)$,
whereas ${}^C D_{0+}^{\alpha}s|_t=t^{1-\alpha}/\Gamma(2-\alpha)$; subtracting gives the displayed expression. ∎

**Consequences.** First, a fractional worldline law is not invariant under moving its anchoring event. For a congruence this means choosing an initial spacelike slice (or another base event on each worldline) is extra structure. Second, (4) shows that one cannot obtain a fractional Raychaudhuri equation by merely replacing the derivative in an area-evolution identity by a Caputo derivative: the product rule used there fails unless $\alpha=1$.

### Proposition 1.2 (homogeneous fractional geodesic equation gives only ordinary geodesics)
Let $\gamma$ be a unit-speed timelike curve and $u=\dot\gamma$.

1. For $0<\alpha\le1$,
   \begin{equation}
    {}^C D_{0+}^{\alpha,\nabla}u=0\quad\Longleftrightarrow\quad\nabla_u u=0 .
    \label{eq:geod1}
   \end{equation}
2. For $1<\alpha\le2$,
   \begin{equation}
    {}^C D_{0+}^{\alpha,\nabla}u=0
    \quad\Longrightarrow\quad \nabla_u u=0
    \label{eq:geod2}
   \end{equation}
   for a unit-speed curve. Hence in all cases $0<\alpha\le2$ the homogeneous proper-time fractional geodesic equation yields nothing beyond ordinary affinely parametrized geodesics.

**Proof.** Work in a parallel orthonormal frame $e_a$ along $\gamma$, so $u=u^ae_a$ and
$\nabla_u u=(du^a/d\tau)e_a$.
For $0<\alpha\le1$, the Caputo equation ${}^C D_{0+}^{\alpha}u^a=0$ with $0<\alpha<1$ has the unique solution $u^a(\tau)=u^a(0)$ (for $\alpha=1$ it is $du^a/d\tau=0$). Thus $\nabla_u u=0$. Conversely $\nabla_u u=0$ gives zero in the Caputo integral.

For $1<\alpha\le2$, the general solution of ${}^C D_{0+}^{\alpha}u^a=0$ with the two admissible initial values is
\[
 u^a(\tau)=u^a(0)+\tau a_0^a,\qquad a_0^a:=\frac{du^a}{d\tau}(0).
\]
The unit-speed constraint gives for all $\tau$
\[
 -1=g(u,u)=g(u_0,u_0)+2\tau g(u_0,a_0)+\tau^2g(a_0,a_0).
\]
Since $g(u_0,u_0)=-1$, both coefficients vanish: $g(u_0,a_0)=0$ and $g(a_0,a_0)=0$. The orthogonal complement of a timelike vector has positive-definite metric, so $g(a_0,a_0)=0$ implies $a_0=0$. Hence $u^a$ is constant and $\nabla_u u=0$. For $\alpha=2$ the same conclusion follows from ${}^C D^\alpha u^a=d^2u^a/d\tau^2=0$. ∎

Thus a genuinely new fractional worldline law requires either an inhomogeneous source or a fractional deformation of the curvature/tidal term. In either case the base-point defect of Proposition 1.1 and the scale issue of \eqref{eq:generalJacobian} reappear.

## 2. Fractional Jacobi equation in constant-curvature spacetimes

### 2.1 Geometry and sign conventions

For a timelike geodesic with tangent $u=e_0$, the geodesic-deviation (Jacobi) equation is
\begin{equation}
 \nabla_u^2\xi=R(u,\xi)u,
 \qquad
 (\nabla_u^2\xi)^\mu=R^\mu{}_{\nu\rho\sigma}u^\nu u^\rho\xi^\sigma
 \label{eq:geodev}
\end{equation}
in the convention $[\nabla_\mu,\nabla_\nu]V^\rho=R^\rho{}_{\sigma\mu\nu}V^\sigma$.
Write $\xi=Y^ie_i$ with $e_i\perp u$ in a parallel frame. Define the tidal operator $\mathcal K$ by
\begin{equation}
 \mathcal K(\xi):=-R(u,\xi)u,
 \qquad
 \mathcal K(e_j)=:\mathcal K^i{}_j e_i .
 \label{eq:tidaldef}
\end{equation}
Then \eqref{eq:geodev} is $Y''^i+\mathcal K^i{}_jY^j=0$.

Although the scalar equation below has the algebraic form of a Mittag-Leffler oscillator, the coefficient is the spacetime tidal curvature and the zeros are geometric conjugate points, not oscillator turning points. For a four-dimensional spacetime of constant sectional curvature $K_0$, we use
\begin{equation}
 R(X,Y)Z=K_0\bigl(g(Y,Z)X-g(X,Z)Y\bigr),
 \qquad R_{\mu\nu}=3K_0g_{\mu\nu},\qquad \Lambda=3K_0 .
 \label{eq:constcurv}
\end{equation}
Then $R(e_0,e_j)e_0=K_0e_j$, so $\mathcal K^i{}_j=\kappa\delta^i{}_j$ with
\begin{equation}
 \kappa=-K_0=-\frac{\Lambda}{3}.
 \label{eq:kappa}
\end{equation}
Thus anti-de Sitter ($\Lambda<0$) has $\kappa>0$ and tidally focuses timelike geodesics; de Sitter ($\Lambda>0$) has $\kappa<0$ and tidally defocuses them. In either case $[\kappa]=L^{-2}$.

### 2.2 The fractional Jacobi model and its exact solutions

Replace the second covariant derivative in the Jacobi equation by a Caputo derivative of order $\alpha\in(1,2]$ and introduce a scale $\ell>0$ as in \eqref{eq:generalJacobian}:
\begin{equation}
 {}^C D_{0+}^{\alpha,\nabla}\xi+\ell^{2-\alpha}\mathcal K\xi=0 .
 \label{eq:fracjac}
\end{equation}
For constant curvature $\mathcal K=\kappa\,\mathrm{id}$, set $x=\tau/\ell$ and
$q:=\ell^2\kappa$ (dimensionless). Then each component $Y$ of $\xi$ obeys
\begin{equation}
 {}^C D_{0+}^{\alpha}Y(x)+qY(x)=0
 \label{eq:scalarfracjac}
\end{equation}
in the dimensionless variable $x\ge0$.

### Proposition 2.1 (Mittag-Leffler solution)
For $1<\alpha\le2$ and initial values $Y(0)=A$, $Y_x'(0)=B$, the unique solution of \eqref{eq:scalarfracjac} is
\begin{equation}
 Y(x)=A\,E_{\alpha,1}(-qx^\alpha)+B\,x\,E_{\alpha,2}(-qx^\alpha).
 \label{eq:fracjacsol}
\end{equation}
At $\alpha=2$ this is the ordinary Jacobi solution:
$E_{2,1}(-qx^2)=\cos(\sqrt q\,x)$ and $E_{2,2}(-qx^2)=\sin(\sqrt q\,x)/(\sqrt q\,x)$.

**Proof.** The Caputo fractional power series operator acts on $x^\beta$ with $\beta>n-1$ by
${}^C D^\alpha x^\beta=\Gamma(\beta+1)x^{\beta-\alpha}/\Gamma(\beta-\alpha+1)$; on constants (and, for $1<\alpha<2$, on the linear term) it vanishes. Applying termwise differentiation to \eqref{eq:ML} yields
${}^C D^\alpha E_{\alpha,1}(-qx^\alpha)=-qE_{\alpha,1}(-qx^\alpha)$ and
${}^C D^\alpha[xE_{\alpha,2}(-qx^\alpha)]=-qxE_{\alpha,2}(-qx^\alpha)$.
Initial values follow from $E_{\alpha,1}(0)=1$ and $E_{\alpha,2}(0)=1/\Gamma(2)=1$. Existence and uniqueness are the standard Volterra/Caputo initial-value theorem. The $\alpha=2$ identities follow directly from the series. ∎

**Initial-data obstruction at $\alpha\le1$.** For $0<\alpha\le1$ the Caputo equation is first order: the only admissible datum is $Y(0)$, and $Y(0)=0$ forces $Y\equiv0$. Thus the endpoint $\alpha=1$ below is used only as the continuous Mittag-Leffler limit of the zero structure, not as a second-order Jacobi initial-value problem.

## 3. Exact zero and conjugate-point thresholds

We collect the zero properties needed for focusing. Part (a) uses only the asymptotic expansion of the Mittag-Leffler function; part (b) is a high-precision numerical location, clearly marked as such.

### Theorem 3.1 (asymptotic zero structure for $1<\alpha<2$)
Let $1<\alpha<2$ and $z>0$. As $z\to\infty$,
\begin{equation}
 E_{\alpha,\beta}(-z^\alpha)
 =\sum_{k=1}^{N}\frac{(-1)^{k+1}z^{-\alpha k}}{\Gamma(\beta-\alpha k)}
   +R_{\alpha,\beta,N}(z),
 \label{eq:asymML}
\end{equation}
where $R_{\alpha,\beta,N}(z)=O(z^{-\alpha(N+1)})$ as $z\to\infty$ (any exponentially damped Stokes contribution is of the form $z^m\exp(z\cos(\pi/\alpha))$ with $\cos(\pi/\alpha)<0$, hence is superalgebraically small). In particular:

1. For $\beta=1$,
   \[
    E_{\alpha,1}(-z^\alpha)
      =\frac{1}{\Gamma(1-\alpha)z^\alpha}+o(z^{-\alpha}),
      \qquad \Gamma(1-\alpha)<0.
   \]
   Hence $E_{\alpha,1}(-z^\alpha)$ is eventually negative. Since $E_{\alpha,1}(0)=1$, it has at least one positive zero. It has only finitely many positive zeros.
2. For $\beta=2$,
   \[
    E_{\alpha,2}(-z^\alpha)
      =\frac{1}{\Gamma(2-\alpha)z^\alpha}+o(z^{-\alpha}),
      \qquad \Gamma(2-\alpha)>0.
   \]
   Hence $E_{\alpha,2}(-z^\alpha)$ is eventually positive. It has only finitely many positive zeros (possibly none).
3. At the endpoints:
   \[
    E_{1,1}(-z)=e^{-z}>0,\qquad
    E_{1,2}(-z)=\frac{1-e^{-z}}{z}>0,
   \]
   \[
    E_{2,1}(-z^2)=\cos z,\qquad
    E_{2,2}(-z^2)=\frac{\sin z}{z}.
   \]
   Thus $E_{2,1}$ and $E_{2,2}$ have infinitely many positive zeros $z=(n+\frac12)\pi$ and $z=n\pi$, respectively.

**Proof.** Formula \eqref{eq:asymML} is the contour-deformation expansion for $E_{\alpha,\beta}$ on the negative axis; see the classical references in `references.md`. Since $1<\alpha<2$, $\Gamma$ is negative on $(-1,0)$ and positive on $(0,1)$, which gives the two signs. Eventual positivity/negativity reduces zeros to a compact subset of $(0,\infty)$; near $z=0$ the function equals $1+O(z^\alpha)$ and is nonzero. A real-analytic function on a compact interval has finitely many zeros unless identically zero. At $\alpha=2$ the trigonometric identities follow from the power series. ∎

### Corollary 3.2 (parallel variation caustics: sharp threshold at $\alpha=1$)
Consider a focusing background $\kappa>0$ (anti-de Sitter) and a deviation with $Y(0)>0$, $Y_x'(0)=0$. By Proposition 2.1 and Theorem 3.1, with
\[
 z:=\frac{(\ell^2\kappa)^{1/\alpha}}{\ell}\,\tau
   =\tau\,\kappa^{1/\alpha}\ell^{\,2/\alpha-1},
\]
one has
\[
 Y(\tau)=Y(0)\,E_{\alpha,1}(-z^\alpha).
\]
Consequently:

- for $\alpha=1$, $Y=Y(0)e^{-z}>0$ for all $z>0$ (no caustic of this parallel variation);
- for every $1<\alpha<2$, $Y$ has at least one positive zero and only finitely many;
- at $\alpha=2$, $Y=Y(0)\cos(\sqrt\kappa\,\tau)$ has the classical infinite sequence of zeros $\tau=(n+\frac12)\pi/\sqrt\kappa$.

Thus the existence of a caustic for an initially parallel deviation has the exact threshold $\alpha>1$, and the number of caustics changes from finite to infinite at $\alpha=2$.

### Theorem 3.3 (conjugate points in anti-de Sitter and de Sitter)
Let $\gamma$ be a timelike geodesic in four-dimensional constant-curvature spacetime \eqref{eq:constcurv}.

1. **Anti-de Sitter, $\Lambda<0$.** Put $R=\sqrt{3/|\Lambda|}=1/\sqrt\kappa$ and take the curvature-tied scale $\ell=R$ in \eqref{eq:fracjac}. Then $q=1$ and a nonzero Jacobi field satisfying $Y(0)=0$ is proportional to
   \begin{equation}
    Y(\tau)\propto zE_{\alpha,2}(-z^\alpha),\qquad z=\tau/R .
    \label{eq:AdSJac}
   \end{equation}
   Its positive zeros are exactly the conjugate points to $\gamma(0)$ along $\gamma$.
   - At $\alpha=2$, they are $z=n\pi$, i.e. $\tau=n\pi R$ ($n=1,2,\dots$), the classical infinite sequence.
   - For every $1<\alpha<2$, there are only finitely many positive zeros, so only finitely many conjugate points; whether there is any zero depends on whether $E_{\alpha,2}(-z^\alpha)$ dips below zero (located numerically below).
2. **De Sitter, $\Lambda>0$.** Put $R=\sqrt{3/\Lambda}$, $q=-1$ with $\ell=R$. Then
   $E_{\alpha,1}(+z^\alpha)$ and $E_{\alpha,2}(+z^\alpha)$ have positive Taylor coefficients for $0<\alpha<2$. For $Y(0)=0$ the solution is $Y\propto zE_{\alpha,2}(+z^\alpha)>0$ for all $z>0$. Hence there are no conjugate points for any $1<\alpha\le2$, agreeing with the classical de Sitter result.

**Proof.** For constant curvature, \eqref{eq:generalJacobian} reduces to \eqref{eq:scalarfracjac}. Conjugate points require a nonzero solution with $Y(0)=0$; Proposition 2.1 gives $Y=BzE_{\alpha,2}(-qz^\alpha)$. For AdS $q=1$, Theorem 3.1 gives the finite/infinite classification and endpoint values. For dS $q=-1$, the argument of $E_{\alpha,\beta}$ is $+z^\alpha$; every term of the series \eqref{eq:ML} is nonnegative for $\beta=1,2$ and $z>0$, and $E_{\alpha,2}(0)=1$, so no positive zero occurs. At $\alpha=2$, $E_{2,2}(+z^2)=\sinh z/z>0$. ∎

### Numerical location of the first anti-de Sitter conjugate-point transition
The following high-precision calculation (saved in `verification_output.txt`) solves
\[
 \partial_zE_{\alpha,2}(-z^\alpha)=0,\qquad E_{\alpha,2}(-z^\alpha)=0
\]
simultaneously. It gives
\begin{equation}
 \alpha_{\rm dip}=1.599115206323\ldots,\qquad
 z_{\rm dip}=5.210687979826\ldots .
 \label{eq:dip}
\end{equation}
Bracketing values of the local minimum are:
\[
 \begin{array}{c|c|c}
 \alpha & z_{\min} & \min_z E_{\alpha,2}(-z^\alpha)\\ \hline
 1.59910 & 5.21077659 & +5.1398\times10^{-6}\\
 1.59911 & 5.21071832 & +1.7598\times10^{-6}\\
 1.59912 & 5.21066005 & -1.6203\times10^{-6}\\
 1.59913 & 5.21060179 & -5.0006\times10^{-6}
 \end{array}
\]
For example, at $\alpha=1.6$ the first two positive zeros are $5.06821359$ and $5.35259103$, while at $\alpha=1.8$ the first four are $3.48402742$, $6.42763680$, $9.92091387$, $12.70338084$. As $\alpha\uparrow2$, the zeros tend to $n\pi$ as required by $\sin z/z$.

**Status of \eqref{eq:dip}.** The existence of a negative dip for, say, $\alpha=8/5$ is verifiable directly from the convergent series; the exact analytic identification of the infimum of such $\alpha$ is left as a numerical threshold in this report. The exact theorems are the asymptotic signs, the finite-versus-infinite dichotomy, and the $\alpha>1$ caustic threshold for $E_{\alpha,1}$.

## 4. Fractional Raychaudhuri equation and finite-time focusing

Let $u^\mu$ be the tangent of a timelike geodesic congruence, $\theta=\nabla_\mu u^\mu$ its expansion, $\sigma_{\mu\nu}$ its shear and $\omega_{\mu\nu}$ its rotation. The ordinary Raychaudhuri equation is
\begin{equation}
 \frac{d\theta}{d\tau}
 =-\frac{\theta^2}{3}-2\sigma_{\mu\nu}\sigma^{\mu\nu}
   +2\omega_{\mu\nu}\omega^{\mu\nu}-R_{\mu\nu}u^\mu u^\nu .
 \label{eq:raych}
\end{equation}
A proper-time Caputo deformation with scale $\ell$ is defined by
\begin{equation}
 {}^C D_{0+}^{\alpha}\theta
 =\ell^{\,1-\alpha}\left(
   -\frac{\theta^2}{3}-2\sigma_{\mu\nu}\sigma^{\mu\nu}
   +2\omega_{\mu\nu}\omega^{\mu\nu}
   -R_{\mu\nu}u^\mu u^\nu\right),
 \qquad 0<\alpha\le1,
 \label{eq:fracray}
\end{equation}
which reduces to \eqref{eq:raych} at $\alpha=1$ independently of $\ell$. Set
\[
 x=\frac{\tau}{\ell},\quad
 \Theta=\ell\theta,\quad
 \Sigma_{\mu\nu}=\ell\sigma_{\mu\nu},\quad
 \Omega_{\mu\nu}=\ell\omega_{\mu\nu},\quad
 \kappa_R=\ell^2R_{\mu\nu}u^\mu u^\nu .
\]
Then \eqref{eq:fracray} becomes dimensionless:
\begin{equation}
 {}^C D_{0+}^{\alpha}\Theta
 =-\frac{\Theta^2}{3}-2\Sigma_{\mu\nu}\Sigma^{\mu\nu}
  +2\Omega_{\mu\nu}\Omega^{\mu\nu}-\kappa_R .
 \label{eq:dimfracray}
\end{equation}
Equation \eqref{eq:fracray} is a candidate fractional extension, not a consequence of the Einstein equations; indeed Proposition 1.1(4) shows that it cannot follow from the local product rule used to derive \eqref{eq:raych} by simple fractionalization.

### Lemma 4.1 (fractional quadratic blow-up barrier)
Let $0<\alpha<1$, $c>0$, and let $u\ge0$ be continuous on $[0,T)$ with a continuous Caputo derivative on $(0,T)$, $u(0)=u_0>0$, and
\begin{equation}
 {}^C D_{0+}^{\alpha}u\ge c\,u^2 .
 \label{eq:quadraticineq}
\end{equation}
Then $u$ cannot remain finite up to
\begin{equation}
 T_*:=\left(\frac{\Gamma(2\alpha)}{c\,\Gamma(\alpha)u_0}\right)^{1/\alpha}.
 \label{eq:blowbound}
\end{equation}
More precisely, $u(t)\to+\infty$ as $t\uparrow T$ for some finite $T\le T_*$. At $\alpha=1$ the estimate is sharp: for equality and $c=1/3$ the blow-up time is exactly $1/(cu_0)=3/u_0$.

**Proof.** Put $C_\alpha:=\Gamma(2\alpha)/\Gamma(\alpha)$ and, for $T>0$, define the barrier
\[
 \varphi_T(t):=A(T-t)^{-\alpha},\qquad A:=\frac{C_\alpha}{c},\qquad 0\le t<T .
\]
For $0<\alpha<1$,
\[
 {}^C D_{0+}^{\alpha}\varphi_T(t)
 =\frac{A\alpha}{\Gamma(1-\alpha)}
   \int_0^t(t-s)^{-\alpha}(T-s)^{-\alpha-1}\,ds .
\]
With $v=t-s$ and $d=T-t$, the integrand is $v^{-\alpha}(d+v)^{-\alpha-1}$. Because it is positive, extending the upper limit from $t$ to $\infty$ gives the upper bound
\[
 \int_0^t v^{-\alpha}(d+v)^{-\alpha-1}dv
 \le \int_0^\infty v^{-\alpha}(d+v)^{-\alpha-1}dv
 =d^{-2\alpha}B(1-\alpha,2\alpha),
\]
where
\[
 B(1-\alpha,2\alpha)
 =\frac{\Gamma(1-\alpha)\Gamma(2\alpha)}{\Gamma(1+\alpha)} .
\]
Therefore
\[
 {}^C D_{0+}^{\alpha}\varphi_T(t)
 \le \frac{A\alpha}{\Gamma(1-\alpha)}
    \frac{\Gamma(1-\alpha)\Gamma(2\alpha)}{\Gamma(1+\alpha)}(T-t)^{-2\alpha}
 =A\,\frac{\Gamma(2\alpha)}{\Gamma(\alpha)}(T-t)^{-2\alpha}
 =A C_\alpha(T-t)^{-2\alpha}.
\]
Since $A C_\alpha=(C_\alpha/c)C_\alpha=C_\alpha^2/c$ and $c A^2=c(C_\alpha/c)^2=C_\alpha^2/c$, this is
\begin{equation}
 {}^C D_{0+}^{\alpha}\varphi_T(t)\le c\,\varphi_T(t)^2 .
 \label{eq:barrierineq}
\end{equation}
Now take any $T>T_*$ in \eqref{eq:blowbound}. Then
$\varphi_T(0)=A T^{-\alpha}=C_\alpha/(cT^\alpha)<u_0$.
On $[0,T-\varepsilon]$, both $u$ and $\varphi_T$ are bounded. Caputo integration of \eqref{eq:quadraticineq} and \eqref{eq:barrierineq} gives, with $I_{0+}^\alpha f(t)=\Gamma(\alpha)^{-1}\int_0^t(t-s)^{\alpha-1}f(s)\,ds$,
\[
 u(t)\ge u_0+cI_{0+}^\alpha(u^2)(t),\qquad
 \varphi_T(t)\le\varphi_T(0)+cI_{0+}^\alpha(\varphi_T^2)(t).
\]
Set $w:=u-\varphi_T$. Since $\varphi_T(0)<u_0$, one has $w(0)>0$. Moreover,
\[
 u-\varphi_T
 \ge \bigl(u_0+cI_{0+}^\alpha(u^2)\bigr)
      -\bigl(\varphi_T(0)+cI_{0+}^\alpha(\varphi_T^2)\bigr)
 =w(0)+cI_{0+}^\alpha\!\bigl(w(u+\varphi_T)\bigr).
\]
If $w$ had a first zero $t_0>0$, then $w>0$ on $(0,t_0)$ and $u+\varphi_T>0$ there, so the right-hand side would be strictly positive at $t_0$ (the kernel is positive and $w(u+\varphi_T)>0$ on a subinterval), contradicting $w(t_0)=0$. Thus $u\ge\varphi_T$ on $[0,T-\varepsilon]$ for every $\varepsilon>0$. Letting $t\uparrow T$ gives $u(t)\ge A(T-t)^{-\alpha}\to+\infty$. Since $T>T_*$ was arbitrary, blow-up occurs no later than $T_*$. For $\alpha=1$, $C_1=1$, and $u'=cu^2$, $u(0)=u_0$ has solution $u=u_0/(1-cu_0t)$ with blow-up at $1/(cu_0)$; putting $c=1/3$ gives $3/u_0$. ∎

### Theorem 4.2 (finite-time focusing of an initially converging congruence)
Work in the fractional Raychaudhuri model \eqref{eq:fracray} on a spacetime region where a smooth timelike geodesic congruence is defined, with $0<\alpha\le1$. Assume at the initial event $\tau=0$:

1. $\theta_0<0$;
2. the congruence is irrotational, $\omega_{\mu\nu}=0$;
3. the shear scalar is nonnegative, $\sigma_{\mu\nu}\sigma^{\mu\nu}\ge0$ (automatic for real shear);
4. the timelike Ricci curvature satisfies the nonnegative bound
   \begin{equation}
    R_{\mu\nu}u^\mu u^\nu\ge0 .
    \label{eq:riccibound}
   \end{equation}

Then the expansion blows up negatively in finite proper time. In dimensionless variables $x=\tau/\ell$, with $u_0=-\Theta(0)=-\ell\theta_0>0$,
\begin{equation}
 \tau_{\rm focus}\le
 \ell\,\left(\frac{3\,\Gamma(2\alpha)}
                  {\Gamma(\alpha)\,(-\ell\theta_0)}\right)^{1/\alpha}
 =
 \ell^{\,1-1/\alpha}
 \left(\frac{3\,\Gamma(2\alpha)}
                  {\Gamma(\alpha)\,(-\theta_0)}\right)^{1/\alpha}.
 \label{eq:focusbound}
\end{equation}
For $\alpha=1$ this becomes the classical bound $\tau_{\rm focus}\le3/(-\theta_0)$ independent of $\ell$.

**Proof.** Under hypotheses (2)–(4), equation \eqref{eq:dimfracray} gives
\[
 {}^C D_{0+}^{\alpha}\Theta
 =-\frac{\Theta^2}{3}-2\Sigma_{\mu\nu}\Sigma^{\mu\nu}-\kappa_R
 \le-\frac{\Theta^2}{3}.
\]
Set $u:=-\Theta$. At $x=0$, $u(0)=-\Theta_0=-\ell\theta_0>0$, and by linearity of the Caputo derivative,
\[
 {}^C D_{0+}^{\alpha}u\ge\frac{u^2}{3}.
\]
For $0<\alpha<1$, apply Lemma 4.1 with $c=1/3$ and $u_0=-\ell\theta_0$; for $\alpha=1$, integrate the ordinary differential inequality $u'\ge u^2/3$ directly (or take the identical barrier argument with $C_1=1$). This gives blow-up of $u=-\Theta$ by the dimensionless time
$[3\Gamma(2\alpha)/(\Gamma(\alpha)u_0)]^{1/\alpha}$. Returning to proper time by $\tau=\ell x$ yields \eqref{eq:focusbound}. ∎

**Remarks.** (i) The theorem shows that even a fractional order $\alpha<1$ does not remove finite-time focusing for initially converging geodesics when the strong timelike Ricci condition holds in this model. It does alter the sharp focusing-time estimate, which becomes scale/order-dependent unless $\alpha=1$. (ii) Rotation $\omega_{\mu\nu}\ne0$ enters with positive sign in \eqref{eq:raych}; it can counteract focusing, and no claim is made when $\omega\ne0$. (iii) The model \eqref{eq:fracray} is not equivalent to Einstein's equations; Theorem 4.2 is a theorem about the specified nonlocal model. (iv) Numerical solutions of the equality fractional Riccati equation ${}^C D^\alpha u=u^2/3$ with $u(0)=1$ give blow-up times about $1.59$ ($\alpha=0.5$), $2.35$ ($\alpha=0.75$), $2.75$ ($\alpha=0.9$), and $3.00$ ($\alpha=1$), all below the rigorous bound \eqref{eq:blowbound} by $2.86,2.81,2.91,3.00$; see verification output.

## 5. What fractional calculus can and cannot contribute here

The exact results above separate positive constructions from sharp obstructions.

### Positive controlled structures
1. **Volterra initial-value formulation along a congruence.** Once an initial spacelike slice and proper-time parameter are selected, the covariant Caputo operator (Definition 1.2) is well defined and locally Lorentz-covariant along each worldline. First-order fractional equations are Volterra equations and admit unique solutions for prescribed data.
2. **Exactly solvable curved-spacetime Jacobi dynamics.** In constant-curvature spacetimes, the proper-time fractional Jacobi equation is solved exactly by Mittag-Leffler functions (Proposition 2.1). It produces transparent changes in conjugate-point structure: finite versus infinite zeros and a sharp disappearance of the parallel-caustic threshold at $\alpha=1$.
3. **Rigorous focusing bounds.** The barrier of Lemma 4.1 gives an explicit finite-time focusing bound for a fractionalized Raychaudhuri equation under the standard strong timelike Ricci condition.

### Sharp obstructions
1. **Base-point/foliation dependence.** Proposition 1.1 gives exact formulas showing that changing the lower limit changes the Caputo derivative for all $\alpha\ne1$. A fractional law therefore carries a preferred base event per worldline, equivalently a preferred initial foliation in a congruence.
2. **No local Leibniz derivation.** The exact defect \eqref{eq:leibnizdefect} blocks deriving a fractional Raychaudhuri equation by fractionalizing the local area-evolution identity while keeping its algebraic structure.
3. **Homogeneous fractional geodesic equation is trivial.** Proposition 1.2 proves that the homogeneous equation ${}^C D^{\alpha,\nabla}u=0$ with proper-time normalization produces only ordinary geodesics for every $0<\alpha\le2$; nonzero fractional acceleration data violate the unit-speed constraint.
4. **Second-order initial data require $1<\alpha\le2$.** For $0<\alpha\le1$ the Caputo equation is first order: prescribing $Y(0)=0$ forces $Y\equiv0$, so it cannot encode an arbitrary Jacobi initial pair $(Y(0),Y'(0))$. For $\alpha>2$ new initial derivatives appear, and the equation ceases to be a deformation of the second-order tidal problem.
5. **Scale obstruction.** Equation \eqref{eq:generalJacobian} requires a length $\ell$ unless $\alpha=2$, the tidal curvature vanishes identically, or the background supplies a curvature scale. In a general spacetime with variable tidal eigenvalues there is no canonical scalar local curvature length at points where the available tensorial curvature invariants vanish. This is a real nonlocality/scale obstruction, not a convention.
6. **Loss of universal conjugate points.** In anti-de Sitter, fractionalization of order $\alpha<2$ leaves only finitely many conjugate points, and, numerically, below the first dip no conjugate points at all, whereas the classical Jacobi equation has infinitely many. Thus singularity/focusing arguments that rely on the existence of conjugate points cannot be carried over without new hypotheses. In de Sitter both classical and fractional equations have no conjugate points, so the fractional modification changes nothing there.
7. **Bianchi and full Einstein dynamics remain untouched.** The constructions here are along timelike curves or congruences, not a generally covariant metric field equation. They do not provide an action, stress tensor, constraint algebra, or Bianchi identity in the sense of general relativity. Replacing Einstein's equations by a fractional equation would still require a separate consistency analysis of the type discussed by other directions.

## 6. Computational verification

The script `verify_fractional_geodesics.py` and its saved output `verification_output.txt` include:

- checks of the endpoint identities $E_{1,1},E_{1,2},E_{2,1},E_{2,2}$;
- signs of the leading asymptotic coefficients $1/\Gamma(1-\alpha)<0$ and $1/\Gamma(2-\alpha)>0$ for $1<\alpha<2$;
- first zeros of $E_{\alpha,1}(-z^\alpha)$ and $E_{\alpha,2}(-z^\alpha)$ for representative orders;
- high-precision bracketing of the dip \eqref{eq:dip};
- values of the barrier constant $C_\alpha=\Gamma(2\alpha)/\Gamma(\alpha)$ and the bound \eqref{eq:blowbound};
- power-series radius estimates for the fractional Riccati equation ${}^C D^\alpha u=u^2/3$, compared with the rigorous bound;
- numerical checks of the non-Leibniz defect \eqref{eq:leibnizdefect}.

All computations use mpmath arbitrary precision; the Mittag-Leffler series is evaluated by its convergent power series with the recurrence
$a_{k+1}/a_k=z\,\Gamma(\alpha k+\beta)/\Gamma(\alpha(k+1)+\beta)$.

## 7. Open points

1. **Analytic proof of the exact first-dip value $\alpha_{\rm dip}$.** Theorem 3.1 proves finiteness of zeros for $E_{\alpha,2}(-z^\alpha)$ for every $1<\alpha<2$, and numerical work locates the first negative dip at $\alpha_{\rm dip}\approx1.59911521$. A fully analytic proof of global positivity for $1<\alpha\le\alpha_{\rm dip}$ (and of monotone erosion of the dip above it) remains open.
2. **Variable-curvature tidal matrices.** For a general Jacobi matrix $\mathcal K^i{}_j(\tau)$, \eqref{eq:generalJacobian} is a matrix Caputo equation with time-dependent coefficients. Existence/uniqueness is Volterra, but exact zero/conjugate-point criteria are not available; physically meaningful applications to Schwarzschild or FLRW require a choice of scale and a specific congruence.
3. **Coupled fractional Raychaudhuri–Bianchi dynamics.** Equation \eqref{eq:fracray} is a kinematic model. Determining whether a fractional Raychaudhuri equation can arise from a generally covariant nonlocal metric action while preserving the Bianchi identities and constraint algebra is outside the present worldline/congruence construction and remains a central open problem.
4. **Rotation and shear thresholds.** The focusing theorem assumes $\omega=0$ and uses only the sign of shear. Sharp critical rotation/shear strengths in the fractional equation \eqref{eq:dimfracray} have not been determined.
5. **Higher-order fractional orders.** Orders $\alpha>2$ introduce extra initial data and possible Ostrogradsky/nonlocal instabilities; they are not classified here.

## References and provenance

Classical general-relativity and fractional-calculus background, together with the separation between prior results and results proved here, are listed in `references.md`. No literature-priority claim is made.
