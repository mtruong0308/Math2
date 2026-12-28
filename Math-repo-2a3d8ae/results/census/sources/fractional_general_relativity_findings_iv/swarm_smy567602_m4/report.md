# Exact conformal fractional Green kernel and universal positivity on the cylinder \(S^n\times\mathbb R\)

**Member:** `m4` — swarm `smy567602` — direction `d2`  
**Status:** self-contained report; all symbolic and numerical checks are reproduced by `verify.py` (saved output in `verification_output.txt`).

## 0. Result and relation to the archived open point

Part I of the findings volume treats the spectral and conformal fractional Laplacians on the **round sphere** \(S^n\). Its Open point 2, also stated as Open point 2 of the archived report `.ultramath/smy3iinmw/m7/report.md`, asks for Green-kernel positivity and constraint solvability on non-round conformally flat slices. This report settles a narrow, explicit case: the Riemannian cylinder
\[
C:=\mathbb R_t\times S^n,\qquad g_C=dt^2+d\Omega_n^2,
\]
of total dimension \(N=n+1\ge2\) (the physically relevant three-dimensional spatial slice is \(n=2\), \(N=3\)). The cylinder is conformally flat,
\[
x=e^t\omega\in\mathbb R^N\setminus\{0\},\qquad
g_E=e^{2t}g_C,
\]
so the conformal fractional Laplacian \(P_\alpha^{g_C}\) of order \(2\alpha\) is carried to \((-\Delta_{\mathbb R^N})^\alpha\). The cylinder is **not** the Einstein static cylinder: the metric here is Riemannian (positive \(dt^2\)), and the operator is the conformal GJMS fractional Laplacian, not the Lorentzian spectral power treated in the archived report.

The new results are:

1. **Exact Green kernel for \(0<\alpha<N/2\)** (Theorem 2): with \(d(\omega,\omega')\) the round geodesic distance on the unit \(S^n\),
   \[
   G_\alpha^{(N)}(t,\omega;t',\omega')
   =\frac{\Gamma\!\left(\frac N2-\alpha\right)}
          {2^N\pi^{N/2}\Gamma(\alpha)}
     \left[
       \sinh^2\frac{t-t'}{2}
       +\sin^2\frac{d(\omega,\omega')}{2}
     \right]^{\alpha-\frac N2}.
   \]
   It is strictly positive, has the Euclidean singular coefficient \(C_{N,\alpha}|z|^{2\alpha-N}\) at the diagonal, and decays exponentially as \(|t-t'|\to\infty\).

2. **Linear constraint solvability and maximum principle** (Theorem 3): for \(0<\alpha<N/2\) and a compactly supported smooth source \(\rho\), the unique bounded solution of \(P_\alpha^{g_C}u=\rho\) is \(u=\int_CG_\alpha^{(N)}(\cdot,y)\rho(y)\,dV_y\). If \(\rho\ge0\) is not identically zero, then \(u>0\) everywhere. In particular the constant-source identity
   \[
   \int_CG_\alpha^{(N)}(x,y)\,dV_y=\frac{1}{p_\alpha(0,0)}
   \]
   holds, with the explicit constant in (4.3).

3. **Universal positivity on the cylinder for every order \(\alpha>0\)** (Theorem 1):
   \[
   \langle\phi,P_\alpha^{g_C}\phi\rangle_{L^2(C)}
   =\int_{\mathbb R^N}\overline{v_\phi}\,(-\Delta_{\mathbb R^N})^\alpha v_\phi\,dx
   \ge0,
   \qquad
   v_\phi(x)=e^{-(N/2-\alpha)t}\phi(t,\omega),
   \]
   with equality on \(C_c^\infty(C)\) only for \(\phi=0\). Thus, unlike the round \(N\)-sphere, whose conformal fractional Laplacian is indefinite for \(\alpha>N/2\) (archived Theorem 4.1 of `m7`), the cylinder operator is positive at every order.

4. **Exact Fourier-spherical symbol** (Theorem 4): on the formal modes \(e^{i\lambda t}Y_\ell(\omega)\),
   \[
   P_\alpha^{g_C}\bigl(e^{i\lambda t}Y_\ell\bigr)
   =p_\alpha(\lambda,\ell)e^{i\lambda t}Y_\ell,
   \]
   \[
   p_\alpha(\lambda,\ell)
   =2^{2\alpha}
   \left|
   \frac{\Gamma\!\left(\frac{\ell+N/2+\alpha+i\lambda}{2}\right)}
        {\Gamma\!\left(\frac{\ell+N/2-\alpha+i\lambda}{2}\right)}
   \right|^2
   \ge0.
   \]
   At \(\alpha=1\) this reduces to \(p_1(\lambda,\ell)=\lambda^2+(\ell+(N-2)/2)^2\), the symbol of the conformal Laplacian \(P_1^{g_C}=-\partial_t^2-\Delta_{S^n}+(N-2)^2/4\).

5. **Explicit nonlinear fractional Yamabe solution** (Theorem 5): for \(0<\alpha<N/2\),
   \[
   U_\alpha(t)=\bigl(2\cosh t\bigr)^{-\frac{N-2\alpha}{2}}
   \]
   satisfies, with \(q=(N+2\alpha)/(N-2\alpha)\),
   \[
   P_\alpha^{g_C}U_\alpha=C_\alpha U_\alpha^{\,q},
   \qquad
   C_\alpha=\frac{2^{2\alpha}\Gamma\!\left(\frac N2+\alpha\right)}
                       {\Gamma\!\left(\frac N2-\alpha\right)}>0,
   \]
   and so do all translates \(U_\alpha(t-a)\). This is an explicit positive solution of the critical fractional Yamabe/Lichnerowicz-type equation on a non-round conformally flat slice.

All constants are explicit. No claim of literature priority is made; the proofs use only the classical conformal covariance of \(P_\alpha\), the Euclidean fractional Green kernel, and spherical harmonics.

---

## 1. Geometry, norm conventions, and the conformal reduction

### 1.1 The cylinder and its Euclidean chart

Let \(n\ge1\), \(N=n+1\ge2\), and let \(S^n\subset\mathbb R^{N}\) be the unit sphere. Put
\[
C=\mathbb R\times S^n,\qquad g_C=dt^2+d\Omega_n^2,
\]
where \(d\Omega_n^2\) is the round unit metric. The volume element is
\[
dV_C=dt\,d\Omega_n(\omega).
\]
Let \(x=r\omega\), \(r=|x|=e^t>0\), \(\omega\in S^n\), be polar coordinates on \(\mathbb R^N\setminus\{0\}\). Then
\[
g_E=dr^2+r^2d\Omega_n^2
    =e^{2t}\bigl(dt^2+d\Omega_n^2\bigr)
    =e^{2t}g_C,
\qquad dx=e^{Nt}dt\,d\Omega_n=e^{(N-1)t}dr\,d\Omega_n .
\tag{1.1}
\]
Thus \(g_C=\Omega_0^2g_E\) with \(\Omega_0=e^{-t}\), and \(dV_C=e^{-Nt}dx\).

For a function \(f\) on \(S^n\), we write \(Y_\ell\) for a spherical harmonic of degree \(\ell\ge0\), so
\[
-\Delta_{S^n}Y_\ell=\ell(\ell+n-1)Y_\ell
=\ell(\ell+N-2)Y_\ell .
\tag{1.2}
\]

### 1.2 Conformal fractional Laplacian

The conformal fractional Laplacian \(P_\alpha^g\) of order \(2\alpha\) on an \(N\)-manifold is the classical Branson–GJMS family (for \(0<\alpha<N/2\) it is the fractional Yamabe operator; we use only the range in which it is defined by the standard conformal covariance). Its defining properties are:

1. \(P_\alpha^{g_E}=(-\Delta_{\mathbb R^N})^\alpha\) on flat \(\mathbb R^N\), where
   \[
   \widehat{(-\Delta)^\alpha f}(\xi)=|\xi|^{2\alpha}\hat f(\xi).
   \tag{1.3}
   \]
2. Under \(g'=\Omega^2g\),
   \[
   P_\alpha^{g'}\phi
   =\Omega^{-(N/2+\alpha)}
     P_\alpha^{g}\bigl(\Omega^{N/2-\alpha}\phi\bigr).
   \tag{1.4}
   \]

Putting \(g'=g_C\), \(g=g_E\), \(\Omega=e^{-t}\), we obtain the representation used throughout:
\[
\boxed{\;
P_\alpha^{g_C}\phi(t,\omega)
=e^{(N/2+\alpha)t}
 (-\Delta_{\mathbb R^N})^\alpha
 \bigl(e^{-(N/2-\alpha)t}\phi(t,\omega)\bigr)
 \Big|_{x=e^t\omega}.
\;}
\tag{1.5}
\]
For \(\phi\in C_c^\infty(C)\), the function
\[
v_\phi(x):=e^{-(N/2-\alpha)\log|x|}\,
          \phi\bigl(\log|x|,x/|x|\bigr)
\tag{1.6}
\]
belongs to \(C_c^\infty(\mathbb R^N\setminus\{0\})\), so (1.5) is a well-defined smooth function.

The Euclidean Green kernel is the classical Riesz kernel. For \(0<\alpha<N/2\),
\[
G_{E,\alpha}(z)=C_{N,\alpha}|z|^{2\alpha-N},
\qquad
C_{N,\alpha}:=\frac{\Gamma\!\left(\frac N2-\alpha\right)}
                   {4^\alpha\pi^{N/2}\Gamma(\alpha)}>0,
\tag{1.7}
\]
and \((-\Delta)^\alpha G_{E,\alpha}=\delta_0\) in \(\mathcal D'(\mathbb R^N)\). Equivalently,
\[
(-\Delta)^\alpha |x|^{2\alpha-N}
=\frac{4^\alpha\pi^{N/2}\Gamma(\alpha)}
       {\Gamma(N/2-\alpha)}\,\delta_0 .
\tag{1.8}
\]

---

## 2. Quadratic-form positivity for all orders

### Theorem 1 (conformal reduction and universal positivity)

Let \(N=n+1\ge2\), \(\alpha>0\), and let \(P_\alpha^{g_C}\) be the conformal fractional Laplacian defined by (1.5). For every complex-valued \(\phi\in C_c^\infty(C)\),
\[
\langle\phi,P_\alpha^{g_C}\phi\rangle_{L^2(C)}
:=\int_C\overline{\phi(t,\omega)}\,
   \bigl(P_\alpha^{g_C}\phi\bigr)(t,\omega)\,dt\,d\Omega_n(\omega)
=\int_{\mathbb R^N}\overline{v_\phi(x)}\,
   (-\Delta_{\mathbb R^N})^\alpha v_\phi(x)\,dx ,
\tag{2.1}
\]
where \(v_\phi\) is given by (1.6). Consequently
\[
\langle\phi,P_\alpha^{g_C}\phi\rangle_{L^2(C)}
=\frac{1}{(2\pi)^N}\int_{\mathbb R^N}
  |\xi|^{2\alpha}\bigl|\widehat{v_\phi}(\xi)\bigr|^2\,d\xi\ge0
\tag{2.2}
\]
for every \(\alpha>0\), and equality holds if and only if \(\phi=0\) on \(C\).

In particular, the Friedrichs extension of \(P_\alpha^{g_C}\) on \(L^2(C)\) is a nonnegative self-adjoint operator for every \(\alpha>0\), and the quadratic form is strictly positive on \(C_c^\infty(C)\). There are no negative modes on the cylinder at any fractional order.

### Proof

Using (1.5), then substituting \(\phi=e^{(N/2-\alpha)t}v_\phi\) and \(dV_C=e^{-Nt}dx\),
\[
\begin{aligned}
\int_C\overline{\phi}\,P_\alpha^{g_C}\phi\,dV_C
&=\int_C\overline{\phi(t,\omega)}\,
  e^{(N/2+\alpha)t}(-\Delta)^\alpha v_\phi(e^t\omega)\,dt\,d\Omega_n\\
&=\int_{\mathbb R^N}\overline{v_\phi(x)}\,
  (-\Delta)^\alpha v_\phi(x)\,dx .
\end{aligned}
\]
For real \(v\), the right side equals
\((2\pi)^{-N}\int |\xi|^{2\alpha}|\widehat v(\xi)|^2\,d\xi\) by Plancherel (the complex case follows from the real Hermitian form, or directly with \(|\widehat v|^2\)). This proves (2.1)–(2.2). If the quadratic form vanishes, then \(\widehat v_\phi(\xi)=0\) for \(\xi\ne0\), so \(\widehat v_\phi\) is supported at the origin and hence \(v_\phi\) is a polynomial. Since \(v_\phi\) is compactly supported, \(v_\phi=0\), hence \(\phi=0\). \(\square\)

### Corollary 2.1 (sharp contrast with the round sphere)

The archived sphere theorem (`m7`, Theorem 4.1) gives for the round \(N\)-sphere:
\[
P_\alpha^{S^N}\ \text{has a negative eigenvalue for every admissible }\alpha>\frac N2 .
\]
By Theorem 1 the cylinder \(C_{N-1}=\mathbb R\times S^{N-1}\) of the same dimension has \(P_\alpha^{g_C}\ge0\) for **every** \(\alpha>0\). The difference is not the differential order alone but the behaviour of the conformal factor at the conformal infinity \(\{0,\infty\}\): conjugation by \(e^{-(N/2-\alpha)t}\) maps compactly supported cylinder functions to compactly supported punctured-Euclidean functions, where the symbol \(|\xi|^{2\alpha}\) is nonnegative.

---

## 3. The exact Green kernel

### Theorem 2 (exact Green kernel for \(0<\alpha<N/2\))

Let \(0<\alpha<N/2\). For \(x=(t,\omega)\), \(y=(t',\omega')\in C\) with \(x\ne y\), define
\[
G_\alpha^{(N)}(x,y)
:=\frac{\Gamma\!\left(\frac N2-\alpha\right)}
       {2^N\pi^{N/2}\Gamma(\alpha)}
  \left[
    \sinh^2\frac{t-t'}{2}
    +\sin^2\frac{d(\omega,\omega')}{2}
  \right]^{\alpha-\frac N2},
\tag{3.1}
\]
where \(d(\omega,\omega')\) is the geodesic distance on the unit \(S^n\). Then:

1. \(G_\alpha^{(N)}\) is symmetric and **strictly positive** on \(C\times C\setminus\Delta\).
2. As \(x\to y\), in any smooth local coordinate chart on \(C\),
   \[
   G_\alpha^{(N)}(x,y)
   =C_{N,\alpha}\,|z|^{2\alpha-N}+o(|z|^{2\alpha-N}),
   \qquad z=x-y,
   \tag{3.2}
   \]
   with the same constant \(C_{N,\alpha}\) as in (1.7); in particular \(G_\alpha^{(N)}\) is locally integrable on \(C\times C\).
3. It solves
   \[
   P_\alpha^{g_C}G_\alpha^{(N)}(\cdot,y)=\delta_y^{g_C}
   \quad\text{in }\mathcal D'(C),
   \tag{3.3}
   \]
   where \(\delta_y^{g_C}\) is the delta distribution with respect to \(dV_C\).
4. For large \(|t-t'|\), uniformly in \(\omega,\omega'\),
   \[
   G_\alpha^{(N)}(x,y)\le C\,e^{-\beta|t-t'|}
   \quad\text{for every }0<\beta<\frac N2-\alpha .
   \tag{3.4}
   \]
   Hence \(G_\alpha^{(N)}\) is integrable in \(y\) against any compactly supported source, and the convolution below decays exponentially as \(|t|\to\infty\).

### Proof

Let \(x=(t,\omega)\), \(y=(t',\omega')\), and put \(x_E=e^t\omega\), \(x'_E=e^{t'}\omega'\in\mathbb R^N\setminus\{0\}\). We first derive the conformal lift of a Green function. Suppose \(G(\cdot,y)\) satisfies \(P_\alpha^{g_C}G=\delta_y^{g_C}\). Set \(u(x_E)=e^{-(N/2-\alpha)t}G(t,\omega)\). By (1.5),
\[
(-\Delta)^\alpha u=e^{-(N/2+\alpha)t}\delta_y^{g_C}.
\]
The cylinder delta and the Euclidean delta are related by \(\delta_y^{g_C}=e^{Nt'}\delta_{x'_E}\); indeed, for a test function \(\psi\),
\[
\int_{\mathbb R^N}\psi(x_E)\,e^{Nt'}\delta_{x'_E}(dx_E)
=\int_{\mathbb R^N}\psi(x_E)\delta_{x'_E}(dx_E)
=\psi(y),
\]
when expressed in cylinder coordinates, using \(dx_E=e^{Nt}dt\,d\Omega_n\). Hence
\[
(-\Delta)^\alpha u=e^{-(N/2+\alpha)t'}e^{Nt'}\delta_{x'_E}
=e^{(N/2-\alpha)t'}\delta_{x'_E}.
\]
Therefore
\[
u(x_E)=G_{E,\alpha}(x_E-x'_E)\,
       e^{(N/2-\alpha)t'}
=C_{N,\alpha}|x_E-x'_E|^{2\alpha-N}e^{(N/2-\alpha)t'},
\]
and
\[
G(t,\omega;t',\omega')
=C_{N,\alpha}\,
 e^{(N/2-\alpha)(t+t')}
 |x_E-x'_E|^{2\alpha-N}.
\tag{3.5}
\]
Now, by the law of cosines,
\[
\begin{aligned}
|x_E-x'_E|^2
&=e^{2t}+e^{2t'}-2e^{t+t'}\cos d(\omega,\omega')\\
&=4e^{t+t'}\left[
   \sinh^2\frac{t-t'}{2}
   +\sin^2\frac{d(\omega,\omega')}{2}
 \right].
\end{aligned}
\tag{3.6}
\]
Substituting (3.6) in (3.5), the conformal factors cancel:
\[
\begin{aligned}
G(t,\omega;t',\omega')
&=C_{N,\alpha}\,
 e^{(N/2-\alpha)(t+t')}
 \left(4e^{t+t'}D\right)^{\alpha-N/2}\\
&=C_{N,\alpha}\,2^{2\alpha-N}
 \left[\sinh^2\frac{t-t'}{2}
       +\sin^2\frac{d(\omega,\omega')}{2}\right]^{\alpha-N/2},
\end{aligned}
\]
with \(D:=\sinh^2\frac{t-t'}{2}+\sin^2\frac{d(\omega,\omega')}{2}\). Since
\[
C_{N,\alpha}2^{2\alpha-N}
=\frac{\Gamma(N/2-\alpha)}{4^\alpha\pi^{N/2}\Gamma(\alpha)}\,
 2^{2\alpha-N}
=\frac{\Gamma(N/2-\alpha)}{2^N\pi^{N/2}\Gamma(\alpha)},
\]
this is (3.1). Symmetry and positivity for \(0<\alpha<N/2\) are immediate from \(\Gamma(N/2-\alpha)>0\), \(\Gamma(\alpha)>0\), and the bracket being positive off the diagonal.

For the local singularity, near \(x=y\) one has
\(d(\omega,\omega')\sim |\omega-\omega'|\) and
\[
\sinh^2\frac{t-t'}{2}+\sin^2\frac{d}{2}
=\frac14\bigl(|t-t'|^2+d^2\bigr)+O((|t-t'|+d)^4),
\]
so the bracket to the power \(\alpha-N/2\) equals
\(2^{N-2\alpha}|z|^{2\alpha-N}(1+o(1))\) with \(|z|^2=|t-t'|^2+d^2\) the Riemannian distance squared on \(C\). Multiplying by the prefactor gives \(C_{N,\alpha}|z|^{2\alpha-N}(1+o(1))\), proving (3.2). Local integrability follows because \(2\alpha-N>-N\).

Equation (3.3) follows from the derivation (3.5)–(3.6), which started from \((-\Delta)^\alpha G_{E,\alpha}=\delta_0\) and the conformal covariance (1.4). Finally, \(d(\omega,\omega')\le\pi\), so \(\sin^2(d/2)\le1\); for large \(|t-t'|\),
\[
\sinh^2\frac{t-t'}{2}+\sin^2\frac d2
\ge c\,e^{|t-t'|}.
\]
Since \(\alpha-N/2<0\), (3.4) follows. \(\square\)

### Remark 3.1 (the GR order \(\alpha=1\) and \(N=3\))

At \(\alpha=1\),
\[
P_1^{g_C}=-\Delta_{g_C}+\frac{N-2}{4(N-1)}R_{g_C}
=-\partial_t^2-\Delta_{S^n}+\frac{(N-2)^2}{4},
\tag{3.7}
\]
because \(R_{g_C}=R_{S^n}=n(n-1)=(N-1)(N-2)\). For \(N=3\) (\(n=2\)),
\[
G_1^{(3)}(t,\omega;t',\omega')
=\frac{1}{8\pi}
\left[\sinh^2\frac{t-t'}{2}
      +\sin^2\frac{d(\omega,\omega')}{2}\right]^{-1/2}.
\tag{3.8}
\]
As a check, for large \(|t-t'|\) one has
\(G_1^{(3)}\sim e^{-|t-t'|/2}/(4\pi)\), so its integral over \(S^2\) behaves as
\(e^{-|t-t'|/2}\), which is exactly the Green function of \(-\partial_t^2+1/4\) on \(\mathbb R\).

### Remark 3.2 (beyond the threshold \(N/2\))

For \(\alpha>N/2\) the exponent \(\alpha-N/2\) in (3.1) is positive, the prefactor changes sign whenever \(\Gamma(N/2-\alpha)\) crosses a pole, and the bracket grows like \(e^{(\alpha-N/2)|t|}\) as \(|t|\to\infty\). Thus (3.1) is no longer a locally singular, decaying, positive Green kernel beyond \(\alpha=N/2\). This is the same order threshold as for the spherical operator, but its manifestation is different: on the cylinder the quadratic form (2.2) stays nonnegative for all \(\alpha>0\), while the explicit Green representation (3.1) as a positive decaying kernel is restricted to \(0<\alpha<N/2\).

---

## 4. Linear constraint solvability and the maximum principle

### Theorem 3 (constraint solvability on the cylinder)

Let \(N=n+1\ge2\) and \(0<\alpha<N/2\). Let \(\rho\in C_c^\infty(C)\) (or a finite compactly supported measure on \(C\)). Define
\[
u(t,\omega):=\int_C G_\alpha^{(N)}(t,\omega;t',\omega')\,
\rho(t',\omega')\,dt'\,d\Omega_n(\omega').
\tag{4.1}
\]
Then:

1. The integral converges absolutely and \(u\in C^\infty(C)\cap L^\infty(C)\), with
   \(u(t,\cdot)\) decaying exponentially as \(|t|\to\infty\).
2. \(u\) is the **unique bounded solution** of
   \[
   P_\alpha^{g_C}u=\rho
   \quad\text{in }\mathcal D'(C).
   \tag{4.2}
   \]
3. If \(\rho\ge0\) and \(\rho\not\equiv0\), then \(u>0\) everywhere on \(C\). If \(\rho\le0\), then \(u\le0\). In particular \(P_\alpha^{g_C}\) satisfies the comparison/maximum principle in the class of bounded solutions.
4. For \(\rho\equiv1\),
   \[
   P_\alpha^{g_C}1=p_\alpha(0,0)
   =2^{2\alpha}
    \left[
      \frac{\Gamma\!\left(\frac{N+2\alpha}{4}\right)}
           {\Gamma\!\left(\frac{N-2\alpha}{4}\right)}
    \right]^2>0
   \tag{4.3}
   \]
   and consequently
   \[
   \int_CG_\alpha^{(N)}(x,y)\,dV_y=\frac{1}{p_\alpha(0,0)} .
   \tag{4.4}
   \]

### Proof

(1) By (3.4), \(G_\alpha^{(N)}\) is bounded in \(y\) away from the diagonal and decays exponentially in \(|t-t'|\); the local singularity \(|z|^{2\alpha-N}\) is integrable because \(2\alpha-N>-N\). Hence the convolution with \(\rho\in C_c^\infty\) is bounded and decays exponentially as \(|t|\to\infty\). That it is smooth follows from the usual Riesz-potential smoothing and ellipticity, or directly from the Euclidean representation below.

(2) Existence: put \(v(x)=e^{-(N/2-\alpha)t}u(t,\omega)\), \(x=e^t\omega\). Using (3.1) and (1.1), one obtains
\[
v(x)=\int_{\mathbb R^N}G_{E,\alpha}(x-x')\,
     e^{-(N/2+\alpha)t'}\rho(t',\omega')\,dx',
\tag{4.5}
\]
where \(x'=e^{t'}\omega'\). Hence, as a function of \(x=e^t\omega\),
\[
(-\Delta_{\mathbb R^N})^\alpha v(x)
=e^{-(N/2+\alpha)t}\rho(t,\omega),
\]
and by (1.5), \(P_\alpha^{g_C}u=\rho\).

Uniqueness: suppose \(w\in L^\infty(C)\) satisfies \(P_\alpha^{g_C}w=0\). Set
\[
v(x):=e^{-(N/2-\alpha)t}w(t,\omega).
\]
Because \(w\) is bounded, one has the two-sided bound
\[
|v(x)|\le C|x|^{-(N/2-\alpha)}\qquad (x\ne0).
\tag{4.6}
\]
Since \(0<N/2-\alpha<N\), \(v\in L^1_{\mathrm{loc}}(\mathbb R^N)\) and \(v\) is a tempered distribution. On \(\mathbb R^N\setminus\{0\}\), \((-\Delta)^\alpha v=0\). Hence \(T:=(-\Delta)^\alpha v\) is a tempered distribution supported at the origin, so \(T\) is a finite linear combination of derivatives of \(\delta_0\) and its Fourier transform is a polynomial \(P(\xi)\). Thus, in \(\mathcal S'(\mathbb R^N)\),
\[
|\xi|^{2\alpha}\hat v(\xi)=P(\xi).
\tag{4.7}
\]
The general solution of (4.7) is
\(\hat v(\xi)=P(\xi)|\xi|^{-2\alpha}+Q(\xi)\) with \(Q\) supported at \(0\). Since \(v(x)=o(1)\) as \(|x|\to\infty\), the inverse transform of \(Q\), which is a polynomial, must vanish; hence \(Q=0\). For every nonzero monomial \(\xi^\gamma|\xi|^{-2\alpha}\), the inverse Fourier transform is, up to a nonzero constant, \(\partial^\gamma(|x|^{2\alpha-N})\) (a homogeneous distribution of degree \(2\alpha-N-|\gamma|\), together possibly with a distribution supported at \(0\)). Its singularity at the origin is at least as strong as \(|x|^{2\alpha-N-|\gamma|}\). Because
\[
2\alpha-N-|\gamma|\le 2\alpha-N=-\Bigl(\frac N2-\alpha\Bigr)-\Bigl(\frac N2-\alpha\Bigr)
<-\Bigl(\frac N2-\alpha\Bigr)
\]
for every \(|\gamma|\ge0\), any nonzero term would violate the bound (4.6); a distribution supported at \(0\) would violate the fact that \(v\) is a locally integrable function. Hence \(P=0\), and then \(v=0\), so \(w=0\). This proves uniqueness among bounded solutions.

(3) The explicit kernel (3.1) is strictly positive, so \(u>0\) pointwise when \(\rho\ge0\) is nonzero. The sign statement and comparison principle follow from linearity and uniqueness.

(4) The formula (4.3) follows by applying (1.5) to the constant function \(1\) and using (1.8): \(v_1(x)=|x|^{-(N/2-\alpha)}=r^{\alpha-N/2}\), and the homogeneous identity (A.2) below with \(\beta=\alpha-N/2\), \(\ell=0\) gives
\[
(-\Delta)^\alpha r^{\alpha-N/2}
=2^{2\alpha}
 \left[\frac{\Gamma\!\left(\frac{N+2\alpha}{4}\right)}
            {\Gamma\!\left(\frac{N-2\alpha}{4}\right)}\right]^2
 r^{-\alpha-N/2}.
\]
Multiplying by \(r^{N/2+\alpha}=e^{(N/2+\alpha)t}\) gives (4.3). Then \(u\equiv1/p_\alpha(0,0)\) is a bounded solution of \(P_\alpha^{g_C}u=1\), so comparing with (4.1) and using uniqueness gives (4.4). \(\square\)

### Remark 4.1 (the constraint interpretation)

In the conformal method, the Hamiltonian constraint linearised around a conformally flat slice reduces to a fractional Poisson equation \(P_\alpha u=\rho\). Theorem 3 gives the exact zero-source Green operator on the cylinder, positivity, uniqueness in the natural bounded class, and the explicit response to a constant source. The kernel is nonlocal and positive, so a nonnegative source produces a strictly positive conformal factor everywhere; this is the cylindrical analogue of the positive spherical Green kernel of `m7`, now on a non-compact non-round conformally flat slice.

---

## 5. Fourier-spherical symbol and generalized zero modes

### Theorem 4 (exact symbol on cylinder modes)

Let \(N=n+1\ge2\), \(\alpha>0\), and let \(Y_\ell\) be a spherical harmonic of degree \(\ell\) on \(S^n\). For every real \(\lambda\),
\[
P_\alpha^{g_C}\bigl(e^{i\lambda t}Y_\ell(\omega)\bigr)
=p_\alpha(\lambda,\ell)\,e^{i\lambda t}Y_\ell(\omega),
\tag{5.1}
\]
where
\[
\boxed{\;
p_\alpha(\lambda,\ell)
:=2^{2\alpha}
\left|
\frac{\Gamma\!\left(\frac{\ell+N/2+\alpha+i\lambda}{2}\right)}
     {\Gamma\!\left(\frac{\ell+N/2-\alpha+i\lambda}{2}\right)}
\right|^2
\ge0 .
\;}
\tag{5.2}
\]
Here the quotient is interpreted with the reciprocal-gamma convention at denominator poles. In particular:

1. At \(\alpha=1\),
   \[
   p_1(\lambda,\ell)=\lambda^2+\left(\ell+\frac{N-2}{2}\right)^2,
   \tag{5.3}
   \]
   exactly the symbol of the conformal Laplacian \(P_1^{g_C}\) in (3.7).
2. If \(0<\alpha<N/2\), then \(p_\alpha(\lambda,\ell)>0\) for all \(\lambda\in\mathbb R\) and \(\ell\ge0\).
3. At \(\alpha=N/2\), \(p_{N/2}(0,0)=0\) while \(p_{N/2}(\lambda,\ell)>0\) otherwise. More generally, for \(\alpha>N/2\), \(p_\alpha(0,\ell)=0\) exactly when
   \[
   \alpha=\frac N2+\ell+2m,\qquad m=0,1,2,\dots,
   \tag{5.4}
   \]
   and \(p_\alpha(\lambda,\ell)>0\) whenever \(\lambda\ne0\) or (5.4) fails.
4. For fixed \(\ell\), \(p_\alpha(\lambda,\ell)\to+\infty\) as \(|\lambda|\to\infty\); for fixed \(\lambda\), \(p_\alpha(\lambda,\ell)\to+\infty\) as \(\ell\to\infty\), like \(|\lambda|^{2\alpha}\) and \(\ell^{2\alpha}\) respectively. For \(0<\alpha<N/2\), in fact
   \[
   p_\alpha(\lambda,\ell)\ge p_\alpha(0,0)>0
   \qquad\text{for all }\lambda\in\mathbb R,\ \ell\ge0 .
   \tag{5.5}
   \]

### Proof

The proof is the Euclidean homogeneity calculation of Lemma A.1 applied to the conformal lift
\[
v(x)=e^{-(N/2-\alpha)t}e^{i\lambda t}Y_\ell(\omega)
=|x|^{\alpha-N/2+i\lambda}Y_\ell(x/|x|)
=r^\beta Y_\ell(\omega),\qquad
\beta=\alpha-\frac N2+i\lambda .
\]
By (A.2) below,
\[
(-\Delta)^\alpha\bigl(r^\beta Y_\ell\bigr)
=c_\alpha(\beta,\ell)\,r^{\beta-2\alpha}Y_\ell .
\]
Substituting \(\beta=\alpha-N/2+i\lambda\) gives
\[
c_\alpha(\beta,\ell)=2^{2\alpha}
\frac{
 \Gamma\!\left(\frac{\ell+N/2+\alpha+i\lambda}{2}\right)
 \Gamma\!\left(\frac{\ell+N/2+\alpha-i\lambda}{2}\right)}
{\Gamma\!\left(\frac{\ell+N/2-\alpha+i\lambda}{2}\right)
 \Gamma\!\left(\frac{\ell+N/2-\alpha-i\lambda}{2}\right)}
=p_\alpha(\lambda,\ell).
\]
Multiplying by \(e^{(N/2+\alpha)t}=r^{N/2+\alpha}\) cancels \(r^{-N/2-\alpha}\), yielding (5.1)–(5.2). Equation (5.3) follows because the two Gamma arguments in numerator and denominator differ by \(1\) and \(\Gamma(z+1)/\Gamma(z)=z\):
\[
p_1(\lambda,\ell)
=4\left|\frac{\ell+N/2-1+i\lambda}{2}\right|^2
=\lambda^2+\left(\ell+\frac{N-2}{2}\right)^2 .
\]
The remaining statements follow immediately from (5.2): numerator and denominator are modulus squares, so \(p\ge0\); a zero occurs precisely when the denominator has a pole at \(\lambda=0\), i.e. when \((\ell+N/2-\alpha)/2\in\{0,-1,-2,\dots\}\), which is (5.4). The asymptotics follow from Stirling's formula \(\Gamma(z)\sim\sqrt{2\pi}z^{z-1/2}e^{-z}\), or from the standard ratio asymptotics.

It remains to prove (5.5) for \(0<\alpha<N/2\). Put
\[
z:=\frac{\ell+N/2-\alpha+i\lambda}{2},\qquad b:=\Re z=\frac{\ell+N/2-\alpha}{2}>0 .
\]
The Beta integral \(B(z,\alpha)=\int_0^1t^{z-1}(1-t)^{\alpha-1}\,dt\) is absolutely convergent and satisfies
\[
B(z,\alpha)=\frac{\Gamma(z)\Gamma(\alpha)}{\Gamma(z+\alpha)},\qquad
|B(z,\alpha)|\le\int_0^1t^{b-1}(1-t)^{\alpha-1}\,dt=B(b,\alpha).
\]
Therefore
\[
\left|\frac{\Gamma(z+\alpha)}{\Gamma(z)}\right|
=\frac{\Gamma(\alpha)}{|B(z,\alpha)|}
\ge\frac{\Gamma(\alpha)}{B(b,\alpha)}
=\frac{\Gamma(b+\alpha)}{\Gamma(b)} .
\]
Since \(\psi(b+\alpha)-\psi(b)>0\), with \(\psi=\Gamma'/\Gamma\) strictly increasing on \((0,\infty)\), the last expression is increasing in \(b\); and \(b\ge(N/2-\alpha)/2\). Hence
\[
p_\alpha(\lambda,\ell)
=2^{2\alpha}\left|\frac{\Gamma(z+\alpha)}{\Gamma(z)}\right|^2
\ge 2^{2\alpha}\left[
\frac{\Gamma(\frac{N/2+\alpha}{2})}
     {\Gamma(\frac{N/2-\alpha}{2})}
\right]^2
=p_\alpha(0,0)>0 ,
\]
which is (5.5). \(\square\)

### Remark 5.1 (generalized zero modes are not \(L^2\) eigenvalues)

At \(\alpha=N/2\) and \(\ell=0\) in (5.4), \(e^{i0t}Y_0=1\) is annihilated by \(P_{N/2}^{g_C}\). It is a bounded function on the infinite cylinder, not an element of \(L^2(C)\). Thus this zero of the symbol does not contradict the strict positivity of the quadratic form on \(C_c^\infty(C)\) in Theorem 1. Similarly, for \(\alpha>N/2\), the generalized modes \(Y_\ell\) at \(\lambda=0\) with (5.4) are bounded but non-\(L^2\) kernel elements.

---

## 6. An explicit nonlinear fractional Yamabe solution

### Theorem 5 (explicit positive fractional Yamabe solution on the cylinder)

Let \(N\ge2\) and \(0<\alpha<N/2\). Put
\[
q:=\frac{N+2\alpha}{N-2\alpha},\qquad
U_\alpha(t):=\bigl(2\cosh t\bigr)^{-\frac{N-2\alpha}{2}},
\tag{6.1}
\]
and
\[
C_\alpha:=\frac{2^{2\alpha}\Gamma\!\left(\frac N2+\alpha\right)}
                   {\Gamma\!\left(\frac N2-\alpha\right)}>0.
\tag{6.2}
\]
Then \(U_\alpha\) is smooth, positive, and
\[
P_\alpha^{g_C}U_\alpha
=C_\alpha\,U_\alpha^{\,q}
\quad\text{on }C.
\tag{6.3}
\]
The translates \(U_{\alpha,a}(t):=U_\alpha(t-a)\), \(a\in\mathbb R\), are also positive solutions. For \(\alpha=1\), (6.3) reduces to the classical conformal Yamabe equation on the cylinder:
\[
\left(-\partial_t^2-\Delta_{S^n}+\frac{(N-2)^2}{4}\right)U_1
=N(N-2)\,U_1^{\frac{N+2}{N-2}} .
\tag{6.4}
\]

### Proof

Let \(v(x)=e^{-(N/2-\alpha)t}U_\alpha(t)\) with \(r=|x|=e^t\). Since
\[
2\cosh t=e^t+e^{-t}=r+\frac1r=\frac{1+r^2}{r},
\]
we have
\[
\begin{aligned}
v(x)
&=r^{-(N/2-\alpha)}
  \left(\frac{1+r^2}{r}\right)^{-\frac{N-2\alpha}{2}}\\
&=r^{-(N/2-\alpha)}r^{\frac{N-2\alpha}{2}}
  (1+r^2)^{-\frac{N-2\alpha}{2}}
=(1+r^2)^{-\frac{N-2\alpha}{2}}.
\end{aligned}
\tag{6.5}
\]
The standard stereographic bubble identity for the Euclidean fractional Laplacian is
\[
(-\Delta_{\mathbb R^N})^\alpha
(1+|x|^2)^{-\frac{N-2\alpha}{2}}
=C_\alpha\,(1+|x|^2)^{-\frac{N+2\alpha}{2}},
\tag{6.6}
\]
with the constant (6.2). To keep the argument self-contained, (6.6) follows by applying conformal covariance to the constant function on the round \(N\)-sphere: with the stereographic conformal factor \(\Omega_S=2/(1+r^2)\), the classical spherical fractional eigenvalue on constants is
\[
P_\alpha^{S^N}1
=\frac{\Gamma(\frac N2+\alpha)}{\Gamma(\frac N2-\alpha)}\,1,
\]
and (1.4) gives \(P_\alpha^{g_E}[(2/(1+r^2))^{(N-2\alpha)/2}]
=\Gamma(N/2+\alpha)/\Gamma(N/2-\alpha)\,(2/(1+r^2))^{(N+2\alpha)/2}\); comparing powers of \(2\) yields (6.6). Equivalently, (6.6) follows from the Fourier transform of the bubble; it is the standard fractional Yamabe bubble.

Now combine (1.5), (6.5), and (6.6):
\[
\begin{aligned}
P_\alpha^{g_C}U_\alpha(t)
&=e^{(N/2+\alpha)t}(-\Delta)^\alpha v(e^t\omega)\\
&=e^{(N/2+\alpha)t}C_\alpha
  (1+e^{2t})^{-\frac{N+2\alpha}{2}} .
\end{aligned}
\]
Since \(1+e^{2t}=e^t(2\cosh t)\),
\[
e^{(N/2+\alpha)t}(1+e^{2t})^{-\frac{N+2\alpha}{2}}
=(2\cosh t)^{-\frac{N+2\alpha}{2}}
=U_\alpha^{\,\frac{N+2\alpha}{N-2\alpha}}.
\]
Thus (6.3) holds. Translation invariance of \(g_C\) in \(t\) gives the translates. At \(\alpha=1\), (6.2) gives \(C_1=4\Gamma(N/2+1)/\Gamma(N/2-1)=N(N-2)\), which is (6.4). \(\square\)

### Remark 6.1 (interpretation)

Equation (6.3) is the critical fractional Yamabe equation \(P_\alpha^{g_C}u=c\,u^{(N+2\alpha)/(N-2\alpha)}\) on the cylinder. The explicit solution \(U_\alpha\) corresponds under \(x=e^t\omega\) to the standard Euclidean bubble (6.5); on the cylinder it decays as \(e^{-(N/2-\alpha)|t|}\) at both ends and has its maximum at \(t=0\). This gives a nonlinear solvability statement in addition to the linear Green solvability of Theorem 3. No classification or uniqueness of positive solutions is claimed.

---

## Appendix A. Homogeneous Fourier computation

### Lemma A.1 (fractional Laplacian on homogeneous spherical harmonics)

Let \(N\ge2\), \(\ell\in\mathbb N_0\), and let \(Y_\ell\) be a spherical harmonic on \(S^{N-1}\) of degree \(\ell\). For complex \(\beta\) in a suitable strip, and by analytic continuation in general, and for \(0<\alpha\) away from exceptional integer values,
\[
(-\Delta_{\mathbb R^N})^\alpha
\bigl(|x|^\beta Y_\ell(x/|x|)\bigr)
=c_\alpha(\beta,\ell)\,|x|^{\beta-2\alpha}Y_\ell(x/|x|),
\tag{A.1}
\]
with
\[
c_\alpha(\beta,\ell)
=2^{2\alpha}
\frac{
 \Gamma\!\left(\frac{\beta+\ell+N}{2}\right)
 \Gamma\!\left(\frac{2\alpha-\beta+\ell}{2}\right)}
{\Gamma\!\left(\frac{\ell-\beta}{2}\right)
 \Gamma\!\left(\frac{\ell-2\alpha+\beta+N}{2}\right)} .
\tag{A.2}
\]
For \(\beta=\alpha-N/2+i\lambda\) this becomes the real positive expression
\[
c_\alpha(\alpha-N/2+i\lambda,\ell)
=2^{2\alpha}
\left|
\frac{\Gamma\!\left(\frac{\ell+N/2+\alpha+i\lambda}{2}\right)}
     {\Gamma\!\left(\frac{\ell+N/2-\alpha+i\lambda}{2}\right)}
\right|^2 .
\tag{A.3}
\]

#### Proof

With the Fourier convention \(\hat f(\xi)=\int e^{-ix\cdot\xi}f(x)\,dx\), the Fourier transform of a homogeneous spherical harmonic is classical:
\[
\mathcal F\bigl[|x|^\beta Y_\ell(x/|x|)\bigr](\xi)
=i^{-\ell}2^{\beta+N}\pi^{N/2}
\frac{\Gamma\!\left(\frac{\beta+\ell+N}{2}\right)}
     {\Gamma\!\left(\frac{\ell-\beta}{2}\right)}
|\xi|^{-\beta-N}Y_\ell(\xi/|\xi|).
\tag{A.4}
\]
Multiplying by \(|\xi|^{2\alpha}\) replaces \(-\beta-N\) by \(2\alpha-\beta-N\), and applying the inverse Fourier transform using (A.4) with \(\beta\) replaced by \(\beta-2\alpha\) gives (A.2) after cancellation of the \(i^{-\ell}\) factors and powers of \(2\) and \(\pi\). The special case \(\alpha=1\) reduces to
\[
-\Delta\bigl(|x|^\beta Y_\ell\bigr)
=\left[\ell(\ell+N-2)-\beta(\beta+N-2)\right]
 |x|^{\beta-2}Y_\ell ,
\]
which is the standard polar-coordinate formula for the Laplacian, confirming the sign and normalization. \(\square\)

---

## Scope, limitations, and not claimed

- This report treats only the Riemannian cylinder \(S^n\times\mathbb R\) with its product metric and the **conformal** fractional Laplacian \(P_\alpha^{g_C}\) obtained from the Euclidean operator by conformal covariance. It does not treat the Lorentzian Einstein static cylinder, the spectral fractional Laplacian on non-round manifolds, or full nonlinear constraint equations beyond the explicit fractional Yamabe solution (6.3).
- The Green kernel is proved in the subcritical range \(0<\alpha<N/2\). For \(\alpha=N/2\) the operator has the bounded kernel containing constants, and for \(\alpha>N/2\) the explicit formula (3.1) is neither positive nor decaying; no Green formula in those ranges is claimed here. The critical order is mentioned only to delimit the Green-kernel range and record the formal constant zero mode; no critical fractional Lichnerowicz initial-data theorem is claimed. What is proved for all \(\alpha>0\) is the quadratic-form positivity of Theorem 1.
- The uniqueness statement in Theorem 3 is among bounded solutions (and the Green solution is bounded and exponentially decaying). It is not claimed for arbitrary unbounded solutions: indeed \(e^{\pm(N/2-\alpha)t}\) are homogeneous solutions growing at one end.
- The Fourier-spherical multiplier (5.2) is stated as the exact action on the formal separated modes and as the generalized spectrum; no completeness or \(L^2\)-eigenfunction interpretation for non-compact \(t\) is asserted. The general Fourier-spherical spectral theorem for the self-adjoint Friedrichs extension follows by standard translation-invariant pseudodifferential calculus but is not needed for the results above.
- No classification or uniqueness of positive solutions of the fractional Yamabe equation is claimed. No claim of literature priority is made. No claim of physical viability of fractional gravity is made.
- This report does not re-prove the archived sphere results (the spectrum, the positivity threshold \(\alpha\le n/2\) on \(S^n\), or the spherical Green kernel); those are used as background and for contrast only.
