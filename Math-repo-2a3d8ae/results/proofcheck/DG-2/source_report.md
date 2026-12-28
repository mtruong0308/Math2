# Fractional Parallel Transport on Bundles: Cocycle, Gauge, Metric and Curvature Obstructions

## Scope and status

This note investigates a precise way to make parallel transport along a curve fractional: on a smooth principal bundle or associated vector bundle, replace the ordinary covariant ODE \(dU/dt=-A(t)U\) by a Caputo initial-value problem of order \(\alpha\in(0,1)\), with initial condition \(U(0)=I\). The ambient geometry is a smooth manifold \(M\) with a principal \(G\)-bundle \(P\to M\), a connection, and a finite-dimensional matrix representation of \(G\); no metric on \(M\) is needed except in the explicit Euclidean small-loop models. Where a fibre metric is discussed it is positive-definite Hermitian (or a nondegenerate invariant bilinear form for a real structure group); no Lorentzian signature is used.

The main conclusion is negative and sharp. For every \(0<\alpha<1\) and every positive scale \(\kappa\), the Caputo transport:

1. fails the path-groupoid cocycle law and path reversal;
2. is not invariant under time-dependent gauge transformations;
3. depends on the parametrization of a fixed geometric path even when the parametrization is regular and monotone;
4. does not preserve a connection-compatible Hermitian or positive-definite fibre metric, nor stay in the structure group even when the connection coefficient is skew-Hermitian;
5. gives nonidentity holonomy around a smooth contractible circle for a flat connection, with defect of order \(r^\alpha\) as the radius \(r\downarrow0\);
6. for a constant-curvature connection, gives a circle holonomy whose leading defect is of order \(r^{\alpha+1}\) rather than the classical area order \(r^2\);
7. therefore admits no single local curvature scaling that both vanishes for flat connections and recovers ordinary curvature for curved ones. Consequently, no ordinary curvature 2-form satisfying a Bianchi identity can be reconstructed from these holonomies without additional data.

At \(\alpha=1\) every obstruction disappears and the ordinary theory is recovered. A general convolution-kernel theorem shows that, among linear Volterra transports with constant connection coefficient, the cocycle law forces the kernel to be constant—equivalently, up to a scale factor, ordinary first-order differentiation. All theorems below are proved here; classical background is separated in `references_source.md`.

---

## 1. Conventions, function spaces and the fractional transport equation

### 1.1 Conventions along a path

Let \(G\) be a finite-dimensional Lie group with a faithful representation \(\rho:G\to \mathrm{GL}_d(\mathbb K)\), where \(\mathbb K=\mathbb R\) or \(\mathbb C\). Let \(P\to M\) be a smooth principal \(G\)-bundle with connection, and let \(E=P\times_G\mathbb K^d\) be the associated vector bundle. Let
\[
  \gamma:[0,T]\longrightarrow M
\]
be a piecewise \(C^1\) path. Because \([0,T]\) is contractible, the pullback \(\gamma^*P\to[0,T]\) admits a smooth frame along \(\gamma\). In such a frame let \(A(t)\in\mathrm{Mat}_d(\mathbb K)\), \(t\in[0,T]\), be the connection coefficient evaluated on \(\dot\gamma(t)\). For a section \(\mathcal V(t)=e(t)v(t)\) along \(\gamma\), where \(e(t)\) denotes the frame and \(v(t)\in\mathbb K^d\) is the component column, we use the convention
\[
  \nabla_{\dot\gamma}\mathcal V=e(t)\bigl(\dot v(t)+A(t)v(t)\bigr).
\]
Under a time-dependent change of frame
\[
  e'(t)=e(t)g(t),\qquad g(t)\in G,\qquad g(0)=I,
\]
the components and the connection coefficient transform as
\[
  v'(t)=g(t)^{-1}v(t),\qquad
  A'(t)=g(t)^{-1}A(t)g(t)+g(t)^{-1}\dot g(t). \tag{1.1}
\]
For \(\alpha=1\) and \(\kappa=1\), the ordinary parallel transport matrix \(U(t)\) is the unique solution of
\[
  \dot U(t)+A(t)U(t)=0,\qquad U(0)=I. \tag{1.2}
\]
It obeys \(U'(t)=g(t)^{-1}U(t)g(0)\) under (1.1), and it preserves a compatible fibre metric.

Throughout, a subscript \(0+\) means that the lower endpoint of the fractional integral or derivative is the initial parameter \(0\) of the chosen parametrization. This lower endpoint is part of the definition and is not removable for \(\alpha<1\).

### 1.2 Caputo derivative and function spaces

For \(0<\alpha\le1\) and a function \(f\in AC([0,T];\mathbb K^d)\) or \(f\in AC([0,T];\mathrm{Mat}_d(\mathbb K))\), the Caputo derivative is
\[
  {}^C D_{0+}^{\alpha} f(t)
   =\frac{1}{\Gamma(1-\alpha)}
      \int_0^t (t-s)^{-\alpha} f'(s)\,ds,
   \qquad 0<t\le T, \tag{1.3}
\]
where \(\Gamma\) denotes Euler's gamma function. For \(\alpha=1\), \({}^C D_{0+}^{1}f=f'\). We write \(I_{0+}^{\alpha}\) for the Riemann–Liouville fractional integral
\[
  (I_{0+}^{\alpha}f)(t)=\frac{1}{\Gamma(\alpha)}
   \int_0^t (t-s)^{\alpha-1}f(s)\,ds. \tag{1.4}
\]
For (1.3) we take \(f\) absolutely continuous on compact subintervals of \((0,T]\) and require \(s\mapsto(t-s)^{-\alpha}f'(s)\) to be integrable on \((0,t)\) (for instance \(f\in AC[0,T]\)); the matrix case is componentwise.

We allow \(A\in L^\infty([0,T];\mathrm{Mat}_d(\mathbb K))\) (or piecewise continuous), \(T>0\), and impose the initial condition \(U(0)=I\).

### 1.3 Definition of Caputo fractional parallel transport

**Definition 1.1 (Caputo transport).** Let \(0<\alpha<1\) and \(\kappa>0\). The Caputo fractional parallel transport matrix along \(\gamma\) in a chosen frame is the solution \(U=U_{\gamma,\alpha,\kappa}\) of
\[
  {}^C D_{0+}^{\alpha}U(t)=-\kappa A(t)U(t),\qquad 0<t\le T,
  \qquad U(0)=I. \tag{1.5}
\]
It is equivalently defined by the Volterra integral equation
\[
  U(t)=I-\frac{\kappa}{\Gamma(\alpha)}
   \int_0^t (t-s)^{\alpha-1}A(s)U(s)\,ds,\qquad 0\le t\le T. \tag{1.6}
\]
For \(\alpha=1\) we take \(\kappa=1\), so (1.5) is (1.2).

Dimensions: if \(t\) has dimension of time or length \(L\), then \({}^C D_{0+}^{\alpha}\) has dimension \(L^{-\alpha}\) and \(A(t)\) has dimension \(L^{-1}\). Hence the dimension of \(\kappa\) is \(L^{1-\alpha}\). The value \(\kappa=1\) is used in computations only after choosing dimensionless units; all counterexamples hold for every fixed \(\kappa>0\).

### 1.4 Existence, uniqueness and Picard series

**Proposition 1.2 (Volterra well-posedness).** Let \(0<\alpha<1\), \(\kappa>0\), \(A\in L^\infty([0,T];\mathrm{Mat}_d(\mathbb K))\) and \(M=\|A\|_{L^\infty([0,T])}\). Then (1.6) has a unique solution \(U\in C([0,T];\mathrm{Mat}_d(\mathbb K))\). It is given by the uniformly convergent Picard series
\[
  U(t)=I+\sum_{n=1}^{\infty}(-\kappa)^n
  \int_{0\le s_n\le\cdots\le s_1\le t}
  \prod_{j=1}^{n}\frac{(s_{j-1}-s_j)^{\alpha-1}}{\Gamma(\alpha)}
   A(s_1)\cdots A(s_n)\,ds_n\cdots ds_1, \tag{1.7}
\]
where \(s_0=t\), and satisfies the bound
\[
  \|U(t)\|\le \sum_{n=0}^{\infty}\frac{(\kappa M t^\alpha)^n}{\Gamma(n\alpha+1)}. \tag{1.8}
\]
In all the smooth or piecewise-constant cases used below, \(U\) is absolutely continuous on compact subintervals of \((0,T]\), and then it solves the Caputo problem (1.5) in the classical sense; for general \(A\in L^\infty\), (1.6) is the integral (weak) formulation.

*Proof.* Set \(U_0(t)=I\) and
\[
  U_{n+1}(t)=I-\kappa I_{0+}^{\alpha}(AU_n)(t).
\]
Write \(V_n=U_n-U_{n-1}\) for \(n\ge1\). Then \(V_1(t)=-\kappa I_{0+}^{\alpha}A(t)\), and
\(V_{n+1}=-\kappa I_{0+}^{\alpha}(AV_n)\). The identity
\[
  I_{0+}^{\alpha}\left(\frac{t^{\beta}}{\Gamma(\beta+1)}\right)
   =\frac{t^{\alpha+\beta}}{\Gamma(\alpha+\beta+1)}
\]
and induction give
\[
  \|V_n(t)\|\le \frac{\kappa^n M^n t^{n\alpha}}{\Gamma(n\alpha+1)}.
\]
Since the Mittag–Leffler series \(\sum_{n\ge0}z^n/\Gamma(n\alpha+1)\) converges for every \(z\), the sum \(\sum_n V_n\) converges uniformly on \([0,T]\); partial sums telescope to a continuous solution of (1.6), and (1.8) follows. If \(W\) is the difference of two solutions, iteration of \(W=-\kappa I^\alpha(AW)\) gives
\(\|W(t)\|\le C(\kappa M T^\alpha)^n/\Gamma(n\alpha+1)\to0\), so \(W=0\). Finally, (1.6) writes \(U-I=-\kappa I_{0+}^{\alpha}(AU)\). Whenever \(U\) is absolutely continuous on compact subintervals of \((0,T]\), the standard identity \({}^C D_{0+}^{\alpha}f=D_{\mathrm{RL},0+}^{\alpha}(f-f(0))\) and \(D_{\mathrm{RL},0+}^{\alpha}I_{0+}^{\alpha}g=g\) (for continuous \(g=AU\)) yield (1.5). \(\square\)

### 1.5 Constant coefficient and Mittag–Leffler

Let
\[
  E_\alpha(z)=\sum_{n=0}^{\infty}\frac{z^n}{\Gamma(\alpha n+1)}
\]
be the Mittag–Leffler function. For constant \(A(t)\equiv A_0\) and \(0<\alpha<1\), termwise application of \(I_{0+}^{\alpha}\) to the entire power series gives
\[
  U(t)=E_\alpha(-\kappa t^\alpha A_0)
      =\sum_{n=0}^{\infty}\frac{(-\kappa t^\alpha)^n}{\Gamma(\alpha n+1)}A_0^n. \tag{1.9}
\]
For \(\alpha=1\), \(E_1(z)=e^z\) and (1.9) reduces to \(e^{-\kappa tA_0}\).

---

## 2. Two elementary lemmas

**Lemma 2.1 (semigroup failure of Mittag–Leffler functions).** Let \(0<\alpha<1\) and \(z_0\ne0\). Then
\[
  f(t)=E_\alpha(z_0 t^\alpha),\qquad t\ge0,
\]
does not satisfy \(f(t+s)=f(t)f(s)\) for all \(t,s\ge0\). More precisely, for sufficiently small \(t>0\),
\[
  E_\alpha\bigl(z_0(2t)^\alpha\bigr)
   \ne E_\alpha(z_0t^\alpha)^2. \tag{2.1}
\]
The same statement holds for \(z_0=-\kappa a\), \(a\ne0\), \(\kappa>0\).

*Proof.* Suppose \(f(t+s)=f(t)f(s)\) for all \(t,s\ge0\). The function \(f\) is entire in \(z_0t^\alpha\) and continuous on \([0,\infty)\), with \(f(0)=1\). Moreover \(f\) is real-analytic on \((0,\infty)\). The only continuous solutions of the Cauchy equation \(f(t+s)=f(t)f(s)\) on \((0,\infty)\), with \(f(0)=1\) and \(f\not\equiv0\), are \(f(t)=e^{ct}\). (Equivalently, \(\log f(t)\) is continuous and additive on a neighborhood of \(0\) and hence linear.) Near \(t=0\),
\[
  E_\alpha(z_0t^\alpha)=1+\frac{z_0}{\Gamma(\alpha+1)}t^\alpha
     +O(t^{2\alpha}),
  \qquad e^{ct}=1+ct+O(t^2). \tag{2.2}
\]
If \(c\ne0\), the ratio \([E_\alpha(z_0t^\alpha)-1]/[e^{ct}-1]\) behaves like
\((z_0/(c\Gamma(\alpha+1)))t^{\alpha-1}\to\pm\infty\) as \(t\downarrow0\), because \(\alpha-1<0\); hence they cannot be equal. If \(c=0\), the right side is \(1\) while the left differs from \(1\) at order \(t^\alpha\). Thus no \(c\) works. The last assertion follows by taking \(z_0=-\kappa a\). \(\square\)

*Remark.* The local expansion of the difference in (2.1) is
\[
  E_\alpha(z_0(2t)^\alpha)-E_\alpha(z_0t^\alpha)^2
   =\frac{z_0(2^\alpha-2)}{\Gamma(\alpha+1)}t^\alpha+O(t^{2\alpha}), \tag{2.3}
\]
whose coefficient is nonzero because \(2^\alpha\ne2\) for \(0<\alpha<1\).

**Lemma 2.2 (gamma ratio).** For \(0<\alpha<1\),
\[
  1<\frac{\Gamma(2\alpha+1)}{\Gamma(\alpha+1)^2}<2. \tag{2.4}
\]

*Proof.* Put \(R(\alpha)=\Gamma(2\alpha+1)/\Gamma(\alpha+1)^2\). Then
\[
  \frac{d}{d\alpha}\log R(\alpha)
   =2\psi(2\alpha+1)-2\psi(\alpha+1)>0,
\]
because the digamma function \(\psi\) is strictly increasing on \((0,\infty)\) and \(2\alpha+1>\alpha+1\). Hence \(R\) is strictly increasing for \(\alpha>0\). Its endpoint values are \(R(0)=1\) and \(R(1)=\Gamma(3)/\Gamma(2)^2=2\). Thus (2.4) holds. \(\square\)

---

## 3. No-go theorems

### 3.1 Path-groupoid cocycle failure

**Theorem 3.1 (cocycle obstruction).** Let \(0<\alpha<1\), \(\kappa>0\), and let \(a\in\mathbb C\setminus\{0\}\) be a constant connection coefficient along a straight segment in a trivial real or complex line bundle. For \(t,s>0\), let \(U_{\mathrm{dir}}(t+s)\) be the transport obtained by solving (1.5) once on \([0,t+s]\) with coefficient \(a\), and let \(U_{\mathrm{concat}}(t,s)\) be the product obtained by re-anchoring the fractional problem at the junction:
\[
  U_{\mathrm{concat}}(t,s)=E_\alpha(-\kappa a s^\alpha)
      E_\alpha(-\kappa a t^\alpha).
\]
Then, for sufficiently small \(t>0\) with \(s=t\),
\[
  U_{\mathrm{dir}}(2t)=E_\alpha(-\kappa a(2t)^\alpha)
   \ne E_\alpha(-\kappa a t^\alpha)^2
   =U_{\mathrm{concat}}(t,t). \tag{3.1}
\]
Hence the Caputo transport is not a path-groupoid representation, even in a flat abelian line bundle with constant connection coefficient.

*Proof.* For constant \(A=a\), (1.9) gives \(U_{\mathrm{dir}}(\tau)=E_\alpha(-\kappa a\tau^\alpha)\). Apply Lemma 2.1 (or the local expansion (2.3)) with \(z_0=-\kappa a\). \(\square\)

Thus there is no way to regard the family of maps \(U_{\gamma,\alpha,\kappa}\) as a functor on the path groupoid in the ordinary sense. The failure already occurs at the first nontrivial concatenation of straight segments.

### 3.2 Characterization of admissible convolution kernels

The following result shows that adding a general scalar convolution kernel cannot repair the cocycle law either.

**Theorem 3.2 (only constant kernels give a semigroup).** Let \(k\in L^1_{\mathrm{loc}}([0,\infty),\mathbb C)\) be of exponential order, let \(a\ne0\), \(\kappa>0\), and let \(u\) be the unique continuous solution of
\[
  u(t)=1-\kappa a(k*u)(t),\qquad t\ge0, \tag{3.2}
\]
where \((k*u)(t)=\int_0^t k(t-s)u(s)\,ds\). If
\[
  u(t+s)=u(t)u(s)\qquad\text{for all }t,s\ge0, \tag{3.3}
\]
then \(k\) is constant almost everywhere. Conversely, if \(k\equiv c_0\) is constant, then \(u(t)=e^{-\kappa a c_0 t}\) and (3.3) holds.

*Proof.* Take the Laplace transform of (3.2) for \(\operatorname{Re}s\) sufficiently large (legitimate because \(k\) of exponential order makes \(u\) of exponential order by a Gronwall estimate on (3.2), and \(u\ne0\) since \(u(0)=1\)):
\[
  \widehat u(s)=\frac1s-\kappa a\widehat k(s)\widehat u(s),
  \qquad\text{so}\qquad
  \frac{1}{\widehat u(s)}=s\bigl(1+\kappa a\widehat k(s)\bigr). \tag{3.4}
\]
By (3.3) and continuity, \(u(t)=e^{ct}\) for some \(c\in\mathbb C\), hence \(\widehat u(s)=1/(s-c)\). Equating with (3.4) yields
\[
  s\bigl(1+\kappa a\widehat k(s)\bigr)=s-c,
  \qquad\text{so}\qquad
  \kappa a\widehat k(s)=-\frac{c}{s}. \tag{3.5}
\]
Uniqueness of the Laplace transform gives \(k(t)=-c/(\kappa a)\) almost everywhere. Conversely, constant \(k=c_0\) reduces (3.2) to \(u'= -\kappa a c_0 u\). \(\square\)

For the Caputo kernel \(k_\alpha(t)=t^{\alpha-1}/\Gamma(\alpha)\) one has \(k_\alpha\) constant almost everywhere exactly when \(\alpha=1\). Thus among this whole class of power-kernel fractional transports, the cocycle property singles out ordinary first-order parallel transport (up to a scale factor \(\kappa c_0\)).

### 3.3 Gauge covariance failure

**Theorem 3.3 (time-dependent gauge non-covariance).** Let \(0<\alpha<1\), \(\kappa>0\), and let \(g(t)=\exp(tX)\) with \(X\in\mathrm{Mat}_d(\mathbb K)\), \(X\ne0\), and \(g(0)=I\). Start with the flat connection coefficient \(A(t)\equiv0\) in a frame along a segment. Its fractional transport is \(U(t)=I\). In the gauge-transformed frame \(e'(t)=e(t)g(t)\), the connection coefficient is \(A'(t)=X\), and the fractional transport matrix is
\[
  U'_{\mathrm{actual}}(t)=E_\alpha(-\kappa X t^\alpha). \tag{3.6}
\]
The physical transformation of the original transport matrix would be
\[
  U'_{\mathrm{phys}}(t)=g(t)^{-1}U(t)g(0)=e^{-tX}. \tag{3.7}
\]
These agree for all \(t\) if and only if \(X=0\). In particular, for scalar \(X=\lambda\ne0\),
\[
  E_\alpha(-\kappa\lambda t^\alpha)
   =1-\frac{\kappa\lambda}{\Gamma(\alpha+1)}t^\alpha+O(t^{2\alpha}),
  \qquad
  e^{-\lambda t}=1-\lambda t+O(t^2), \tag{3.8}
\]
which differ for every sufficiently small \(t>0\). Constant gauge transformations \(g\in G\) do act by conjugation, \(U\mapsto g^{-1}Ug\), because \(A\mapsto g^{-1}Ag\); the obstruction is specifically to time-dependent gauge transformations.

*Proof.* Formula (1.1) with \(A=0\) gives \(A'=g^{-1}\dot g=X\) since \(g^{-1}g=I\) and \(g^{-1}\dot g=X\). The constant-coefficient solution is (3.6). The physical matrix follows from (1.1): if \(v(t)=U(t)v_0\) in the old frame, then in the new frame \(v'(t)=g(t)^{-1}v(t)=g(t)^{-1}U(t)g(0)v'(0)\). Comparing (3.6) and (3.7) near \(t=0\) as in (3.8) proves the claim. \(\square\)

### 3.4 Parametrization and speed dependence

**Theorem 3.4 (failure of reparametrization invariance).** Let \(0<\alpha<1\), \(\kappa>0\), \(L>0\), and let the trivial line bundle over \(\mathbb R\) carry the connection coefficient \(A_{\lambda}=\lambda\,dx\), \(\lambda\in\mathbb R\). For \(c\in(-1,1)\) define the strictly increasing \(C^\infty\) map
\[
  \varphi_c(t)=t+c\,t(1-t),\qquad 0\le t\le1,
\]
so \(\varphi_c(0)=0,\varphi_c(1)=1\) and \(\varphi_c'(t)=1+c-2ct>0\). For each \(c\), consider the regular parametrization of the same oriented geometric segment from \(0\) to \(L\):
\[
  \gamma_{c}(t)=L\varphi_c(t),\qquad 0\le t\le1.
\]
Let \(U_{\lambda,c}(1)\) be the Caputo transport (1.5) along \(\gamma_c\). Then \(U_{\lambda,c}(1)\) is real-analytic in \(\lambda\) near \(0\), and
\[
  \left.\frac{\partial}{\partial\lambda}U_{\lambda,c}(1)\right|_{\lambda=0}
   =-\frac{\kappa L}{\Gamma(\alpha+1)}
      \left(1+c\,\frac{\alpha-1}{\alpha+1}\right). \tag{3.9}
\]
Consequently, if \(c_1\ne c_2\) in \((-1,1)\), then for every sufficiently small nonzero \(\lambda\),
\[
  U_{\lambda,c_1}(1)\ne U_{\lambda,c_2}(1). \tag{3.10}
\]
In particular, the fractional transport depends on the regular parametrization of a fixed geometric curve. At \(\alpha=1\), the factor \((\alpha-1)/(\alpha+1)\) vanishes and the classical transport depends only on the endpoints.

*Proof.* The pullback coefficient is
\(A_c(t)=\lambda \dot\gamma_c(t)=\lambda L(1+c-2ct)\). By (1.7), \(U_{\lambda,c}(1)\) is an entire power series in \(\lambda\) (the \(n\)-th term has factor \(\lambda^n\)). Its first variation is the first Picard term evaluated at \(t=1\):
\[
  -\frac{\kappa}{\Gamma(\alpha)}
   \int_0^1(1-s)^{\alpha-1}\lambda L(1+c-2cs)\,ds.
\]
Using
\[
  \int_0^1(1-s)^{\alpha-1}ds=\frac1\alpha,\qquad
  \int_0^1s(1-s)^{\alpha-1}ds=\frac{1}{\alpha(\alpha+1)},
\]
this equals (3.9). The prefactors of \(c_1\) and \(c_2\) differ whenever
\(c_1\ne c_2\) and \(\alpha<1\); by analyticity in \(\lambda\), the two functions differ for all sufficiently small nonzero \(\lambda\). \(\square\)

### 3.5 Fibre-metric compatibility, reversibility and structure-group failure

**Theorem 3.5 (unitarity and reversal).** Suppose \(E\) has a positive-definite Hermitian fibre metric and the connection is metric compatible. In an orthonormal frame along a path this means \(A(t)^*=-A(t)\). Let \(0<\alpha<1\), \(\kappa>0\), and assume \(A(t)=X\) is constant with \(X^*=-X\) and \(X\ne0\). Then:

1. **Metric/unitarity failure:**
   \[
     U(t)^*U(t)
      =I+\left(\frac{2}{\Gamma(2\alpha+1)}
          -\frac{1}{\Gamma(\alpha+1)^2}\right)\kappa^2t^{2\alpha}X^2
        +O(t^{3\alpha})\ne I \tag{3.11}
   \]
   for all sufficiently small \(t>0\).
2. **Reversal failure:** Along the reversed path, the coefficient is \(-X\), so
   \[
     U_{\mathrm{rev}}(t)=E_\alpha(+\kappa t^\alpha X),\qquad
     U_{\mathrm{rev}}(t)U(t)
      =I+\left(\frac{2}{\Gamma(2\alpha+1)}
          -\frac{1}{\Gamma(\alpha+1)^2}\right)\kappa^2t^{2\alpha}X^2
        +O(t^{3\alpha})\ne I. \tag{3.12}
   \]
   Thus fractional transport along a reversed path is not the inverse of the forward transport.
3. **Structure-group failure in SU(2):** Let \(X=i\theta\sigma_3\) with \(\theta\ne0\) and \(\sigma_3=\operatorname{diag}(1,-1)\). Then \(X\in\mathfrak{su}(2)\), but
   \[
     \det U(t)=E_\alpha(-i\kappa\theta t^\alpha)E_\alpha(+i\kappa\theta t^\alpha)\ne1
   \]
   for all sufficiently small \(t>0\); moreover \(|E_\alpha(i\kappa\theta t^\alpha)|\ne1\). Hence the fractional transport leaves both \(\mathrm{SU}(2)\) and \(\mathrm{U}(2)\).

*Proof.* Set \(z=\kappa t^\alpha\). Expanding (1.9),
\[
  U=I-\frac{zX}{\Gamma(\alpha+1)}
       +\frac{z^2X^2}{\Gamma(2\alpha+1)}+O(z^3).
\]
Because \(X^*=-X\), one has \((X^2)^*=(-X)^2=X^2\), while \((zX/\Gamma(\alpha+1))^*=zX/\Gamma(\alpha+1)\). Multiplication gives
\[
  U^*U=I+z^2X^2\left(\frac{2}{\Gamma(2\alpha+1)}
          -\frac{1}{\Gamma(\alpha+1)^2}\right)+O(z^3).
\]
By Lemma 2.2, the constant
\[
  c_\alpha:=\frac{2}{\Gamma(2\alpha+1)}-\frac{1}{\Gamma(\alpha+1)^2}
  =\frac{2-R(\alpha)}{\Gamma(2\alpha+1)}>0. \tag{3.13}
\]
For a nonzero skew-Hermitian \(X\), \(X^2=-X^*X\) is nonzero and negative semidefinite, so \(U^*U-I\) is nonzero for small \(t>0\). This proves (3.11). The expansion for the reversed path is identical with \(X\) replaced by \(-X\), giving (3.12). For \(X=i\theta\sigma_3\), the eigenvalues of \(X\) are \(\pm i\theta\), so \(U(t)\) is unitarily equivalent to
\(\operatorname{diag}(E_\alpha(-i\kappa\theta t^\alpha),E_\alpha(i\kappa\theta t^\alpha))\), whose determinant is the product in the display of item 3 and is not \(1\) for small \(t>0\). \(\square\)

**Proposition 3.6 (nonabelian SU(2) concatenation).** Let \(X,Y\in\mathfrak{su}(2)\) with \(X\ne0\) (the condition \(XY\ne YX\) is inessential for (3.14); it only makes the example below genuinely non-abelian); for example, with the Pauli matrices \(\sigma_1,\sigma_3\), take \(X=i\theta\sigma_3\), \(Y=i\theta\sigma_1\). Along \([0,1]\) let the pullback connection coefficient be \(A(t)=\lambda X\) on \((0,1/2]\) and \(A(t)=\lambda Y\) on \((1/2,1]\), with \(\lambda\in\mathbb R\). Let \(U_\lambda(1)\) be the direct solution of (1.5) on \([0,1]\), and let
\[
  U_{\lambda,\mathrm{concat}}
   =E_\alpha(-\kappa\lambda 2^{-\alpha}Y)\,
     E_\alpha(-\kappa\lambda 2^{-\alpha}X)
\]
be the re-anchored concatenation of the two half-interval transports. Then
\[
  \left.\frac{\partial}{\partial\lambda}
    \bigl(U_\lambda(1)-U_{\lambda,\mathrm{concat}}\bigr)
   \right|_{\lambda=0}
   =-\frac{\kappa}{\Gamma(\alpha+1)}
      \bigl(1-2^{1-\alpha}\bigr)X \ne0 \tag{3.14}
\]
for \(0<\alpha<1\). Hence direct and concatenated fractional transports differ for small nonzero \(\lambda\).

*Proof.* The first Picard term on \([0,1]\) is
\[
  -\frac{\kappa}{\Gamma(\alpha)}
  \left(
    \int_0^{1/2}(1-s)^{\alpha-1}ds\,X
   +\int_{1/2}^{1}(1-s)^{\alpha-1}ds\,Y
  \right)\lambda
  =-\frac{\kappa\lambda}{\Gamma(\alpha+1)}
    \bigl((1-2^{-\alpha})X+2^{-\alpha}Y\bigr).
\]
The product of the two re-anchored half-interval transports vanishes to first order in \(\lambda\) with coefficient
\(-\kappa\lambda2^{-\alpha}(X+Y)/\Gamma(\alpha+1)\). Subtracting gives (3.14). Since \(2^{1-\alpha}>1\) for \(\alpha<1\) and \(X\ne0\), the derivative is nonzero. \(\square\)

---

## 4. Exact solvable geometric models

### 4.1 Flat bundles over \(S^1\) and the flat torus

**Proposition 4.1 (flat abelian holonomy formulas).**
1. Let \(S^1=\mathbb R/\mathbb Z\) and let \(a\in\mathbb C\). On the trivial complex line bundle over \(S^1\) take the connection \(a\,dt\) in the global coordinate \(t\bmod1\). For one traversal \(\gamma(t)=t\), \(0\le t\le1\), the transport coefficient is constant \(A(t)=a\), and
   \[
     U_{\alpha,\kappa}=E_\alpha(-\kappa a). \tag{4.1}
   \]
   For \(\alpha=1,\kappa=1\) this is the ordinary holonomy \(e^{-a}\).
2. Let \(T^2_{L_1,L_2}=\mathbb R^2/(L_1\mathbb Z\times L_2\mathbb Z)\) and let
   \(A=a_1dx_1+a_2dx_2\) be a constant closed \(1\)-form. Along the geodesic loop
   \(\gamma_{m,n}(t)=(mL_1t,nL_2t)\), \(0\le t\le1\), with \((m,n)\in\mathbb Z^2\setminus\{(0,0)\}\),
   \[
     U_{\alpha,\kappa}(\gamma_{m,n})
      =E_\alpha\!\left(-\kappa(ma_1L_1+na_2L_2)\right). \tag{4.2}
   \]
   For \(\alpha=1,\kappa=1\) this is \(\exp(-(ma_1L_1+na_2L_2))\), independent of parametrization and additive in \((m,n)\). For \(0<\alpha<1\), rescaling the same traversal from parameter interval \([0,1]\) to \([0,c]\) (\(c>0\)) changes the coefficient to \(\Lambda/c\) and the duration to \(c\), hence changes (4.2) to
   \[
     E_\alpha\!\left(-\kappa\Lambda\,c^{\alpha-1}\right),
     \qquad \Lambda:=ma_1L_1+na_2L_2. \tag{4.2a}
   \]
   Thus the value depends on the parameter speed when \(\Lambda\ne0\). Concatenation fails as well: for suitable traversal durations, direct and re-anchored propagation differ by Theorem 3.1, so (4.2) cannot define a multiplicative holonomy representation compatible with concatenation.

*Proof.* In both cases the pullback coefficient is constant, equal respectively to \(a\) and \(\Lambda=ma_1L_1+na_2L_2\), so (1.9) gives the formulas. The rescaled interval has coefficient \(\Lambda/c\) and duration \(c\), giving (4.2a); nonmultiplicativity for general durations is exactly Theorem 3.1. \(\square\)

### 4.2 A flat connection with nonidentity fractional holonomy around a smooth contractible circle

**Proposition 4.2 (order-\(r^\alpha\) flat holonomy defect).** Work on \(M=\mathbb R^2\) with its Euclidean metric and the trivial complex line bundle with connection
\[
  A_\lambda=\lambda\,dx,\qquad \lambda\in\mathbb R\setminus\{0\}. \tag{4.3}
\]
Its curvature is zero. Let \(\gamma_r\) be the circle of radius \(r>0\), centred at the origin, oriented counterclockwise and parametrized by arc length \(s\in[0,2\pi r]\):
\[
  \gamma_r(s)=\bigl(r\cos(s/r),\,r\sin(s/r)\bigr). \tag{4.4}
\]
Then for \(0<\alpha<1\), with \(J_\alpha\) defined below, one has \(J_\alpha<0\), and as \(r\downarrow0\),
\[
  U_{\gamma_r,\alpha,\kappa}(2\pi r)
   =1+\frac{\kappa\lambda}{\Gamma(\alpha)}J_\alpha\,r^\alpha
     +O(r^{2\alpha}),
  \qquad
  J_\alpha=\int_0^{2\pi}(2\pi-\tau)^{\alpha-1}\sin\tau\,d\tau<0. \tag{4.5}
\]
In particular, for every sufficiently small \(r>0\),
\[
  U_{\gamma_r,\alpha,\kappa}(2\pi r)\ne1. \tag{4.6}
\]
For \(\alpha=1,\kappa=1\), the ordinary holonomy is \(e^{-\lambda\oint_{\gamma_r}dx}=1\) exactly for every \(r>0\).

*Proof.* Along \(\gamma_r\), \(dx/ds=-\sin(s/r)\), so the pullback coefficient is
\(A(s)=-\lambda\sin(s/r)\), with \(|A(s)|\le|\lambda|\). By the Picard bound (1.7)--(1.8), the sum of all terms of order \(n\ge2\) in the Picard series is bounded by
\[
  \sum_{n=2}^\infty
   \frac{(\kappa|\lambda|(2\pi r)^\alpha)^n}{\Gamma(n\alpha+1)}
   =O(r^{2\alpha})\qquad(r\downarrow0). \tag{4.7}
\]
The first Picard term at \(s=2\pi r\) is
\[
  -\frac{\kappa}{\Gamma(\alpha)}
   \int_0^{2\pi r}(2\pi r-s)^{\alpha-1}\bigl[-\lambda\sin(s/r)\bigr]ds.
\]
Substituting \(s=r\tau\), \(ds=r\,d\tau\), gives
\[
  +\frac{\kappa\lambda}{\Gamma(\alpha)}r^\alpha J_\alpha,
  \qquad J_\alpha=\int_0^{2\pi}(2\pi-\tau)^{\alpha-1}\sin\tau\,d\tau.
\]
To determine its sign, substitute \(u=2\pi-\tau\):
\[
  J_\alpha=-\int_0^{2\pi}u^{\alpha-1}\sin u\,du.
\]
Pair \(u\in(0,\pi)\) with \(u+\pi\in(\pi,2\pi)\):
\[
  \int_0^{2\pi}u^{\alpha-1}\sin u\,du
  =\int_0^\pi \sin u\left[u^{\alpha-1}-(u+\pi)^{\alpha-1}\right]du>0,
\]
because \(0<\alpha<1\) implies \(\alpha-1<0\) and hence \(u^{\alpha-1}>(u+\pi)^{\alpha-1}\). Thus \(J_\alpha<0\) and (4.5) follows. Since the leading coefficient is nonzero and the remainder is \(O(r^{2\alpha})=o(r^\alpha)\), (4.6) holds for small \(r\). At \(\alpha=1\), \(\oint dx=0\), and the classical transport is the identity. \(\square\)

This is a direct counterexample to "flatness implies trivial holonomy around contractible loops": the defect is nonlocal, depends on the anchor and parametrization, and decays only like \(r^\alpha\), slower than the classical area scale \(r^2\).

### 4.3 Constant curvature: an exact circle formula

**Proposition 4.3 (magnetic-circle formula and fractional area law).** On \(M=\mathbb R^2\) with trivial complex line bundle, take the \(U(1)\) connection
\[
  A_B=\frac B2\,(-y\,dx+x\,dy),\qquad B\in\mathbb R\setminus\{0\}, \tag{4.8}
\]
with curvature \(F=dA_B=B\,dx\wedge dy\). Let \(\gamma_r\) be the counterclockwise circle of radius \(r\) parametrized by arc length \(s\in[0,2\pi r]\). Then the pullback coefficient is constant,
\[
  A_B(\dot\gamma_r)=\frac B2\left(-y\frac{dx}{ds}+x\frac{dy}{ds}\right)
   =\frac{Br}{2}, \tag{4.9}
\]
and hence, exactly,
\[
  U_{\gamma_r,\alpha,\kappa}(2\pi r)
   =E_\alpha\!\left(-\kappa\,\frac{Br}{2}(2\pi r)^\alpha\right)
   =E_\alpha\!\left(-\kappa B\,2^{\alpha-1}\pi^\alpha r^{\alpha+1}\right). \tag{4.10}
\]
In particular, as \(r\downarrow0\),
\[
  U_{\gamma_r,\alpha,\kappa}(2\pi r)
   =1-\frac{\kappa B\,2^{\alpha-1}\pi^\alpha}{\Gamma(\alpha+1)}r^{\alpha+1}
      +O(r^{2\alpha+2}). \tag{4.11}
\]
For \(\alpha=1,\kappa=1\), (4.10) is \(e^{-B\pi r^2}\), which reproduces the classical area law \(\exp(-\int_{\mathrm{disk}_r}F)=\exp(-B\pi r^2)\). For \(0<\alpha<1\), the leading scaling with radius is \(r^{\alpha+1}\), not \(r^2\).

*Proof.* Along \(\gamma_r(s)\), \(x=r\cos\theta\), \(y=r\sin\theta\), \(\theta=s/r\), so \(dx/ds=-\sin\theta\), \(dy/ds=\cos\theta\). Therefore
\(-y\,dx/ds+x\,dy/ds=r(\sin^2\theta+\cos^2\theta)=r\), giving (4.9). The duration is \(2\pi r\), and (1.9) yields (4.10). The expansion is the Taylor series of \(E_\alpha\) at zero. \(\square\)

### 4.4 Parametrization dependence on a fixed circle

**Proposition 4.4 (same circle, same interval, different transport).** Let \(A_B\) be as in (4.8), let \(r>0\), and let \(c\in(-1,1)\). Define the regular counterclockwise parametrization of the circle of radius \(r\) on \(0\le t\le1\) by
\[
  \theta_c(t)=2\pi\bigl(t+c\,t(1-t)\bigr),\qquad
  \gamma_{r,c}(t)=r(\cos\theta_c(t),\sin\theta_c(t)). \tag{4.12}
\]
Let \(U_{r,c}(1)\) denote the Caputo transport along \(\gamma_{r,c}\) on \([0,1]\), with coefficient \(A_{r,c}(t)=A_B(\dot\gamma_{r,c}(t))\). Then
\[
  U_{r,c}(1)
   =1-\frac{\kappa B\pi r^2}{\Gamma(\alpha+1)}
      \left(1+c\,\frac{\alpha-1}{\alpha+1}\right)
     +O(r^4). \tag{4.13}
\]
Hence, for any \(c_1\ne c_2\in(-1,1)\) and all sufficiently small \(r>0\),
\[
  U_{r,c_1}(1)\ne U_{r,c_2}(1). \tag{4.14}
\]
All parametrizations in (4.12) are regular (\(\theta_c'(t)>0\) for \(|c|<1\)), trace the same oriented circle once, and have the same domain \([0,1]\).

*Proof.* Since \(A_B\) is rotationally symmetric, its pullback along \(\gamma_{r,c}\) is
\[
  A_{r,c}(t)=\frac B2 r^2\theta_c'(t)
   =B\pi r^2(1+c-2ct).
\]
The first Picard term at \(t=1\) is
\[
  -\frac{\kappa}{\Gamma(\alpha)}
   \int_0^1(1-t)^{\alpha-1}B\pi r^2(1+c-2ct)\,dt
  =-\frac{\kappa B\pi r^2}{\Gamma(\alpha+1)}
     \left(1+c\,\frac{\alpha-1}{\alpha+1}\right).
\]
All higher Picard terms contain at least two factors of \(A_{r,c}\), hence are \(O(r^4)\) uniformly in \(c\in[-1+\varepsilon,1-\varepsilon]\). This gives (4.13), and the brackets for \(c_1\) and \(c_2\) differ because \(\alpha\ne1\). \(\square\)

---

## 5. No fractional curvature tensor and no Bianchi identity from holonomy

Classically the curvature \(F\) can be recovered from parallel transport around shrinking loops: in an orthonormal frame and suitable coordinates, the holonomy defect is quadratic in the loop size and its leading coefficient is the curvature tensor. Bianchi's identity is then a differential consequence of the connection and its curvature.

**Theorem 5.1 (no single curvature scaling for \(0<\alpha<1\)).** Let \(0<\alpha<1\) and fix \(\kappa>0\). Consider arc-length parametrized circles of radius \(r\downarrow0\) in \(\mathbb R^2\). There is no real exponent \(\beta\) such that the normalized holonomy defect
\[
  r^{-\beta}\bigl(U_{\gamma_r,\alpha,\kappa}-1\bigr) \tag{5.1}
\]
has both of the following properties:
1. its limit as \(r\downarrow0\) vanishes for every flat connection;
2. its limit is a nonzero scalar proportional to the curvature for the connection \(A_B\) of (4.8) with \(B\ne0\).

Indeed, for the flat connection \(A_\lambda=\lambda\,dx\) of Proposition 4.2,
\[
  U_{\gamma_r}-1\sim \frac{\kappa\lambda}{\Gamma(\alpha)}J_\alpha\,r^\alpha,
  \qquad J_\alpha\ne0, \tag{5.2}
\]
so property 1 forces \(\beta<\alpha\) (if \(\beta>\alpha\) the quotient diverges and if \(\beta=\alpha\) the limit is nonzero). For the constant-curvature connection \(A_B\) of Proposition 4.3,
\[
  U_{\gamma_r}-1\sim
   -\frac{\kappa B\,2^{\alpha-1}\pi^\alpha}{\Gamma(\alpha+1)}r^{\alpha+1}, \tag{5.3}
\]
so property 2 forces \(\beta=\alpha+1\). Since \(\alpha<\alpha+1\), the two requirements are incompatible.

*Proof.* This is immediate from (5.2), (5.3), and the behavior of \(r^{\alpha-\beta}\) and \(r^{\alpha+1-\beta}\) as \(r\downarrow0\). \(\square\)

**Corollary 5.2 (Bianchi obstruction).** For \(0<\alpha<1\), there is no extraction of a local curvature \(2\)-form \(F_\alpha\) from the Caputo transport \(U_{\gamma,\alpha,\kappa}\) by a single loop-size normalization that (i) assigns zero to flat connections and (ii) recovers the ordinary curvature of a constant-curvature \(U(1)\) connection. Without such a tensor \(F_\alpha\), neither the equation \(d_A F_\alpha=0\) nor a fractional Bianchi identity for it is a well-defined geometric identity. In terms of the normalised defect \(r^{-\beta}(U-1)\) the full list is: for \(\beta<\alpha\) both the flat and the curved limits vanish; for \(\beta=\alpha\) the flat limit is the nonzero constant \(\kappa\lambda J_\alpha/\Gamma(\alpha)\) while the curved limit vanishes; for \(\alpha<\beta<\alpha+1\) the flat defect diverges like \(r^{\alpha-\beta}\) while the curved one vanishes; for \(\beta=\alpha+1\) the flat defect diverges like \(r^{-1}\) while the curved one tends to \(-\kappa B2^{\alpha-1}\pi^\alpha/\Gamma(\alpha+1)\ne0\); and for \(\beta>\alpha+1\) both diverge.

*Remark.* This does not rule out that a modified construction involving, for example, the ordinary connection in the kernel, a renormalized subtraction of the path-dependent flat term, or additional directional data could produce a nonlocal curvature-like object. Such a construction would be a different definition and would have to be checked separately; see Section 8.

---

## 6. Sharpness at \(\alpha=1\), limiting behavior and orders above one

**Theorem 6.1 (sharp threshold).** For every \(0<\alpha<1\) and every \(\kappa>0\), the obstructions of Theorems 3.1, 3.3, 3.4, 3.5 and Propositions 3.6, 4.2, 4.3, 4.4 and Theorem 5.1 occur. At \(\alpha=1\) with \(\kappa=1\), all the following hold simultaneously:
\[
  \begin{aligned}
    &\text{(composition)} &&U_{0\to t+s}=U_{t\to t+s}\,U_{0\to t} &&\text{for ordinary parallel transport},\\
    &\text{gauge} &&U'(t)=g(t)^{-1}U(t)g(0)&&\text{under (1.1)},\\
    &\text{parametrization} &&U_{\gamma}=U_{\gamma\circ\varphi}&&\text{for increasing reparametrizations},\\
    &\text{metric} &&U(t)^*U(t)=I&&\text{for }A^*=-A,\\
    &\text{reversal} &&U_{\gamma^{-1}}(T-t)=U_\gamma(t)U_\gamma(T)^{-1}&&\text{for smooth paths},\\
    &\text{flat circles} &&U_{\gamma_r}=1&&\text{when }dA=0\text{ on a simply connected domain},\\
    &\text{curvature} &&U_{\gamma_r}-1=-B\pi r^2+O(r^4)&&\text{for (4.8), matching }e^{-B\pi r^2}.
  \end{aligned}
\]
Here \(U_{a\to b}\) denotes ordinary parallel transport from parameter \(a\) to \(b\) along the path. For time-dependent \(A(t)\), the anchored fundamental matrix \(U(t)=U_{0\to t}\) solving (1.2) does not satisfy \(U(t+s)=U(t)U(s)\) in general; the correct two-segment composition is \(U_{0\to t+s}=U_{t\to t+s}U_{0\to t}\), equivalently \(U_{t\to t+s}=U(t+s)U(t)^{-1}\). Counterexample: \(A(t)=t\) gives \(U(2)=e^{-2}\ne e^{-1}=U(1)^2\). Similarly the reversed transport obeys \(U_{\gamma^{-1}}(T-t)=U_\gamma(t)U_\gamma(T)^{-1}\) rather than \(U_\gamma(t)^{-1}\).

Moreover, as \(\alpha\uparrow1\), \(E_\alpha(z)\to e^z\) uniformly on compact subsets of \(\mathbb C\), and every leading defect coefficient above tends to zero or to its ordinary value:
\[
  1-2^{1-\alpha}\to0,\quad
  \frac{\alpha-1}{\alpha+1}\to0,\quad
  \frac{2}{\Gamma(2\alpha+1)}-\frac{1}{\Gamma(\alpha+1)^2}\to0,\quad
  J_\alpha\to0.
\]

*Proof.* The statements at \(\alpha=1\) are the standard properties of solutions of (1.2), recalled in Section 1.1; for the circle curvature formula, see Proposition 4.3. Continuity of the \(n\)-th coefficient \(1/\Gamma(n\alpha+1)\to1/n!\) gives uniform convergence on compact subsets; the listed limits are direct. \(\square\)

**Proposition 6.2 (orders \(\alpha>1\), brief remark).** Suppose \(1<\alpha<2\), \(\kappa>0\), and one adds the frequently used zero initial derivative \(U'(0)=0\) to the Caputo problem
\({}^C D_{0+}^{\alpha}U=-\kappa A(t)U\). For constant coefficient \(A(t)=A_0\), the solution of the resulting Volterra problem is again \(E_\alpha(-\kappa A_0t^\alpha)\). The same near-zero expansion shows that it cannot satisfy the cocycle law in \(t\) for any \(A_0\ne0\): an exponential \(e^{ct}\) has a linear term unless \(c=0\), while \(E_\alpha(-\kappa A_0t^\alpha)=I-\kappa A_0t^\alpha/\Gamma(\alpha+1)+O(t^{2\alpha})\) has no linear term and has a nonzero term of order \(t^\alpha\). Thus the threshold \(\alpha=1\) is not repaired by the standard zero second initial datum. A general analysis of nonzero \(U'(0)\), which is not canonically supplied by a connection, is left open.

*Proof.* For constant \(A_0\), the series (1.9) still solves the Caputo problem with \(U'(0)=0\) when \(1<\alpha<2\); the comparison with \(e^{ct}\) is as in Lemma 2.1, now with the linear term absent on the left and present on the right for \(c\ne0\). \(\square\)

---

## 7. Computational verification

The script `source_verification.py` (run with Python 3 and mpmath/numpy) checks the analytic formulas and solves the Volterra equation independently by product integration on a graded mesh. The saved output `source_verification_output.txt` records:

1. the Volterra product-integration solver against the exact Mittag–Leffler formula for constant coefficients (errors of order \(10^{-8}\) at \(N=1000\) graded nodes);
2. the semigroup defect \(E_\alpha(-2^\alpha)-E_\alpha(-1)^2\) for several \(\alpha\in(0,1)\), and its vanishing at \(\alpha=1\);
3. the unitarity defect \(|E_\alpha(iz)|^2\) and its agreement with the leading coefficient (3.13), together with \(1<R(\alpha)<2\);
4. the gauge defect \(E_\alpha(-t^\alpha)-e^{-t}\) at small \(t\);
5. the reparametrization derivative formula (3.9) and direct numerical transport for \(c=0\) and \(c=1/2\);
6. the flat-circle integral \(J_\alpha\) and convergence of the measured defect \(U-1\) to \(\frac{\kappa\lambda}{\Gamma(\alpha)}J_\alpha r^\alpha\) as \(r\downarrow0\);
7. the exact magnetic-circle formula (4.10), checked against the Volterra solver, and its \(r^{\alpha+1}\) scaling;
8. the circle-parametrization factor (4.13) for \(c=0\) and \(c=1/2\);
9. the gamma ratio monotonicity numerically.

The computations confirm the signs and constants in the theorem statements; they are not used as substitutes for the proofs.

---

## 8. Open points

1. **Modified fractional transports.** Can one define a nonlocal path transport that retains the cocycle law and gauge covariance by using a renormalized Caputo/Volterra equation, a parallel transport in an enlarged bundle (including memory variables or a connection on the path space), or a stochastic subordination picture? The no-go results here concern the natural Caputo replacement (1.5) and scalar convolution kernels; they do not classify all possible nonlocal path-groupoid representations.
2. **Directional nonlocal curvature.** A construction based on parallel transport over small *families* of paths rather than a single loop might extract a tensor after subtracting the flat path-dependent term. The required subtraction and its transformation law are not established here.
3. **Non-abelian higher-order terms.** We computed the first noncommuting Picard term in Proposition 3.6. A full classification of higher-order Magnus-type expansions for \(A(t)\in\mathfrak g\) (and the possible role of \(\alpha\)-dependent Lie series) remains open.
4. **Orders \(1<\alpha<2\) with nonzero \(U'(0)\).** A connection alone provides no canonical \(U'(0)\); one could investigate whether some \(\alpha\)-dependent choice of \(U'(0)\) restores selected properties, and what geometric data that choice would require.
5. **Riemann–Liouville and Hadamard variants.** We used the Caputo derivative because its constant functions are in the kernel. Riemann–Liouville or Hadamard transports have different boundary terms and singular behavior; whether any variant improves gauge or cocycle covariance is not addressed here.
6. **Regularity and horizons in infinite dimensions.** We considered finite-rank bundles. Infinite-dimensional bundles and projective limits would require separate operator-theoretic hypotheses.

---

## 9. Summary

The Caputo replacement of the parallel-transport ODE is definite and well posed for every continuous connection coefficient, but it is not a geometric connection operation. It destroys the path-groupoid law, gauge covariance under time-dependent frames, reparametrization invariance, metric compatibility and reversibility, and it creates a path-dependent flat holonomy whose scale is \(r^\alpha\). For constant curvature, circle holonomy scales as \(r^{\alpha+1}\), making a single local curvature reconstruction impossible. These obstructions hold for every \(0<\alpha<1\) and every positive scale and disappear only at \(\alpha=1\). The exact formulas on circles and tori provide sharp controlled tests for any proposed alternative.
