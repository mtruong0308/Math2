# Green-kernel sign change and constraint obstruction for fractional conformal Laplacians on flat and conformally flat tori

**Member:** `m3` — swarm `smy57rzgn` — direction `d8`  
**Status:** self-contained report; every exact statement is proved below and every symbolic/numerical check is reproduced by `verify.py` (saved output in `verify_output.txt`, ending in `ALL CHECKS PASSED`).

---

## 1. Result and relation to the archived open point

Part I of the fractional general-relativity findings volume (`.ultramath/smy3iinmw/m7/report.md`, Open point 2; also `results/fractional_general_relativity_findings.tex`, Open point 2) asks for Green-kernel positivity and constraint solvability for fractional conformal operators on **non-round and inhomogeneous slices**. The archived follow-up report `results/fractional_general_relativity_findings_iv/swarm_smy567602_m4/report.md` proved strict positivity of the exact Green kernel on the Riemannian cylinder \(S^n\times\mathbb R\), while `.../swarm_smy567602_m3/report.md` proved rigidity/non-uniqueness on the **round** sphere \(S^n\). Neither treats a closed non-round conformally flat slice.

This report settles a narrow, sharp counterexample in that open point: every globally conformally flat metric on a closed torus \(\mathbb T^n\), \(n\ge 2\), in the subcritical range \(0<s<n/2\). On these slices the conformal fractional Laplacian has a one-dimensional positive kernel, its normalized zero-mean (and its explicit conformal right-inverse) Green kernel changes sign, and the fractional constraint equation with any nonnegative nonzero source has no solution. Thus the spherical and cylindrical positivity results do not extend even to the simplest closed conformally flat non-round slices.

All notation and the conformal fractional operator \(P_s^g\) follow the archived Part I report, Section 1.3 (order \(2s\), covariance law (1.7), Euclidean normalization \(P_s^{\delta}=(-\Delta)^s\)). All new identities are proved in Sections 3–5.

### Main statements

Let \(n\ge 2\), \(0<s<n/2\), and let
\[
\mathbb T^n=\mathbb R^n/\mathbb Z^n,\qquad \delta=dx_1^2+\cdots+dx_n^2
\]
be the unit flat torus. Let \((-\Delta)^s\) be the spectral fractional Laplacian on \(\mathbb T^n\), with Fourier eigenvalues \((4\pi^2|k|^2)^s\), \(k\in\mathbb Z^n\). For \(z\in\mathbb R^n\setminus\mathbb Z^n\), write
\[
K_t(z):=\sum_{m\in\mathbb Z^n}(4\pi t)^{-n/2}e^{-|z+m|^2/(4t)}
      =\sum_{k\in\mathbb Z^n}e^{-4\pi^2|k|^2t}e^{2\pi i k\cdot z},\qquad t>0,
\tag{1.1}
\]
and define the zero-mean reduced Green kernel
\[
G_s^{(n)}(z):=\frac{1}{\Gamma(s)}
 \int_0^\infty t^{s-1}\bigl(K_t(z)-1\bigr)\,dt .
\tag{1.2}
\]
Equivalently, \(G_s^{(n)}(x,y)=G_s^{(n)}(x-y)\) as a distribution has Fourier expansion
\(\sum_{k\ne0}(4\pi^2|k|^2)^{-s}e^{2\pi i k\cdot(x-y)}\).

**Theorem A (flat-torus Green kernel).**
For every \(n\ge2\) and \(0<s<n/2\):

1. \(G_s^{(n)}\) is smooth off the diagonal and symmetric, satisfies
   \(\int_{\mathbb T^n}G_s^{(n)}(x-y)\,dy=0\) for every \(x\), and
   \[
   (-\Delta_x)^s G_s^{(n)}(x-y)=\delta_y(x)-1 .
   \tag{1.3}
   \]
2. Its diagonal singularity is
   \[
   G_s^{(n)}(z)=C_{n,s}|z|^{2s-n}+O(1),\qquad |z|\to0,
   \qquad
   C_{n,s}:=\frac{\Gamma\!\left(\frac{n}{2}-s\right)}
                      {4^s\pi^{n/2}\Gamma(s)}>0.
   \tag{1.4}
   \]
   Hence for every fixed \(x\in\mathbb T^n\), the kernel \(y\mapsto G_s^{(n)}(x-y)\) is strictly positive (indeed unbounded) for \(y\) sufficiently close to \(x\).
3. At the half-period \(h:=(\tfrac12,\ldots,\tfrac12)\in\mathbb T^n\),
   \[
   \boxed{\;
   G_s^{(n)}(h)
   =-\frac{1}{\Gamma(s)}
     \int_0^\infty t^{s-1}
       \Bigl(1-\theta_4\!\left(0,e^{-4\pi^2t}\right)^{\,n}\Bigr)\,dt<0,
   \;}
   \tag{1.5}
   \]
   where \(\theta_4(0,q)=\sum_{m\in\mathbb Z}(-1)^m q^{m^2}\) is the Jacobi theta function. Consequently \(G_s^{(n)}\) changes sign on \(\mathbb T^n\times\mathbb T^n\): it is positive near the diagonal and negative at every separation \(x-y\equiv h\).

**Theorem B (conformally flat torus metrics and fractional constraints).**
Keep \(n\ge2\), \(0<s<n/2\), and let \(u\in C^\infty(\mathbb T^n)\), \(u>0\). Put
\[
g:=u^{4/(n-2s)}\,\delta,\qquad
p:=\frac{n+2s}{n-2s}>1,\qquad
d\operatorname{vol}_g=u^{2n/(n-2s)}\,dx .
\tag{1.6}
\]
Then the conformal fractional Laplacian of order \(2s\) on \((\mathbb T^n,g)\) is
\[
P_s^g\phi=u^{-p}(-\Delta)^s(u\phi),\qquad
\ker P_s^g=\operatorname{span}\{u^{-1}\},
\tag{1.7}
\]
it is self-adjoint in \(L^2(\mathbb T^n,d\operatorname{vol}_g)\), and:

1. **(Explicit right-inverse Green kernel.)** If \(\rho\in C^\infty(\mathbb T^n)\) satisfies
   \[
   \int_{\mathbb T^n}\rho(x)\,u(x)^p\,dx=0,
   \tag{1.8}
   \]
   then
   \[
   \phi(x)=\int_{\mathbb T^n}G_g(x,y)\,\rho(y)\,d\operatorname{vol}_g(y),
   \qquad
   G_g(x,y):=\frac{G_s^{(n)}(x-y)}{u(x)u(y)}
   \tag{1.9}
   \]
   solves \(P_s^g\phi=\rho\). The kernel \(G_g\) is symmetric, smooth off the diagonal, and changes sign: it is positive near the diagonal and
   \[
   G_g(x,x+h)=\frac{G_s^{(n)}(h)}{u(x)u(x+h)}<0
   \tag{1.10}
   \]
   for every \(x\in\mathbb T^n\).
2. **(Linear fractional constraint.)** For \(\rho\in C^\infty(\mathbb T^n)\),
   \[
   P_s^g\phi=\rho \ \text{has a smooth solution }\phi
   \quad\Longleftrightarrow\quad
   \int_{\mathbb T^n}\rho\,u^p\,dx=0.
   \tag{1.11}
   \]
   In particular, if \(\rho\ge0\) and \(\rho\not\equiv0\), there is no solution.
3. **(Nonlinear fractional Lichnerowicz constraint.)** For every \(\rho\in C^\infty(\mathbb T^n)\) with \(\rho\ge0\), \(\rho\not\equiv0\), the equation
   \[
   P_s^g v=\rho\,v^{-p},\qquad v>0\ \text{smooth},
   \tag{1.12}
   \]
   has no solution.

For the flat metric itself (\(u\equiv1\)), (1.11) reads \((-\Delta)^s\phi=\rho\) solvable iff \(\int_{\mathbb T^n}\rho\,dx=0\); this already excludes every nonnegative nonzero source. For a nonconstant \(u\), the metric (1.6) is non-round and inhomogeneous, and both obstructions persist.

### Explicit physical-dimensional case

Take \(n=3\) (a spatial three-slice) and \(s=\tfrac12\). Then \(2s=1\), \(p=2\), \(4/(n-2s)=2\), so for every \(u>0\) on \(\mathbb T^3\),
\[
g=u^2\delta,\qquad P_{1/2}^g\phi=u^{-2}(-\Delta)^{1/2}(u\phi),
\qquad \ker P_{1/2}^g=\operatorname{span}\{u^{-1}\}.
\tag{1.13}
\]
The linear constraint \(P_{1/2}^g\phi=\rho\) is solvable iff \(\int_{\mathbb T^3}\rho\,u^2\,dx=0\), and the nonlinear Lichnerowicz-type equation \(P_{1/2}^g v=\rho/v^2\) has no positive solution for any nonnegative nonzero \(\rho\). The half-period value of the flat reduced kernel is explicitly
\[
G_{1/2}^{(3)}(h)
=-0.278133543608255252660950982\ldots<0 .
\tag{1.14}
\]

---

## 2. Setup and classical inputs

We collect the classical facts imported from the archived Part I report and used without re-proof.

**(C1) Conformal covariance.** On an \(n\)-dimensional manifold, the conformal fractional Laplacian \(P_s^g\) of order \(2s\) satisfies
\[
P_s^{\Omega^2 g}\phi
=\Omega^{-(n/2+s)}P_s^g\!\left(\Omega^{\,n/2-s}\phi\right),
\qquad \Omega>0 .
\tag{2.1}
\]
See archived Part I, equation (1.7), and the standard conformal-geometry references listed in `sources.md`.

**(C2) Flat normalization.** On flat \(\mathbb R^n\),
\(P_s^{\delta}=(-\Delta)^s\), with Fourier symbol \(|\xi|^{2s}\).
The flat torus is the quotient of \(\mathbb R^n\) by \(\mathbb Z^n\); the operator \((-\Delta)^s\) commutes with deck translations, preserves periodicity, and descends to the translation-invariant self-adjoint operator on \(\mathbb T^n\) with eigenvalues \((4\pi^2|k|^2)^s\). In the flat conformal class there is no zero-order curvature term (the scalar curvature vanishes), so
\[
P_s^{\delta_{\mathbb T^n}}=(-\Delta)^s_{\mathbb T^n}.
\tag{2.2}
\]

**(C3) Euclidean Riesz kernel.** For \(n\ge2\) and \(0<s<n/2\), the distribution
\[
G_E(z)=C_{n,s}|z|^{2s-n},\qquad
C_{n,s}=\frac{\Gamma(\frac n2-s)}{4^s\pi^{n/2}\Gamma(s)}
\tag{2.3}
\]
satisfies \((-\Delta)^sG_E=\delta_0\) on \(\mathbb R^n\). This is the same constant as in archived report iv/m4, equation (1.7). It will also be recovered by scaling in the proof of Theorem A.

---

## 3. Heat kernel and the half-period theta identity

We use the heat kernel of the flat torus in its two standard forms:
\[
K_t(x)
=\sum_{m\in\mathbb Z^n}(4\pi t)^{-n/2}e^{-|x+m|^2/(4t)}
=\sum_{k\in\mathbb Z^n}e^{-4\pi^2|k|^2t}e^{2\pi i k\cdot x},
\qquad t>0 .
\tag{3.1}
\]
The first expression is the image sum; the second is the Fourier series (Poisson summation).

**Lemma 3.1 (half-period heat kernel).**
Let \(h=(\tfrac12,\ldots,\tfrac12)\). Then for every \(t>0\),
\[
K_t(h)=\theta_4\!\left(0,e^{-4\pi^2t}\right)^n,
\qquad\text{and}\qquad
0<K_t(h)<1.
\tag{3.2}
\]

**Proof.** Inserting \(x=h\) into the Fourier series gives the factor \(e^{2\pi i k\cdot h}=e^{\pi i(k_1+\cdots+k_n)}=(-1)^{k_1+\cdots+k_n}\), hence
\[
K_t(h)=\prod_{j=1}^n\sum_{m\in\mathbb Z}(-1)^m e^{-4\pi^2m^2t}
      =\theta_4\!\left(0,e^{-4\pi^2t}\right)^n.
\]
Put \(q:=e^{-4\pi^2t}\in(0,1)\). Jacobi's triple product gives
\[
\theta_4(0,q)=\prod_{j=1}^{\infty}(1-q^{2j})(1-q^{2j-1})^2 .
\tag{3.3}
\]
Every factor lies strictly between \(0\) and \(1\), so \(0<\theta_4(0,q)<1\), proving (3.2). \(\square\)

---

## 4. Proof of Theorem A

### 4.1 Well-definedness, symmetry and equation (1.3)

For fixed \(x\ne y\), put \(z=x-y\notin\mathbb Z^n\). As \(t\downarrow0\), the image sum (3.1) has all terms exponentially small, so \(K_t(z)\to0\) and \(K_t(z)-1\to-1\); integrability of \(t^{s-1}\) at \(0\) requires only \(s>0\). As \(t\to\infty\), \(K_t(z)=1+\sum_{k\ne0}e^{-4\pi^2|k|^2t}e^{2\pi i k\cdot z}=1+O(e^{-4\pi^2t})\), uniformly in \(z\), so the integral converges also at infinity. Thus (1.2) converges absolutely for every \(z\notin\mathbb Z^n\). It defines a smooth function off the diagonal (the heat semigroup smooths away from the source; equivalently the Fourier multiplier \((4\pi^2|k|^2)^{-s}\) is elliptic of order \(-2s\)).

The expansion
\[
K_t(z)-1=\sum_{k\ne0}e^{-4\pi^2|k|^2t}e^{2\pi i k\cdot z}
\]
inserted into (1.2) and integrated termwise using
\(\int_0^\infty t^{s-1}e^{-\lambda t}dt=\Gamma(s)\lambda^{-s}\) yields
\[
G_s^{(n)}(x-y)=\sum_{k\in\mathbb Z^n\setminus\{0\}}
(4\pi^2|k|^2)^{-s}e^{2\pi i k\cdot(x-y)}
\tag{4.1}
\]
as a distribution. Applying \((-\Delta)^s\) multiplies the \(k\)-th term by \((4\pi^2|k|^2)^s\), giving \(\sum_{k\ne0}e^{2\pi i k\cdot(x-y)}=\delta_y(x)-1\), which is (1.3). Symmetry follows from the cosine form or from \(G_s^{(n)}(-z)=G_s^{(n)}(z)\), and integration over \(y\in\mathbb T^n\) kills all \(k\ne0\), giving zero mean. This proves Theorem A(1).

### 4.2 Diagonal singularity

We compare (1.2) with the Euclidean heat-kernel integral. Let
\[
K_t^{E}(z):=(4\pi t)^{-n/2}e^{-|z|^2/(4t)},\qquad
I_s(z):=\frac{1}{\Gamma(s)}\int_0^\infty
 t^{s-1}K_t^{E}(z)\,dt .
\tag{4.2}
\]
For \(|z|\le\frac14\), the remaining image terms in (3.1) satisfy
\[
0\le K_t(z)-K_t^{E}(z)
\le C\,t^{-n/2}e^{-c/t}\qquad(0<t\le1)
\]
for constants \(c,C>0\), whose product with \(t^{s-1}\) is integrable near \(0\) and yields a bounded function of \(z\) on \(|z|\le\frac14\). On the other hand, for \(t\ge1\),
\(0\le K_t^{E}(z)\le(4\pi t)^{-n/2}\) and \(0\le K_t(z)\le C\) uniformly, so the \(t\ge1\) contribution of both integrals is bounded uniformly in \(z\) because \(s<n/2\) (for \(I_s\)) and \(s>0\) (for the \(t^{s-1}\) tail against \(1\)). Hence
\[
G_s^{(n)}(z)=I_s(z)+O(1),\qquad |z|\to0 .
\tag{4.3}
\]
To evaluate \(I_s(z)\), substitute \(\tau=|z|^2/(4t)\), so \(t=|z|^2/(4\tau)\), \(dt=-(|z|^2/(4\tau^2))d\tau\):
\[
\begin{aligned}
I_s(z)
&=\frac{1}{\Gamma(s)}\int_0^\infty t^{s-1}(4\pi t)^{-n/2}
   e^{-|z|^2/(4t)}\,dt\\
&=\frac{|z|^{2s-n}}{4^s\pi^{n/2}\Gamma(s)}
   \int_0^\infty \tau^{\frac n2-s-1}e^{-\tau}\,d\tau
 =\frac{\Gamma(\frac n2-s)}{4^s\pi^{n/2}\Gamma(s)}|z|^{2s-n}.
\end{aligned}
\tag{4.4}
\]
This proves (1.4). Since \(2s-n<0\), \(G_s^{(n)}(z)\to+\infty\) as \(z\to0\); hence \(G_s^{(n)}(x-y)>0\) for \(y\) in a sufficiently small punctured neighbourhood of \(x\).

### 4.3 Negative value at the half-period

Set \(x-y\equiv h\). Lemma 3.1 gives \(K_t(h)=\theta_4(0,e^{-4\pi^2t})^n\in(0,1)\) for all \(t>0\). Therefore (1.2) becomes
\[
G_s^{(n)}(h)
=\frac{1}{\Gamma(s)}\int_0^\infty
 t^{s-1}\left(\theta_4(0,e^{-4\pi^2t})^n-1\right)\,dt
=-\frac{1}{\Gamma(s)}\int_0^\infty
 t^{s-1}\left(1-\theta_4(0,e^{-4\pi^2t})^n\right)\,dt .
\]
The integral is finite by the same endpoint analysis as above: as \(t\downarrow0\), \(\theta_4(0,e^{-4\pi^2t})\to0\) exponentially (by the modular transformation \(\theta_4(0,e^{-\pi a})=a^{-1/2}\theta_2(0,e^{-\pi/a})\) with \(a=4\pi t\)), so the integrand behaves like \(-t^{s-1}\); as \(t\to\infty\), it decays like \(n e^{-4\pi^2t}\). Its integrand is strictly positive for every \(t>0\), so \(G_s^{(n)}(h)<0\). Together with the positivity near the diagonal this proves Theorem A(3). \(\square\)

### 4.4 Numerical values

High-precision evaluation of the positive integral in (1.5) (see `verify_output.txt`) gives, for example,
\[
\begin{array}{c|c}
(n,s) & G_s^{(n)}(h)\\ \hline
(2,\tfrac12) & -0.2571215948170107284269095\ldots\\
(2,\tfrac13) & -0.4149875167787362582193082\ldots\\
(2,\tfrac23) & -0.1562588900813119690741029\ldots\\
(3,\tfrac12) & -0.278133543608255252660950982\ldots\\
(3,1)       & -0.06381603683657703429206323\ldots\\
(4,\tfrac12) & -0.292749456544473871702204\ldots\\
(5,\tfrac12) & -0.3038805513880088594831344\ldots
\end{array}
\tag{4.5}
\]
All values are negative as the proof requires; they are numerical illustrations, not inputs to any proof.

---

## 5. Proof of Theorem B

### 5.1 Conformal reduction and kernel

Let \(g=\Omega^2\delta\) with
\[
\Omega:=u^{2/(n-2s)}>0,\qquad\text{so}\qquad
\Omega^{\,n/2-s}=u,\quad
\Omega^{-(n/2+s)}=u^{-p},\quad
p=\frac{n+2s}{n-2s}.
\tag{5.1}
\]
Indeed, \(\frac{2}{n-2s}(\frac n2-s)=1\) and
\(-\frac{2}{n-2s}(\frac n2+s)=-p\). Applying the covariance (2.1) with base metric \(\delta\) and using (2.2) gives
\[
P_s^g\phi=\Omega^{-(n/2+s)}(-\Delta)^s\!\left(\Omega^{\,n/2-s}\phi\right)
=u^{-p}(-\Delta)^s(u\phi).
\tag{5.2}
\]
Since the kernel of \((-\Delta)^s\) on the connected torus is the constants,
\(P_s^g\phi=0\iff u\phi=\text{const}\), hence
\(\ker P_s^g=\operatorname{span}\{u^{-1}\}\). The volume element is
\[
d\operatorname{vol}_g=\Omega^n dx=u^{2n/(n-2s)}dx .
\tag{5.3}
\]
For smooth \(\phi,\psi\),
\[
\begin{aligned}
\langle P_s^g\phi,\psi\rangle_{L^2(g)}
&=\int_{\mathbb T^n}u^{-p}\bigl((-\Delta)^s(u\phi)\bigr)\psi\,
  u^{2n/(n-2s)}\,dx\\
&=\int_{\mathbb T^n}\bigl((-\Delta)^s(u\phi)\bigr)(u\psi)\,dx
 =\langle u\phi,(-\Delta)^s(u\psi)\rangle_{L^2(\delta)} ,
\end{aligned}
\tag{5.4}
\]
because \(2n/(n-2s)-p=1\). The flat spectral operator is self-adjoint, so (5.4) proves self-adjointness of \(P_s^g\) in \(L^2(g)\). This proves (1.7).

### 5.2 Explicit right-inverse Green kernel

Assume \(\rho\in C^\infty(\mathbb T^n)\) satisfies (1.8). Define
\[
\psi(x):=\int_{\mathbb T^n}G_s^{(n)}(x-y)\,u(y)^p\rho(y)\,dy .
\tag{5.5}
\]
By (1.3), in the distributional sense,
\[
(-\Delta)^s\psi(x)
=\int_{\mathbb T^n}\bigl(\delta_y(x)-1\bigr)u(y)^p\rho(y)\,dy
=u(x)^p\rho(x)-\int_{\mathbb T^n}u(y)^p\rho(y)\,dy
=u(x)^p\rho(x)
\tag{5.6}
\]
using (1.8). Ellipticity of \((-\Delta)^s\) gives \(\psi\in C^\infty\). Set \(\phi:=u^{-1}\psi\). Then by (5.2),
\[
P_s^g\phi
=u^{-p}(-\Delta)^s\psi
=u^{-p}u^p\rho=\rho .
\tag{5.7}
\]
Changing variables in (5.5)–(5.7) with (5.3) gives
\[
\phi(x)
=u(x)^{-1}\int_{\mathbb T^n}G_s^{(n)}(x-y)\,u(y)^p\rho(y)\,dy
=\int_{\mathbb T^n}\frac{G_s^{(n)}(x-y)}{u(x)u(y)}
  \rho(y)\,d\operatorname{vol}_g(y),
\]
because \(u(y)^p/u(y)^{2n/(n-2s)}=u(y)^{p-2n/(n-2s)}=u(y)^{-1}\). This is (1.9).

The kernel \(G_g(x,y)=G_s^{(n)}(x-y)/(u(x)u(y))\) is symmetric because \(G_s^{(n)}\) is even, and smooth off the diagonal because \(u\) is smooth and positive. By (1.4), near \(y=x\),
\[
G_g(x,y)\sim \frac{C_{n,s}|x-y|^{2s-n}}{u(x)^2}>0,
\]
while by (1.5) and \(u>0\),
\[
G_g(x,x+h)=\frac{G_s^{(n)}(h)}{u(x)u(x+h)}<0.
\]
Thus \(G_g\) changes sign; this proves Theorem B(1).

### 5.3 The linear constraint solvability criterion

Necessity of (1.8): if \(P_s^g\phi=\rho\), pair with the kernel function \(u^{-1}\) using self-adjointness (5.4) and \(P_s^g(u^{-1})=0\):
\[
0=\langle P_s^g\phi,u^{-1}\rangle_{L^2(g)}
 =\langle \phi,P_s^g(u^{-1})\rangle_{L^2(g)}
 =\int_{\mathbb T^n}\rho\,u^{-1}\,d\operatorname{vol}_g
 =\int_{\mathbb T^n}\rho\,u^{2n/(n-2s)-1}\,dx
 =\int_{\mathbb T^n}\rho\,u^p\,dx .
\]
Sufficiency is (5.5)–(5.7). This proves (1.11). If \(\rho\ge0\) and \(\rho\not\equiv0\), then \(u^p>0\) gives \(\int\rho u^p\,dx>0\), so no solution exists.

### 5.4 Nonlinear Lichnerowicz obstruction

Suppose \(v\in C^\infty(\mathbb T^n)\), \(v>0\), solves (1.12). Pairing the equation with \(u^{-1}\) and using self-adjointness and \(P_s^g(u^{-1})=0\) gives
\[
0=\langle P_s^g v,u^{-1}\rangle_{L^2(g)}
 =\langle v,P_s^g(u^{-1})\rangle_{L^2(g)}
 =\int_{\mathbb T^n}\rho\,v^{-p}\,u^{-1}\,d\operatorname{vol}_g .
\tag{5.8}
\]
If \(\rho\ge0\), \(\rho\not\equiv0\), the right-hand side is strictly positive: on the compact torus \(v\) and \(u\) are strictly positive with positive lower bounds, and \(\rho\) is nonnegative and nonzero on a set of positive measure. This is a contradiction. Hence (1.12) has no positive smooth solution. This proves Theorem B(3). \(\square\)

---

## 6. Relation to the archived results and scope

- **Relation to Part I / Open point 2.** Archived Part I proved on round \(S^n_R\) that \(P_s\) has a positive constant term and an explicit positive Green kernel for \(0<s<n/2\), and `iv/m4` extended Green positivity to the non-compact conformally flat cylinder \(S^n\times\mathbb R\). The present report gives a sharp closed non-round conformally flat counterexample: on \(\mathbb T^n\) the curvature term vanishes, constants lie in the kernel, the reduced Green kernel changes sign (with the exact negative half-period value (1.5)), and nonnegative sources are unsolvable.
- **Relation to `iv/m3`.** That report treats the nonlinear Yamabe/Lichnerowicz equations only on the round sphere, where \(P_s\) has a positive constant-type kernel eigenvalue. Here, on conformally flat tori, the nonlinear equation \(P_s^g v=\rho v^{-p}\) has no positive solution at all for nonnegative nonzero \(\rho\); this is an obstruction, not an existence or uniqueness theorem.
- **What is not claimed.** The result concerns closed tori in the flat conformal class and the classical conformal fractional Laplacian for \(0<s<n/2\). It does not treat general non-conformally-flat manifolds, asymptotically flat slices, the sphere, critical/supercritical orders \(s\ge n/2\), the full fractional momentum constraint, the ADM constraint algebra, Bianchi identities, or physical viability. The green kernel of an operator with a one-dimensional kernel is defined only up to addition of kernel terms; the invariant statements proved here are the sign change of the zero-mean flat kernel and of the explicit conformal right-inverse kernel (1.9), and the solvability obstructions (1.11)–(1.12).
- **No literature-priority claim** is made. The conformal covariance and Euclidean Riesz kernel are classical; the theta-integral formula and the torus obstructions are proved here.

---

## 7. Deterministic verification

`verify.py` is deterministic and uses `sympy`, `mpmath`, `numpy`, and `scipy`. It checks:

1. all conformal-weight exponent identities, including \(p=(n+2s)/(n-2s)\), \(2n/(n-2s)-1=p\), \(p-2n/(n-2s)=-1\), \(-p-1+2n/(n-2s)=0\), and the special pairs \((n,s)=(3,\tfrac12)\) and \((2,\tfrac12)\);
2. the modular theta identity, the Jacobi triple-product positivity \(0<\theta_4<1\), and the half-period heat-kernel identity \(K_t(h)=\theta_4(0,e^{-4\pi^2t})^n\in(0,1)\) against direct lattice sums for \(n=2,3,4\);
3. the half-period Green values (1.5) for seven \((n,s)\) pairs at 60-digit precision, a quadrature-split stability test, and the independent \(n=1\) closed-form benchmark \(G_{1/2}^{(1)}(h)=-\log2/\pi\);
4. positivity of \(G_s^{(n)}\) near the diagonal for several \((n,s)\) by direct heat-kernel quadrature on the torus, establishing the sign change against the negative half-period value;
5. the Euclidean singular coefficient \(C_{n,s}\) and its \(z\to0\) scaling;
6. the conformal right-inverse kernel (1.9), the kernel function \(u^{-1}\), and the positivity of \(\int\rho u^p\) / the nonlinear obstruction integrand.

The saved output is `verify_output.txt`; it ends with `ALL CHECKS PASSED`.
