# Exact length dissipation, a fractional Sobolev gradient metric, and failure of signed-area monotonicity for spectral fractional curve shortening

**Member:** `m7` — **swarm:** `smy55f1fh` — **direction:** `d7` (target P4, Part III open point 4).
**Status.** Complete, self-contained proofs of one narrow result package with explicit constants; deterministic verification in `verify.py` (saved output in `verify_output.txt`, ending in `ALL CHECKS PASSED`). No claim of literature priority is made. Classical, archived and new material are separated in `sources.md`.

---

## 0. Result in one page

Let \(X:\mathbb T=\mathbb R/2\pi\mathbb Z\to\mathbb R^2\) be a smooth regular closed curve (immersed allowed) with speed \(w_X=|X_\theta|>0\), induced metric \(g_X=w_X^2\,d\theta^2\), arclength \(s\in\mathbb R/L\mathbb Z\) with \(L=\int_0^{2\pi}w_X\,d\theta\), length
\[
L(t):=\int_0^L ds ,
\]
and nonnegative intrinsic Laplace--Beltrami operator
\[
\mathcal L_{g_X}:=-\Delta_{g_X}\ge 0,
\]
whose kernel consists of constants (and is sent to zero in every positive spectral power). For \(0<\alpha\le 1\), the **spectral fractional curve-shortening flow** of Part III of the archive is
\[
\partial_t X=-\mathcal L_{g_X}^{\alpha}X,
\tag{0.1}
\]
applied componentwise in a fixed Euclidean frame. The same formula defines a smooth flow formally for every \(\alpha>0\).

**Theorem A (exact length dissipation; strict Lyapunov functional).**
For every \(\alpha>0\) and every smooth solution of (0.1) on an interval, at each time
\[
\boxed{\;
\frac{dL}{dt}
 =-\int_0^L\big\langle X,\mathcal L_{g_X}^{\alpha+1}X\big\rangle\,ds
 =-L\sum_{k\in\mathbb Z\setminus\{0\}}
   \left|\frac{2\pi k}{L}\right|^{2\alpha+2}|c_k|^2
 <0 ,
\;}
\tag{0.2}
\]
where
\[
X(s)=\sum_{k\in\mathbb Z}c_k\,e^{2\pi i k s/L},
\qquad
c_k=\frac1L\int_0^L X(s)e^{-2\pi i k s/L}\,ds .
\tag{0.3}
\]
Thus the length \(L\) is a strict Lyapunov functional for every order \(\alpha>0\); the dissipation rate is the squared norm of \(X\) in the intrinsic Sobolev space of order \(\alpha+1\).

**Theorem B (gradient-flow formulation in an intrinsic fractional Sobolev metric).**
Let \(0<\alpha\le1\). On smooth variations \(W:\mathbb T\to\mathbb R^2\), modulo translations, define
\[
G_X(U,W):=
\begin{cases}
\displaystyle \int_0^L\langle U,\mathcal L_{g_X}^{1-\alpha}W\rangle\,ds,
   &0<\alpha<1,\\[1.2ex]
\displaystyle \int_0^L\langle U,W\rangle\,ds,
   &\alpha=1,
\end{cases}
\tag{0.4}
\]
with the constant kernel of \(\mathcal L_{g_X}^{1-\alpha}\) ignored in the first line. Then \(G_X\) is a symmetric positive semidefinite weak metric (positive definite on the quotient by translations), and for every smooth variation \(W\),
\[
\boxed{\;
G_X(\partial_t X,W)=-\delta L_X[W],
\qquad
G_X(\partial_t X,\partial_t X)=-\frac{dL}{dt}>0 .
\;}
\tag{0.5}
\]
Hence (0.1) is the gradient descent of length for the \(X\)-dependent intrinsic fractional Sobolev metric \(G_X\). At \(\alpha=1\), \(G_X\) is the standard \(L^2(ds)\) metric and (0.1) is classical curve shortening. For \(0<\alpha<1\), \(G_X\) is nonlocal; the flow is not the \(L^2(ds)\)-gradient of a reparametrization-invariant functional because its velocity has a nonzero tangential part (archived Proposition 6.1 of Part III).

**Theorem C (exact signed-area variation).**
Let
\[
A(X):=\frac12\operatorname{Im}\int_0^L\overline{X}\,X_s\,ds
=\frac12\int_0^L X\times X_s\,ds
\tag{0.6}
\]
be the signed area of \(X\). With \(T=X_s\), \(n_{\mathrm{out}}:=-iT\) (in complex notation), and tangent Fourier coefficients
\[
T(s)=\sum_{k\ne0}d_k\,e^{2\pi iks/L},
\qquad d_k=i\frac{2\pi k}{L}\,c_k ,
\tag{0.7}
\]
one has, for every \(\alpha>0\),
\[
\boxed{\;
\frac{dA}{dt}
 =-\int_0^L\langle\mathcal L_{g_X}^{\alpha}X,n_{\mathrm{out}}\rangle\,ds
 =-L\sum_{k\ne0}\left|\frac{2\pi k}{L}\right|^{2\alpha}
   \frac{2\pi k}{L}\,|c_k|^2
 =-L\sum_{k\ne0}\operatorname{sgn}(k)
   \left|\frac{2\pi k}{L}\right|^{2\alpha-1}|d_k|^2 .
\;}
\tag{0.8}
\]
At \(\alpha=1\), (0.8) reduces by Gauss--Bonnet to \(dA/dt=-2\pi\) for every regular closed curve of rotation index \(1\).

**Theorem D (sharp failure of signed-area monotonicity for \(0<\alpha<1\)).**
For each \(0<\alpha<1\) there exists a smooth regular closed unit-speed curve of length \(2\pi\) satisfying \(dA/dt>0\) under (0.1). In particular the signed area is **not** a Lyapunov functional for any \(0<\alpha<1\). (For \(\alpha=\tfrac12\) the explicit curve below has, in addition, strictly positive signed area.)

An explicit rational example at \(\alpha=\tfrac12\) is the curve \(X_{10,9/10,1/10}\) of §5 below: it is smooth, closed, regular, has \(L=2\pi\), positive signed area (rigorously \(A/\pi\ge 7515/157339>0\)), and
\[
\boxed{\;
\frac{dA}{dt}\bigg|_{\alpha=1/2}
 =+\frac{8782\pi}{8281}>0 .
\;}
\tag{0.9}
\]
Thus length is an exact strict Lyapunov function for all \(\alpha>0\), while the other standard geometric energy, signed area, ceases to be monotone for every \(0<\alpha<1\) and is monotone decreasing in the classical case \(\alpha=1\) (for positively oriented rotation index \(1\)).

---

## 1. Definitions and the arclength Fourier representation

We identify \(\mathbb R^2\cong\mathbb C\) when convenient. The real Euclidean inner product is
\[
\langle z,w\rangle_{\mathbb R^2}=\operatorname{Re}(z\overline w).
\]
Let \(X:\mathbb T\to\mathbb C\) be smooth and regular, \(w_X=|X_\theta|>0\). The induced Riemannian metric on the parameter circle is \(g_X=w_X^2\,d\theta^2\). Since the parameter domain is one-dimensional, the arclength coordinate \(s\) is a global isometry from \((\mathbb T,g_X)\) onto the flat circle \(\mathbb R/L\mathbb Z\) of circumference \(L\). Therefore
\[
-\Delta_{g_X}=-\frac{d^2}{ds^2}
\quad\text{on }\mathbb R/L\mathbb Z,
\qquad
\mathcal L_{g_X}=-\Delta_{g_X}.
\]
In arclength coordinate every smooth function has the absolutely convergent Fourier expansion (0.3), and the spectral fractional powers of \(\mathcal L_{g_X}\) are diagonal:
\[
\mathcal L_{g_X}^{\beta}X(s)
 =\sum_{k\ne0}\left|\frac{2\pi k}{L}\right|^{2\beta}c_k\,e^{2\pi iks/L},
 \qquad \beta>0.
\tag{1.1}
\]
Here the \(k=0\) mode is omitted because the constant kernel is sent to zero. In particular, \(X_s=T\) has coefficients (0.7) for \(k\ne0\), and \(\mathcal L_{g_X}^{\beta}\) maps constants to \(0\).

For completeness we record the first-variation formulas in arclength coordinate. If \(X(t)\) is a smooth family and \(V=\partial_tX\), then
\[
\delta L[V]
 =\left.\frac d{d\varepsilon}\right|_{\varepsilon=0}\int_0^{L_\varepsilon}ds_\varepsilon
 =-\int_0^L\langle V,T_s\rangle\,ds
 =\int_0^L\langle V,\mathcal L_{g_X}X\rangle\,ds,
\tag{1.2}
\]
where the last identity uses \(T_s=X_{ss}=-\mathcal L_{g_X}X\). Similarly,
\[
\delta A[V]
 =\left.\frac d{d\varepsilon}\right|_{\varepsilon=0}A(X+\varepsilon V)
 =\int_0^L\langle V,n_{\mathrm{out}}\rangle\,ds,
 \qquad n_{\mathrm{out}}=-iT.
\tag{1.3}
\]
Indeed, writing \(A=\frac12\operatorname{Im}\int\overline X X_s\,ds\) and integrating the term \(\overline X V_s\) by parts on the closed curve gives (1.3); alternatively, \(\langle V,-iT\rangle_{\mathbb R^2}=\operatorname{Im}(\overline V T)\). Both statements are the standard first variations of length and signed area; we will use them only in this one-dimensional setting.

---

## 2. Proof of Theorem A: exact length dissipation

Let \(X(t)\) be a smooth solution of (0.1) and put \(V=\partial_tX=-\mathcal L_{g_X}^{\alpha}X\). From (1.2),
\[
\frac{dL}{dt}
 =-\int_0^L\langle V,T_s\rangle\,ds
 =+\int_0^L\langle \mathcal L_{g_X}^{\alpha}X,T_s\rangle\,ds.
\]
Now \(T_s=X_{ss}=-\mathcal L_{g_X}X\), so by self-adjointness of the spectral fractional powers,
\[
\frac{dL}{dt}
 =-\int_0^L\langle \mathcal L_{g_X}^{\alpha}X,\mathcal L_{g_X}X\rangle\,ds
 =-\int_0^L\langle X,\mathcal L_{g_X}^{\alpha+1}X\rangle\,ds.
\]
Let us check the signs on a circle of radius \(R\): \(X=R e^{is/R}\), \(\mathcal L_{g_X}^{\alpha}X=R^{1-2\alpha}e_r\), so \(dL/dt=-2\pi R^{1-2\alpha}\), which agrees with the archived exact circle solution \(R^{2\alpha}=R_0^{2\alpha}-2\alpha t\). Formula (1.1) gives
\[
\int_0^L\langle X,\mathcal L_{g_X}^{\alpha+1}X\rangle\,ds
 =L\sum_{k\ne0}\left|\frac{2\pi k}{L}\right|^{2\alpha+2}|c_k|^2,
\]
because the eigenvalues are real and positive. Since a regular closed curve is not constant, at least one \(c_k\) with \(k\ne0\) is nonzero, and the sum is strictly positive. This proves (0.2) and Theorem A. \(\square\)

Notice that the proof uses no convexity, embeddedness, or smallness assumption; it applies to any smooth regular closed (possibly immersed) curve for every \(\alpha>0\).

---

## 3. Proof of Theorem B: intrinsic fractional Sobolev gradient metric

Let \(0<\alpha<1\). On smooth vector fields \(U,W\) along the curve (functions of \(s\in\mathbb R/L\mathbb Z\) with values in \(\mathbb C\)), set
\[
G_X(U,W):=\int_0^L\langle U,\mathcal L_{g_X}^{1-\alpha}W\rangle\,ds .
\]
By (1.1), in Fourier coefficients \(U(s)=\sum u_k e^{2\pi iks/L}\),
\[
G_X(U,W)
 =L\sum_{k\ne0}
 \left|\frac{2\pi k}{L}\right|^{2(1-\alpha)}
 \operatorname{Re}(u_k\overline{w_k}),
\tag{3.1}
\]
which is symmetric and positive definite on the subspace of zero-mean fields (i.e. modulo translations); the constant vector fields have zero \(G_X\)-length, as expected for the quotient by translations. For \(\alpha=1\), let \(G_X(U,W)=\int_0^L\langle U,W\rangle ds\), the usual \(L^2(ds)\) metric.

Now put \(V=\partial_tX=-\mathcal L_{g_X}^{\alpha}X\). For any smooth \(W\),
\[
G_X(V,W)
 =-\int_0^L\langle \mathcal L_{g_X}^{\alpha}X,
                        \mathcal L_{g_X}^{1-\alpha}W\rangle\,ds
 =-\int_0^L\langle \mathcal L_{g_X}X,W\rangle\,ds
 =-\delta L_X[W],
\]
where we used the spectral identity
\(\mathcal L_{g_X}^{\alpha}\mathcal L_{g_X}^{1-\alpha}=\mathcal L_{g_X}\) on nonzero modes, self-adjointness, and (1.2). This is (0.5) (the case \(\alpha=1\) is the same computation with \(G_X=L^2\)). In particular,
\[
G_X(V,V)
 =L\sum_{k\ne0}\left|\frac{2\pi k}{L}\right|^{2\alpha+2}|c_k|^2
 =-\frac{dL}{dt}>0,
\]
in agreement with (0.2). Thus (0.1) is exactly gradient descent of \(L\) for the weak metric \(G_X\). This is a formal infinite-dimensional gradient-flow statement (equivalently, the defining variational identity \(G_X(V,W)=-\delta L[W]\) holds for every smooth test field \(W\)); no manifold-level existence or completeness of \(G_X\) is claimed beyond (3.1). \(\square\)

**Remark 3.1 (No fixed \(L^2\) gradient flow).** For \(0<\alpha<1\) the metric \(G_X\) genuinely depends on \(X\). For instance, at a circle of radius \(R\) the velocity \(-\mathcal L_{g_X}^{\alpha}X=-R^{1-2\alpha}e_r\) points radially inward with speed \(R^{1-2\alpha}\), whereas the \(L^2(ds)\)-gradient descent of length is \(T_s=-R^{-1}e_r\), with speed \(1/R\). The two agree only when \(R^{2\alpha-2}=1\), i.e. at \(R=1\) or \(\alpha=1\); in particular \(-\mathcal L_{g_X}^{\alpha}X=-\operatorname{grad}_{L^2}L\) fails at \(R\ne1\) for every \(\alpha\ne1\). More generally, for \(0<\alpha<1\) the archived Proposition 6.1 exhibits a nonzero tangential first-order component of \(\mathcal L_{g_X}^{\alpha}X\) around an elliptical perturbation of the circle, so the raw flow cannot be the \(L^2(ds)\)-gradient of any reparametrization-invariant energy.

---

## 4. Proof of Theorem C: exact signed-area variation

Let \(V=\partial_tX=-\mathcal L_{g_X}^{\alpha}X\). By (1.3),
\[
\frac{dA}{dt}
 =-\int_0^L\langle \mathcal L_{g_X}^{\alpha}X,n_{\mathrm{out}}\rangle\,ds .
\]
In complex arclength notation, \(T=X_s=\sum_{k\ne0}i(2\pi k/L)c_k e^{2\pi iks/L}\), hence
\[
n_{\mathrm{out}}=-iT
 =\sum_{k\ne0}\frac{2\pi k}{L}c_k\,e^{2\pi iks/L}.
\]
By (1.1) and \(L^2\)-orthogonality,
\[
\int_0^L\langle \mathcal L_{g_X}^{\alpha}X,n_{\mathrm{out}}\rangle\,ds
 =L\sum_{k\ne0}\left|\frac{2\pi k}{L}\right|^{2\alpha}
   \frac{2\pi k}{L}|c_k|^2.
\]
This gives the first two equalities in (0.8). Substituting \(c_k=d_k/(i(2\pi k/L))\) gives
\[
\left|\frac{2\pi k}{L}\right|^{2\alpha}
 \frac{2\pi k}{L}|c_k|^2
 =\operatorname{sgn}(k)\left|\frac{2\pi k}{L}\right|^{2\alpha-1}|d_k|^2,
\]
which is the last equality.

For \(\alpha=1\), \(\mathcal L_{g_X}X=-\Delta_{g_X}X=-X_{ss}=T_s\perp T\) and
\(\langle \mathcal L_{g_X}X,n_{\mathrm{out}}\rangle=\kappa\), so
\[
\frac{dA}{dt}=-\int_0^L\kappa\,ds=-2\pi\,\mathrm{ind}(T),
\]
where \(\mathrm{ind}(T)\) is the rotation index of the unit tangent; for index \(1\) this is \(-2\pi\) (Gauss--Bonnet). \(\square\)

---

## 5. Proof of Theorem D: signed area is not a Lyapunov functional for \(0<\alpha<1\)

### 5.1 The Blaschke-type family of unit-speed curves

Fix \(0<b<a<1\) and an integer \(N\ge1\). On the unit circle \(|w|=1\) define
\[
\phi_{a,b}(w):=\frac{(w-a)(1-bw)}{(1-aw)(w-b)} .
\tag{5.1}
\]
Since
\[
|w-a|=|1-aw|,\qquad |1-bw|=|w-b|
\qquad(|w|=1,\ a,b\in\mathbb R),
\]
we have \(|\phi_{a,b}(w)|=1\) for \(|w|=1\). The rational function \(\phi_{a,b}\) has one zero \(w=a\) and one pole \(w=b\) inside the unit disk (the other zero \(1/b\) and pole \(1/a\) lie outside), so \(\phi_{a,b}\) has winding number \(0\) on the unit circle. Its partial fraction decomposition is
\[
\phi_{a,b}(w)=\frac ba+\frac{A}{1-aw}+\frac{B}{w-b},
\tag{5.2}
\]
with the real constants
\[
A=\frac{(1-a^2)(a-b)}{a(1-ab)}>0,
\qquad
B=-\frac{(a-b)(1-b^2)}{1-ab}<0,
\qquad
C:=\frac ba .
\tag{5.3}
\]
Indeed, this follows by solving the two linear equations for the residues at \(w=1/a\) and \(w=b\); direct substitution verifies (5.2).

Because \(0<b<1<1/a\), the two fractions expand on \(|w|=1\) as
\[
\frac{A}{1-aw}=A\sum_{n=0}^{\infty}a^n w^n,
\qquad
\frac{B}{w-b}=B\,\frac{w^{-1}}{1-bw^{-1}}
 =B\sum_{m=1}^{\infty}b^{m-1}w^{-m}.
\]
Hence
\[
\phi_{a,b}(w)=\sum_{n\in\mathbb Z}\phi_n w^n,
\quad
\phi_0=C+A,
\quad
\phi_n=Aa^n\ (n\ge1),
\quad
\phi_{-m}=Bb^{m-1}\ (m\ge1).
\tag{5.4}
\]

Now define the unit complex tangent field
\[
T_{N,a,b}(\theta):=e^{i\theta}\phi_{a,b}\!\left(e^{2iN\theta}\right),
\qquad \theta\in\mathbb T ,
\tag{5.5}
\]
and the closed curve
\[
X_{N,a,b}(\theta)
 :=\sum_{k\ne0}\frac{d_k}{ik}\,e^{ik\theta},
\qquad
d_{1+2Nn}:=\phi_n\quad(n\in\mathbb Z),
\tag{5.6}
\]
where the series converges absolutely and in \(C^\infty(\mathbb T)\) because \(|\phi_n|\) decays geometrically. Then
\[
\partial_\theta X_{N,a,b}=T_{N,a,b},
\qquad
|T_{N,a,b}|=1 ;
\]
hence \(\theta\) is arclength, \(L=2\pi\), and the curve is smooth, regular and closed. Moreover \(T_{N,a,b}(\theta+\pi)=-T_{N,a,b}(\theta)\), so the zero mode of \(T\) vanishes and the primitive is \(2\pi\)-periodic; no constant term occurs in (5.6). The tangent \(T_{N,a,b}\) has winding number \(1\), because \(\phi_{a,b}(e^{2iN\theta})\) has winding \(0\) and \(e^{i\theta}\) has winding \(1\). In particular the rotation index is \(1\).

### 5.2 Exact area variation for the family

For \(L=2\pi\), \(\omega=1\), formula (0.8) becomes
\[
\frac{dA}{dt}
 =-2\pi\sum_{k\ne0}\operatorname{sgn}(k)|k|^{2\alpha-1}|d_k|^2
 =-2\pi\,Q_{2\alpha-1}(N,a,b),
\tag{5.7}
\]
where, in terms of the coefficients (5.4),
\[
Q_p(N,a,b):=
\sum_{n\in\mathbb Z}\operatorname{sgn}(1+2Nn)\,
 |1+2Nn|^p\,|\phi_n|^2,
\qquad p=2\alpha-1.
\tag{5.8}
\]
Also, since \(c_k=d_k/(ik)\) and \(A=\pi\sum_{k\ne0}k|c_k|^2\) for \(L=2\pi\),
\[
\frac{A(X_{N,a,b})}{\pi}
 =\sum_{k\ne0}\frac{|d_k|^2}{k}
 =\sum_{n\in\mathbb Z}\frac{|\phi_n|^2}{1+2Nn}.
\tag{5.9}
\]

For \(p=0\) (i.e. \(\alpha=\tfrac12\)), the sign in (5.8) is positive for \(n\ge0\) and negative for \(n\le-1\), independently of \(N\). Inserting (5.4) gives
\[
Q_0(N,a,b)
 =(C+A)^2
  +A^2\frac{a^2}{1-a^2}
  -B^2\frac1{1-b^2}
\tag{5.10}
\]
for every \(N\ge1\).

### 5.3 The exact rational counterexample at \(\alpha=\tfrac12\)

Take
\[
a=\frac9{10},\qquad b=\frac1{10}.
\]
Then (5.3) gives
\[
A=\frac{152}{819},\qquad
B=-\frac{396}{455},\qquad
C=\frac19,\qquad
C+A=\frac{27}{91}.
\]
Therefore
\[
(C+A)^2+\frac{A^2a^2}{1-a^2}
 =\frac{1945}{8281},
\qquad
\frac{B^2}{1-b^2}=\frac{6336}{8281},
\]
and hence
\[
Q_0=-\frac{4391}{8281}.
\tag{5.11}
\]
By (5.7),
\[
\frac{dA}{dt}\bigg|_{\alpha=1/2,N,a,b}
 =-2\pi Q_0
 =\frac{8782\pi}{8281}>0.
\tag{5.12}
\]
This value is independent of \(N\). Choose \(N=10\) to make the signed area positive. By (5.9),
\[
\frac{A(X_{10,a,b})}{\pi}
 =\sum_{n\in\mathbb Z}\frac{|\phi_n|^2}{1+20n}
 \ge |\phi_0|^2-\sum_{m\ge1}\frac{|\phi_{-m}|^2}{20m-1}.
\]
Since \(20m-1\ge19\) and \(|\phi_0|^2=(C+A)^2=729/8281\), while
\(\sum_{m\ge1}|\phi_{-m}|^2=B^2/(1-b^2)=6336/8281\), we obtain rigorously
\[
\frac{A(X_{10,a,b})}{\pi}
 \ge \frac{729}{8281}-\frac{6336}{19\cdot8281}
 =\frac{7515}{157339}>0.
\tag{5.13}
\]
Thus \(X_{10,9/10,1/10}\) has positive signed area and strictly increasing signed area at \(\alpha=\tfrac12\), proving (0.9).

### 5.4 Every \(0<\alpha<1\) admits a counterexample

We prove that for each \(0<\alpha<1\) there are \(a,b\in(0,1)\) such that \(Q_p(1,a,b)<0\), where \(p=2\alpha-1\in(-1,1)\).

**Lemma 5.1.** For every \(p\in(-1,1)\) and \(a=1-\varepsilon\), \(b=\varepsilon^2\) with \(\varepsilon>0\) small, one has
\[
Q_p(1,a,b)=P_p-N_p<0,
\]
where
\[
P_p=(C+A)^2+A^2\sum_{n=1}^{\infty}(2n+1)^p a^{2n},
\qquad
N_p=B^2\sum_{m=1}^{\infty}(2m-1)^p b^{2m-2}.
\]

*Proof.* As \(\varepsilon\downarrow0\),
\[
A=\frac{(1-a^2)(a-b)}{a(1-ab)}=O(\varepsilon),
\qquad
C=\frac ba=O(\varepsilon^2),
\qquad
|C+A|=O(\varepsilon).
\]
For \(p\ge0\), \((2n+1)^p\le 3^pn^p\) and the standard integral comparison gives
\(\sum_{n=1}^{\infty}(2n+1)^p e^{-2\varepsilon n}=O(\varepsilon^{-p-1})\)
as \(\varepsilon\downarrow0\) (compare with
\(\int_0^\infty x^p e^{-2\varepsilon x}dx=\Gamma(p+1)(2\varepsilon)^{-p-1}\)).
For \(p<0\), the cruder bound \((2n+1)^p\le1\) gives
\(\sum_{n\ge1}(2n+1)^p e^{-2\varepsilon n}\le\sum_{n\ge1}e^{-2\varepsilon n}=O(\varepsilon^{-1})\),
which is already enough below. Since \(a=1-\varepsilon\le e^{-\varepsilon}\),
\[
A^2\sum_{n\ge1}(2n+1)^p a^{2n}
 =\begin{cases}
 O(\varepsilon^2\cdot\varepsilon^{-p-1})=O(\varepsilon^{1-p})\to0,&p\ge0,\\
 O(\varepsilon^2\cdot\varepsilon^{-1})=O(\varepsilon)\to0,&p<0,
 \end{cases}
\]
because \(p<1\). Hence \(P_p\to0\).

On the negative part, \(b=\varepsilon^2\to0\), \(B\to-1\), and
\[
\sum_{m\ge2}(2m-1)^p b^{2m-2}=O(b^2)=O(\varepsilon^4)\longrightarrow0,
\]
so \(N_p\to1\). Therefore \(Q_p=P_p-N_p\to-1<0\) for all sufficiently small \(\varepsilon>0\). \(\square\)

By (5.7), for such \(a,b\) we have \(dA/dt=-2\pi Q_p>0\) at \(\alpha=(p+1)/2\in(0,1)\). This proves Theorem D. \(\square\)

**Remark 5.2.** At \(\alpha=1\), formula (0.8) gives \(dA/dt=-2\pi\) for every curve of rotation index \(1\), not merely for circles. Thus signed area does decrease in the classical case, and the monotonicity failure occupies exactly the nonlocal range \(0<\alpha<1\) (for rotation index \(1\); the case \(\alpha>1\) is not asserted here).

---

## 6. Verification

`verify.py` checks, deterministically and using only `numpy` and `fractions`:

1. the exact rational identities \(A=152/819\), \(B=-396/455\), \(C=1/9\), \(P_0=1945/8281\), \(N_0=6336/8281\), \(Q_0=-4391/8281\), and \(8782\pi/8281>0\);
2. on a nontrivial Blaschke curve: \(|T|=1\), closure, arclength property, Parseval; for \(\alpha\in\{0.25,0.5,0.75,1\}\), the direct arclength-grid computations of \(dL/dt\), \(dA/dt\), and \(G_X(V,V)\) against the closed formulas (0.2), (0.8), (0.5) with relative errors below \(10^{-10}\);
3. the exact counterexample \(N=10,a=9/10,b=1/10\): \(Q_0=-4391/8281\), \(dA/dt=8782\pi/8281>0\), and the rigorous lower bound \(A/\pi>7515/157339>0\);
4. consistency of the circle formulas with the archived circle solution \(R^{2\alpha}=R_0^{2\alpha}-2\alpha t\);
5. explicit numerical instances of \(Q_p<0\) for \(\alpha=0.25,0.5,0.75,0.9\) using Lemma 5.1.

The saved output is `verify_output.txt` and ends with `ALL CHECKS PASSED`.

---

## 7. Scope, limitations, and what is not claimed

* **Curve class.** We work on smooth regular closed curves in \(\mathbb R^2\), allowing immersed curves, exactly as in Part III of the archive. We do not claim that the counterexample curves are simple; the signed area functional (0.6) is well-defined for every immersed closed curve and is the natural area evolution law used in Part III.
* **Regularity and existence.** The identities of Theorems A--C are instantaneous identities valid for every smooth solution of (0.1) on its interval of existence. We do not prove short-time or global existence, extinction, convergence to circles, or preservation of embeddedness for noncircular curves; those remain open in the archived Part III.
* **Gradient-flow meaning.** The gradient-flow statement of Theorem B is the exact variational identity (0.5) for the \(X\)-dependent weak metric \(G_X\). We do not claim a Riemannian manifold structure, completeness, or an \(L^2\)-fixed gradient-flow formulation; in fact for \(0<\alpha<1\) the flow is not the \(L^2(ds)\)-gradient of a reparametrization-invariant functional (Remark 3.1 and archived Proposition 6.1).
* **Signed area versus absolute area.** The failure of monotonicity in Theorem D is for the signed area functional (0.6). For curves with positive signed area, as in the explicit example (5.13), this is ordinary area increase. For curves with negative signed area, \(dA/dt>0\) means the signed area moves toward zero; this is still a sharp failure of monotonicity of the natural signed-area functional. No claim is made about monotonicity of \(|A|\) on simple curves.
* **Order ranges.** Length dissipation (Theorem A) holds for every \(\alpha>0\) where the flow is defined. The gradient metric (Theorem B) is formulated for \(0<\alpha\le1\). Signed-area monotonicity failure is proved for all \(0<\alpha<1\); at \(\alpha=1\) area decreases, and no assertion is made for \(\alpha>1\) except the validity of the exact formula (0.8).
* **Comparison with fractional mean curvature.** Nothing is claimed about the variational fractional mean-curvature flow or fractional perimeter; those are different operators (as archived Part III also notes).
* **Literature priority.** No claim of priority is made.
