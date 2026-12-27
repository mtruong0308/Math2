# Spectral fractional curve shortening in the Euclidean plane

## Title, scope, and status

**Title.** *Spectral fractional curve shortening in the Euclidean plane: exact circle extinction, the linearized shape spectrum, and a non-normality obstruction.*

**Member/direction.** Swarm `smy3n6sgg`, member `m2`, direction `d3`.

**Scope.** We work on smooth closed curves in the oriented Euclidean plane \(\mathbb R^2\), with its positive-definite flat metric (Euclidean signature \((+,+)\), or Riemannian \((0,2)\) when counting negative signs), using the spectral fractional power of the intrinsic Laplace--Beltrami operator along the curve. For \(0<\alpha\le 1\) we define an intrinsic nonlocal analogue of curve shortening. We prove:

1. reparametrization, Euclidean-isometry and scaling covariance; recovery of classical curve shortening at \(\alpha=1\);
2. the exact evolution and finite extinction of circles for every \(0<\alpha\le 1\);
3. the complete linearized normal/shape spectrum around a circle, including a closed formula for every Fourier mode;
4. a sharp scaling threshold at \(\alpha=\tfrac12\), exact scaling asymptotics, and the consistency check that \(\alpha=1\) gives the classical eigenvalues \(1-m^2\);
5. an exact non-normality obstruction: for \(0<\alpha<1\) the raw fractional operator applied to a slightly elliptical circle has a nonzero tangential component already at first order, whereas at \(\alpha=1\) it is exactly normal.

The exact computations are verified numerically in `source_verify.py`; the saved output is `source_verification_output.txt`.

**Status.** The circle solution, the linearization formula, and the obstruction are proved exactly below. We do not claim global existence, embeddedness preservation, or nonlinear convergence of non-circular curves; these are listed as open points. The report makes no claim of priority.

---

## 1. Definitions, conventions, and function spaces

Let \(\mathbb T=\mathbb R/(2\pi\mathbb Z)\). A regular closed \(C^\infty\) curve is a smooth map
\[
X:\mathbb T\longrightarrow \mathbb R^2
\]
with speed \(w_X(\theta):=|\partial_\theta X(\theta)|>0\) for all \(\theta\). We identify \(\mathbb R^2\cong\mathbb C\) when convenient, writing \(e_r(\theta)=(\cos\theta,\sin\theta)\in\mathbb C\) as \(e^{i\theta}\) and \(e_\theta(\theta)=i e^{i\theta}\).

The induced Riemannian metric on the parameter circle is
\[
g_X=w_X^2\,d\theta^2,\qquad ds_X=w_X\,d\theta.
\]
The scalar Laplace--Beltrami operator is
\[
\Delta_{g_X}f
 =\frac1{w_X}\partial_\theta\!\left(\frac1{w_X}\partial_\theta f\right)
 =\frac{f_{\theta\theta}}{w_X^2}-\frac{w_{X,\theta}}{w_X^3}f_\theta .
\tag{1.1}
\]
It is symmetric and nonpositive on \(L^2(\mathbb T,w_X\,d\theta)\); its kernel consists of constants. We use the nonnegative spectral fractional power
\[
(-\Delta_{g_X})^\alpha f
 =\sum_{\lambda_j>0}\lambda_j^\alpha \langle f,\phi_j\rangle_{L^2(ds_X)}\phi_j ,
\tag{1.2}
\]
where \(-\Delta_{g_X}\phi_j=\lambda_j\phi_j\), and the constant kernel is sent to zero. For \(0<\alpha\le1\), (1.2) is the fractional power of a nonnegative self-adjoint operator. Its natural scalar domain is \(H^{2\alpha}(\mathbb T)\); applied componentwise to \(X=(X_1,X_2)\), its natural vector domain is \(H^{2\alpha}(\mathbb T;\mathbb R^2)\). Since the curve is closed, there are no boundary conditions. All coefficients are real except for the temporary complex Fourier notation used in the proofs.

### Definition 1.1 (Spectral fractional curve shortening, \(\mathrm{FCS}_\alpha\))

For \(0<\alpha\le1\), the \(\alpha\)-fractional curve-shortening equation is
\[
\boxed{\ \partial_t X=-(-\Delta_{g_X})^\alpha X\ }
\tag{1.3}
\]
with \((-\Delta_{g_X})^\alpha X\) understood componentwise in a fixed Euclidean orthonormal basis. The constant kernel convention makes (1.3) translation invariant:
\[
(-\Delta_{g_{X+a}})^\alpha(X+a)=(-\Delta_{g_X})^\alpha X
\quad(a\in\mathbb R^2).
\tag{1.4}
\]
At \(\alpha=1\),
\[
-(-\Delta_{g_X})^1X=\Delta_{g_X}X=X_{ss}=\vec\kappa,
\tag{1.5}
\]
where \(s\) is arclength and \(\vec\kappa\) is the curvature vector (inward for a positively oriented circle). Thus (1.3) is exactly the classical Euclidean curve-shortening flow at \(\alpha=1\). For \(0<\alpha<1\), (1.3) is nonlocal of pseudodifferential order \(2\alpha\). Its right-hand side need not be purely normal; tangential parts are reparametrizations and do not change the evolving image. This point is quantified in Proposition 6.1.

**Remark 1.2 (No dependence on a base point or a chosen eigenbasis).** Formula (1.2) uses only the metric \(g_X\) on the closed curve. It has no Euclidean origin, no preferred point, and no preferred frame beyond the fixed ambient coordinates used to apply a scalar spectral operator to each component of the embedding.

---

## 2. Two algebraic lemmas

We record the spectral perturbation calculation used for the exact linearization. The first lemma explains the measure change caused by a variation of the curve; omitting this factor gives an incorrect (and non-real) mode spectrum.

### Lemma 2.1 (Unitarily conjugated Laplace--Beltrami operator)

Let \(w>0\) be smooth and \(g=w^2d\theta^2\). Define
\[
\widetilde\Delta_w:=w^{1/2}\,\Delta_g\,w^{-1/2}
\tag{2.1}
\]
on \(L^2(\mathbb T,d\theta)\). Then \(\widetilde\Delta_w\) is symmetric, and
\[
(-\Delta_g)^\alpha=w^{-1/2}\,(-\widetilde\Delta_w)^\alpha\,w^{1/2}.
\tag{2.2}
\]
If \(w_\varepsilon=1+\varepsilon h+O(\varepsilon^2)\), then the first variation of \(\widetilde\Delta_{w_\varepsilon}\) is
\[
\dot{\widetilde\Delta}_h f
 =-2h f_{\theta\theta}-2h_\theta f_\theta-\frac12h_{\theta\theta}f .
\tag{2.3}
\]
For \(h(\theta)=e^{im\theta}\),
\[
\dot{\widetilde\Delta}_h(e^{in\theta})
 =\frac{(2n+m)^2}{2}\,e^{i(n+m)\theta}.
\tag{2.4}
\]

**Proof.** Multiplying by \(w^{1/2}\) is a unitary map
\[
L^2(\mathbb T,w\,d\theta)\longrightarrow L^2(\mathbb T,d\theta),
\]
so conjugating the self-adjoint operator \(\Delta_g\) gives the symmetric operator \(\widetilde\Delta_w\). Formula (2.2) is then immediate from the unitary invariance of functional calculus.

For the variation, write \(w=1+\varepsilon h+O(\varepsilon^2)\). From (1.1),
\[
\Delta_g f=f_{\theta\theta}
 +\varepsilon\bigl(-2h f_{\theta\theta}-h_\theta f_\theta\bigr)+O(\varepsilon^2).
\]
Conjugating with \(w^{1/2}=1+\tfrac{\varepsilon h}{2}+O(\varepsilon^2)\) and \(w^{-1/2}=1-\tfrac{\varepsilon h}{2}+O(\varepsilon^2)\) gives
\[
\widetilde\Delta_w f
 =f_{\theta\theta}
 +\varepsilon\left[-2h f_{\theta\theta}-2h_\theta f_\theta-\frac12h_{\theta\theta}f\right]
 +O(\varepsilon^2),
\]
which proves (2.3). Finally, inserting \(h=e^{im\theta}\), \(f=e^{in\theta}\) gives
\[
2n^2-2(im)(in)+\frac{m^2}{2}
 =2n^2+2nm+\frac{m^2}{2}
 =\frac{(2n+m)^2}{2},
\]
proving (2.4). ∎

### Lemma 2.2 (Divided-difference derivative of the fractional power)

On the unit circle (\(w=1\)), put \(L_0=\partial_\theta^2\) and \(e_n(\theta)=e^{in\theta}\), \(n\in\mathbb Z\). Then
\[
L_0e_n=-n^2e_n,\qquad
f( -n^2):=(-\lambda)^\alpha\big|_{\lambda=-n^2}=|n|^{2\alpha},
\tag{2.5}
\]
with \(f(0)=0\). Define
\[
q_\alpha(k,n):=
\begin{cases}
\dfrac{|k|^{2\alpha}-|n|^{2\alpha}}{n^2-k^2},& k^2\ne n^2,\\[2ex]
-\alpha\,|n|^{2\alpha-2},& k^2=n^2\ne0,
\end{cases}
\qquad q_\alpha(0,0)=0.
\tag{2.6}
\]
If a symmetric perturbation operator \(E\) acts by \(Ee_n=\sum_k E_{kn}e_k\) with \(n\ne0\), \(E_{00}=0\), and \(L_0+\varepsilon E\le0\) for small \(|\varepsilon|\) (for the actual metric perturbation family below, \(\widetilde\Delta_{w_\varepsilon}\) has the exact zero eigenvalue with eigenfunction \(w_\varepsilon^{1/2}\)), then for every \(k\in\mathbb Z\) the coefficient of \(e_k\) in \(\mathbb Df(L_0)[E]e_n\) is
\[
q_\alpha(k,n)\,E_{kn}.
\tag{2.7}
\]
(The entry \(q_\alpha(0,0)\) is irrelevant below, since the base input is \(e_1\).) For \(0<\alpha<1\), the function \(\lambda\mapsto(-\lambda)^\alpha\) is continuous but not differentiable at \(\lambda=0\); a general symmetric perturbation with \(\langle e_0,Ee_0\rangle\ne0\) therefore does not admit an operator-norm derivative at the zero eigenvalue. For the metric perturbation \(w=1+\varepsilon h\) used below, the zero eigenvalue remains exactly zero because \(\widetilde\Delta_w(w^{1/2})=w^{1/2}\Delta_g(1)=0\); this does **not** make the first-order perturbation \(E\) preserve the zero eigenspace: for \(E=\dot{\widetilde\Delta}_h\) and \(h=e^{im\theta}\) with \(m\ne0\) one has \(Ee_0=-\tfrac12 h_{\theta\theta}=\tfrac{m^2}{2}e^{im\theta}\ne0\), so there is first-order coupling out of the kernel. What (2.7) with \(n\ne0\) needs is only \(f(0)=0\), \(E_{00}=0\), and \(L_0+\varepsilon E\le0\) for small \(|\varepsilon|\): the divided differences \(f^{[1]}(-k^2,-n^2)=q_\alpha(k,n)\) are finite for every \(k\in\mathbb Z\), \(n\ne0\) (including \(q_\alpha(0,1)=-1\), used below), and for the actual family \(L(\varepsilon)=\widetilde\Delta_{w_\varepsilon}=L_0+\varepsilon E+O(\varepsilon^2)\) one has \(f(L(\varepsilon))=f(L(\varepsilon))P_{\ne0}(\varepsilon)\) with \(P_{\ne0}\) the projection off \(\ker L(\varepsilon)=\operatorname{span}(w_\varepsilon^{1/2})\); differentiating the resolvent representation on the invariant complement gives the coefficients \(q_\alpha(k,n)E_{kn}\). (For the complex bookkeeping perturbation \(E=\dot{\widetilde\Delta}_{e^{im\theta}}\), \(m\ge1\), the linear family \(L_0+\varepsilon E\) itself has an exact \(\ell^2\) zero eigenvector for \(|\varepsilon|<\tfrac12\).) The entries used below are \(n=1\) with \(k=m+1\) and \(k=1-m\); \(k=0\) occurs for \(m=1\), where \(q_\alpha(0,1)=-1\).

**Proof.** On distinct eigenvalues, the first divided difference of \(f\) is
\[
f^{[1]}(-k^2,-n^2)
 =\frac{f(-k^2)-f(-n^2)}{(-k^2)-(-n^2)}
 =\frac{|k|^{2\alpha}-|n|^{2\alpha}}{n^2-k^2}
 =q_\alpha(k,n).
\]
If \(k^2=n^2\ne0\), it is the derivative
\[
f'(-n^2)=-\alpha(-(-n^2))^{\alpha-1}
 =-\alpha |n|^{2\alpha-2}.
\]
The derivative of spectral functional calculus is multiplication by these divided differences in an eigenbasis; see, e.g., the standard Daleckii--Krein/resolvent formula. The kernel projection is orthogonal to all \(e_n\) with \(n\ne0\), and the divided differences with \(f(0)=0\) are finite; the value \(q_\alpha(0,0)\) is never required here. ∎

---

## 3. Naturality and scaling

### Proposition 3.1 (Reparametrization, isometries, scaling, and the classical limit)

Let \(X\) be a smooth regular curve and \(0<\alpha\le1\).

1. **Reparametrization covariance.** If \(\varphi:\mathbb T\to\mathbb T\) is an orientation-preserving smooth diffeomorphism and \(X_\varphi=X\circ\varphi\), then
   \[
   (-\Delta_{g_{X_\varphi}})^\alpha(X_\varphi)
   =\bigl((-\Delta_{g_X})^\alpha X\bigr)\circ\varphi .
   \tag{3.1}
   \]
   Hence (1.3) depends only on the evolving immersed curve, up to the transported parameter.

2. **Euclidean isometries.** For \(Q\in O(2)\) and \(a\in\mathbb R^2\),
   \[
   (-\Delta_{g_{QX+a}})^\alpha(QX+a)
   =Q\,(-\Delta_{g_X})^\alpha X .
   \tag{3.2}
   \]

3. **Scaling.** For \(\lambda>0\), if \(X(t)\) solves (1.3), then
   \[
   \widetilde X(t,\theta):=\lambda X(\lambda^{-2\alpha}t,\theta)
   \tag{3.3}
   \]
   also solves (1.3). Equivalently, the flow is invariant under
   \[
   (x,t)\longmapsto(\lambda x,\lambda^{2\alpha}t).
   \]

4. **Classical limit.** At \(\alpha=1\),
   \[
   -(-\Delta_{g_X})^1X=X_{ss},
   \tag{3.4}
   \]
   the classical curve-shortening velocity.

**Proof.** Under a reparametrization, the metric is pulled back and the Laplace--Beltrami operator is unitarily conjugate via composition with \(\varphi\); functional powers inherit this. Euclidean isometries leave the arclength measure and scalar Laplacian unchanged up to the orthogonal action on components. For scaling, the arclength of \(\lambda X\) is \(\lambda\) times that of \(X\), so
\[
\Delta_{g_{\lambda X}}=\lambda^{-2}\,(\text{scalar Laplacian on }X)
\]
in the sense of conjugating the function argument, and therefore
\[
(-\Delta_{g_{\lambda X}})^\alpha(\lambda X)
 =\lambda^{1-2\alpha}(-\Delta_{g_X})^\alpha X.
\]
Differentiating \(\widetilde X(t)=\lambda X(\lambda^{-2\alpha}t)\) gives
\[
\partial_t\widetilde X
 =\lambda^{1-2\alpha}\partial_tX(\lambda^{-2\alpha}t,\theta)
 =-\lambda^{1-2\alpha}(-\Delta_{g_{X(\lambda^{-2\alpha}t)}})^\alpha X
 =-(-\Delta_{g_{\widetilde X}})^\alpha\widetilde X.
\]
Finally, in arclength \(s\), \(\Delta_{g_X}X=\partial_s^2X=X_{ss}\), which is the curvature vector. ∎

---

## 4. Exact evolution of circles

### Theorem 4.1 (Exact circles, extinction time, and self-similar profile)

Let \(0<\alpha\le1\). The circle of initial radius \(R_0>0\),
\[
X(0,\theta)=R_0e^{i\theta},
\]
evolves under (1.3) as the concentric circle
\[
X(t,\theta)=R(t)e^{i\theta},
\qquad
R(t)=\bigl(R_0^{2\alpha}-2\alpha t\bigr)^{1/(2\alpha)},
\tag{4.1}
\]
for \(0\le t<T_\alpha(R_0)\) (the regular solution; it extends continuously to \(t=T_\alpha(R_0)\) with \(R=0\)), where
\[
\boxed{\ T_\alpha(R_0)=\frac{R_0^{2\alpha}}{2\alpha}\ }.
\tag{4.2}
\]
The circle collapses to the origin at \(t=T_\alpha(R_0)\), and for \(0\le t<T_\alpha(R_0)\) in rescaled variables
\[
\frac{R(t)}{(T_\alpha(R_0)-t)^{1/(2\alpha)}}
 =(2\alpha)^{1/(2\alpha)}
\tag{4.3}
\]
is constant. Thus the circle is an exact self-similar shrinking solution.

**Proof.** On the circle of radius \(R\), \(ds=R\,d\theta\), so the eigenfunctions of \(\Delta_{g_X}\) are \(e^{in\theta}\) with eigenvalues \(-n^2/R^2\). The complex coordinate function \(X=R e^{i\theta}\) is a single \(n=1\) eigenmode. Hence
\[
(-\Delta_{g_X})^\alpha X
 =\left(\frac{1}{R^2}\right)^\alpha R e^{i\theta}
 =R^{1-2\alpha}e^{i\theta}.
\]
Equation (1.3) becomes the radial ordinary differential equation
\[
\dot R=-R^{1-2\alpha}.
\tag{4.4}
\]
Multiplying by \(2\alpha R^{2\alpha-1}\) gives
\[
\frac{d}{dt}\bigl(R^{2\alpha}\bigr)=-2\alpha,
\]
so \(R(t)^{2\alpha}=R_0^{2\alpha}-2\alpha t\). This proves (4.1) and (4.2). Formula (4.3) follows by inserting \(T_\alpha(R_0)-t=R(t)^{2\alpha}/(2\alpha)\). For \(\alpha>1/2\), \(\dot R=-R^{1-2\alpha}\to-\infty\) as \(R\downarrow0\), so the solution is continuous on \([0,T_\alpha]\) but is not \(C^1\) at the extinction time \(T_\alpha\); for \(0<\alpha\le1/2\), \(\dot R\) remains bounded and the formula extends \(C^1\) to the endpoint. ∎

### Corollary 4.2 (Extinction-time sensitivity and the \(\alpha=\tfrac12\) transition)

For the family of circles (4.1),
\[
\frac{\partial R(t;R_0)}{\partial R_0}
 =\left(\frac{R(t)}{R_0}\right)^{1-2\alpha}.
\tag{4.5}
\]
As \(t\uparrow T_\alpha(R_0)\), so \(R(t)\downarrow0\):
\[
\frac{\partial R(t;R_0)}{\partial R_0}
 \longrightarrow
 \begin{cases}
 0,&0<\alpha<\tfrac12,\\
 1,&\alpha=\tfrac12,\\
 +\infty,&\tfrac12<\alpha\le1.
 \end{cases}
\tag{4.6}
\]
Thus \(\alpha=\tfrac12\) is the unique order at which an infinitesimal change of initial radius has neither vanishing nor exploding absolute effect at fixed time near collapse. This is the same threshold that appears in the linearized scaling mode below.

**Proof.** Differentiate (4.1) with respect to \(R_0\) and evaluate the limit \(R(t)\to0\). ∎

---

## 5. Exact linearization around a circle

We now linearize (1.3) around the unit circle. The calculation is performed with the autonomous vector field; for a circle of radius \(R\), all multipliers below are simply multiplied by \(R^{-2\alpha}\).

### Theorem 5.1 (Normal/shape spectrum at the unit circle)

Consider a real radial perturbation of the unit circle
\[
X_\varepsilon(\theta)=(1+\varepsilon h(\theta))e^{i\theta},
\qquad
h(\theta)=\cos(m\theta),\quad m=0,1,2,\dots
\tag{5.1}
\]
(up to tangential reparametrization). Let
\[
A_X:=(-\Delta_{g_X})^\alpha X,\qquad F(X):=-A_X .
\]
Then the normal velocity in radial mode \(m\), defined by projecting \(F(X_\varepsilon)\) onto \(e^{i\theta}\), satisfies
\[
\operatorname{Re}\!\bigl(F(X_\varepsilon)\overline{e^{i\theta}}\bigr)
 =-1+\varepsilon\,\mu_m(\alpha)\cos(m\theta)+O(\varepsilon^2),
\tag{5.2}
\]
where the base value \(-1\) is the inward velocity of the unit circle. Equivalently, the first variation is \(\mu_m(\alpha)\cos(m\theta)\), with
\[
\boxed{
\begin{aligned}
\mu_0(\alpha)&=2\alpha-1,\\
\mu_1(\alpha)&=0,\\
\mu_m(\alpha)&=-\frac{(m-1)(m+1)^{2\alpha}+(m+1)(m-1)^{2\alpha}}{2m},
 \qquad m\ge2.
\end{aligned}}
\tag{5.3}
\]
Equivalently, the linearized normal equation is \(\partial_t h_m=\mu_m(\alpha)h_m\). For a circle of radius \(R\), the corresponding multiplier is
\[
\mu_m(\alpha;R)=R^{-2\alpha}\mu_m(\alpha).
\tag{5.4}
\]

**Proof.** Work at \(R=1\). Write \(e_n=e^{in\theta}\). For \(X_\varepsilon=(1+\varepsilon h)e^{i\theta}\), the pullback speed is
\[
w_\varepsilon=|X_{\varepsilon,\theta}|
 =\sqrt{(1+\varepsilon h)^2+\varepsilon^2 h_\theta^2}
 =1+\varepsilon h+O(\varepsilon^2).
\tag{5.5}
\]
Let \(A_w=(-\Delta_{g_w})^\alpha\). From (2.2),
\[
A_w=w^{-1/2}f(\widetilde\Delta_w)w^{1/2},
\qquad f(\lambda)=(-\lambda)^\alpha .
\]
Since \(w^{-1/2}=1-\frac{\varepsilon h}{2}+O(\varepsilon^2)\) and \(w^{1/2}=1+\frac{\varepsilon h}{2}+O(\varepsilon^2)\),
for \(v_\varepsilon=v_0+\varepsilon v_1\) one obtains
\[
\delta A_h(v_0,v_1)
 =-\frac h2 f(L_0)v_0
  +\mathbb Df(L_0)[\dot{\widetilde\Delta}_h]v_0
  +f(L_0)\!\left(v_1+\frac h2v_0\right).
\tag{5.6}
\]
Take complex \(h=e^{im\theta}\), \(v_0=e_1=e^{i\theta}\), and \(v_1=he_1=e_{m+1}\) (the complex \(h\) is bookkeeping for the two real perturbations \(\cos m\theta\), \(\sin m\theta\); the resulting multipliers for real \(h\) are the same). The three terms in (5.6) are as follows.

* First term: \(f(L_0)e_1=e_1\), so the contribution is \(-\tfrac12 e_{m+1}\).
* Third term: \(v_1+\frac h2v_0=\tfrac32 e_{m+1}\), so the contribution is \(\tfrac32|m+1|^{2\alpha}e_{m+1}\).
* Middle term: by (2.4),
  \[
  \dot{\widetilde\Delta}_{e^{im\theta}}e_1
   =\frac{(m+2)^2}{2}e_{m+1}.
  \]
  By (2.7), its contribution is
  \[
  \frac{(m+2)^2}{2}\,q_\alpha(m+1,1)\,e_{m+1}.
  \]

Consequently the \(e_{m+1}\)-coefficient of \(\delta A_h(e_1,he_1)\) is
\[
B_\alpha(m)
 :=-\frac12+\frac32|m+1|^{2\alpha}
   +\frac{(m+2)^2}{2}q_\alpha(m+1,1).
\tag{5.7}
\]
For a real perturbation \(h=\cos(m\theta)=\tfrac12(e^{im\theta}+e^{-im\theta})\), the variation of the vector field \(A_XX\) is the sum of the \(m\) and \(-m\) contributions:
\[
\delta(A_XX)
 =\frac{\varepsilon}{2}\left(B_\alpha(m)e^{i(m+1)\theta}
                              +B_\alpha(-m)e^{i(1-m)\theta}\right).
\]
Multiplying by \(e^{-i\theta}\) and taking the real part (the radial projection onto \(e_r\)) yields
\[
\frac{B_\alpha(m)+B_\alpha(-m)}{2}\cos(m\theta).
\]
Since \(F=-A_X\), the normal velocity multiplier is
\[
\mu_m(\alpha)
 =-\frac{B_\alpha(m)+B_\alpha(-m)}{2}.
\tag{5.8}
\]

It remains to simplify (5.8). For \(m=0\),
\[
B_\alpha(0)=-\frac12+\frac32+2(-\alpha)=1-2\alpha,
\]
so \(\mu_0=2\alpha-1\). For \(m=1\),
\[
q_\alpha(2,1)=\frac{1-2^{2\alpha}}{3},\qquad q_\alpha(0,1)=-1,
\]
hence
\[
B_\alpha(1)=1,\qquad B_\alpha(-1)=-1,\qquad \mu_1=0.
\]
For \(m\ge3\), using
\[
q_\alpha(m+1,1)=\frac{1-(m+1)^{2\alpha}}{m(m+2)},\qquad
q_\alpha(1-m,1)=\frac{1-(m-1)^{2\alpha}}{m(m-2)},
\]
a direct simplification gives
\[
B_\alpha(m)+B_\alpha(-m)
 =\frac{(m-1)(m+1)^{2\alpha}+(m+1)(m-1)^{2\alpha}}{m}.
\tag{5.9}
\]
The case \(m=2\) is checked directly using \(q_\alpha(3,1)\) and \(q_\alpha(-1,1)=-\alpha\), and agrees with the same formula:
\[
\mu_2(\alpha)=-\frac{3^{2\alpha}+3}{4}.
\]
Substituting (5.9) into (5.8) proves (5.3). Scaling by \(R\) (Proposition 3.1(3)) gives (5.4). ∎

### Corollary 5.2 (Stability, instability, and the sharp scale threshold)

Let \(0<\alpha\le1\).

1. **Nonconstant shape modes.** For every \(m\ge2\),
   \[
   \mu_m(\alpha)=-\frac{(m-1)(m+1)^{2\alpha}+(m+1)(m-1)^{2\alpha}}{2m}<0.
   \tag{5.10}
   \]
   Thus every nonconstant, nontranslation Fourier shape mode is linearly damped at every order \(0<\alpha\le1\).

2. **Translations.** \(\mu_1(\alpha)=0\) for all \(\alpha\), reflecting Euclidean translation invariance.

3. **Scaling mode and sharp threshold.** The constant-radial mode has
   \[
   \mu_0(\alpha)=2\alpha-1
   =\begin{cases}
    <0,&0<\alpha<\tfrac12,\\
    =0,&\alpha=\tfrac12,\\
    >0,&\tfrac12<\alpha\le1.
   \end{cases}
   \tag{5.11}
   \]
   Hence \(\alpha=\tfrac12\) is a sharp transition between linear damping and linear growth of uniform-radius perturbations in the unnormalized flow. At \(\alpha=\tfrac12\), \(\mathrm{FCS}_{1/2}\) is a first-order nonlocal flow and the circular speed is independent of radius (\(\dot R=-1\)).

4. **Classical check.** At \(\alpha=1\),
   \[
   \mu_0(1)=1,\qquad \mu_m(1)=1-m^2\quad(m\ge1),
   \tag{5.12}
   \]
   which is the classical linearization of curve shortening about a circle.

5. **Half-Laplacian model.** At \(\alpha=\tfrac12\),
   \[
   \mu_0=\mu_1=0,\qquad
   \mu_m=-\frac{m^2-1}{m}=-\left(m-\frac1m\right)\quad(m\ge2).
   \tag{5.13}
   \]

6. **Small-order limit.** As \(\alpha\downarrow0\), for every fixed \(m\ge2\),
   \[
   \mu_m(\alpha)\longrightarrow -1,
   \tag{5.14}
   \]
   while \(\mu_0(0^+)=-1\). This matches the order-zero spectral projection onto the orthogonal complement of constants.

**Proof.** Negativity in (5.10) is immediate because \(m-1>0\) and \(m+1>0\). The remaining statements follow by substitution in (5.3). ∎

**Remark 5.3 (What the linearization does and does not say).** Theorem 5.1 is an exact first-variation statement at a circle. It does not by itself prove that a noncircular smooth curve exists or converges globally; fractional quasilinear parabolic estimates are outside the scope of this report. Notice also that a circle is not a stationary solution: the radial mode is scaling, and its sign must be interpreted relative to the evolving family (Corollary 4.2 gives the exact nonlinear analogue).

---

## 6. A fractional non-normality obstruction

For classical curve shortening, \(\Delta_{g_X}X=X_{ss}\) is pointwise parallel to the normal (or zero if parametrized by a constant), so the flow is purely normal. For fractional powers this is false already at first order in an elliptical perturbation.

### Proposition 6.1 (Nonzero tangential part for every \(0<\alpha<1\))

For \(\varepsilon\) small, let
\[
X_\varepsilon(\theta)=\bigl(1+\varepsilon\cos 2\theta\bigr)e^{i\theta},
\tag{6.1}
\]
and let
\[
A_\varepsilon:=(-\Delta_{g_{X_\varepsilon}})^\alpha X_\varepsilon,\qquad
T_\varepsilon:=\frac{\partial_\theta X_\varepsilon}
 {|\partial_\theta X_\varepsilon|}.
\tag{6.2}
\]
Then the tangential component of \(A_\varepsilon\) along the unit tangent has the first-order expansion
\[
\boxed{
\langle A_\varepsilon,T_\varepsilon\rangle
 =\varepsilon\,\frac{3^{2\alpha}-9}{4}\,\sin(2\theta)+O(\varepsilon^2).
 }
\tag{6.3}
\]
Consequently this first-order tangential component vanishes identically if and only if
\[
3^{2\alpha}=9 \iff \alpha=1
\tag{6.4}
\]
(for real \(\alpha>0\)). In particular, for every \(0<\alpha<1\), the raw operator \((-\Delta_{g_X})^\alpha X\) is not a normal vector field on the perturbed curve.

**Proof.** Write \(A_\varepsilon=e^{i\theta}[1+\varepsilon S(\theta)+O(\varepsilon^2)]\) with \(S=O(1)\). From the computation in the proof of Theorem 5.1 for \(m=2\), with \(h=\cos2\theta\),
\[
S(\theta)
 =\frac12\left(B_\alpha(2)e^{2i\theta}+B_\alpha(-2)e^{-2i\theta}\right),
\]
so
\[
\operatorname{Im}S(\theta)
 =\frac{B_\alpha(2)-B_\alpha(-2)}{2}\sin(2\theta).
\tag{6.5}
\]
Directly from (5.7),
\[
B_\alpha(2)=\frac12+\frac12\,3^{2\alpha},\qquad
B_\alpha(-2)=1,
\]
and hence
\[
\frac{B_\alpha(2)-B_\alpha(-2)}{2}
 =\frac{3^{2\alpha}-1}{4}.
\tag{6.6}
\]
On the other hand,
\[
\partial_\theta X_\varepsilon
 =e^{i\theta}\bigl[i(1+\varepsilon h)+\varepsilon h_\theta\bigr],
 \qquad h=\cos2\theta,
\]
and \(|\partial_\theta X_\varepsilon|=1+\varepsilon h+O(\varepsilon^2)\). Therefore
\[
T_\varepsilon
 =e^{i\theta}\bigl[i+\varepsilon h_\theta+O(\varepsilon^2)\bigr].
\tag{6.7}
\]
Using the real Euclidean inner product \(\langle z,w\rangle=\operatorname{Re}(z\bar w)\), with \(h_\theta=-2\sin2\theta\), we get
\[
\langle A_\varepsilon,T_\varepsilon\rangle
 =\varepsilon\left(h_\theta+\operatorname{Im}S(\theta)\right)+O(\varepsilon^2)
 =\varepsilon\left[-2+\frac{3^{2\alpha}-1}{4}\right]\sin(2\theta)+O(\varepsilon^2).
\]
Since \(-2+ (3^{2\alpha}-1)/4=(3^{2\alpha}-9)/4\), this proves (6.3). The expression vanishes for all \(\theta\) precisely when \(3^{2\alpha}=9\), i.e. \(\alpha=1\). ∎

**Interpretation.** Tangential velocity changes only the parameterization and hence is not an obstruction to defining a geometric flow: one passes to the normal component or a tangential gauge. What Proposition 6.1 shows is that, unlike the classical second-order curvature operator, no purely normal vector-field realization of the fractional power exists already at linear order around a circle for \(0<\alpha<1\). Any geometric formulation must explicitly quotient tangential reparametrizations.

---

## 7. Computational verification

The script `source_verify.py` performs three independent checks and prints the results saved in `source_verification_output.txt`.

1. **Divided differences and closed formula.** For \(\alpha\in\{0.1,0.25,0.5,0.75,0.9,1,1.25\}\) and \(0\le m\le12\), it verifies
   \[
   \mu_m(\alpha)=-\frac{B_\alpha(m)+B_\alpha(-m)}2
   \]
   against (5.3), with maximum error \(5.7\times10^{-14}\). It also verifies the exact identities \(\mu_m(1)=1-m^2\) and \(\mu_m(\tfrac12)=-(m-\tfrac1m)\) for \(m\ge2\), and scans the sign of \(\mu_m\) for \(2\le m<50\).

2. **Direct Fourier-spectral discretization.** On \(N=128\) periodic points, it forms the skew-symmetric Fourier differentiation matrix \(D_N\), constructs
   \[
   M_N=W^{-1/2}D_NW^{-1/2},\qquad
   \widetilde L_N=M_N^2,
   \]
   diagonalizes \(\widetilde L_N\), applies the spectral power \((-\widetilde L_N)^\alpha\), and transforms back by \(W^{-1/2}\). This numerically applies \((-\Delta_{g_X})^\alpha\) to \(X_\varepsilon\) for \(\varepsilon=10^{-6}\) and compares the radial first variation with (5.3) for \(m=0,\dots,5\), \(\alpha\in\{0.25,0.5,0.75,1\}\). Maximum discrepancy: \(1.0\times10^{-6}\), consistent with \(O(\varepsilon)\) truncation. It also checks the tangential coefficient (6.3) with maximum error \(1.9\times10^{-7}\).

3. **Circle solution.** For several \(\alpha\) and \(R_0\), it verifies the first integral \(R^{2\alpha}+2\alpha t=R_0^{2\alpha}\) to \(2.2\times10^{-16}\) and compares a centered finite-difference derivative of (4.1) with \(\dot R=-R^{1-2\alpha}\) to \(9\times10^{-11}\).

All checks pass.

---

## 8. Open points

1. **Local and global well-posedness for noncircular curves.** Equation (1.3) is a quasilinear nonlocal parabolic equation on a moving one-dimensional closed curve. A rigorous short-time existence theorem in \(H^q\), \(q>2\), requires choosing a tangential gauge and proving estimates for the metric-dependent spectral fractional power. No such proof is attempted here.
2. **Nonlinear stability and extinction.** The exact spectrum (5.3) suggests convergence to a circle and finite extinction, but does not prove it. In particular, the question whether every smooth embedded curve remains embedded and becomes asymptotically circular for \(0<\alpha<1\) is open in this report.
3. **Convexity preservation.** Classical curve shortening preserves convexity. It is not known here whether any fractional-order analogue shares this property; the nonlocal tangential effect in Proposition 6.1 is a warning that classical maximum-principle arguments do not apply directly.
4. **Gradient-flow formulation.** It would be interesting to identify (1.3) as a gradient flow in an intrinsic fractional Sobolev metric and to decide whether a natural energy decreases. The metric dependence of the spectral operator makes this nontrivial.
5. **Higher-order and higher-codimension variants.** The definition extends formally to \(\alpha>1\) and to curves in \(\mathbb R^n\). The spectrum (5.3) remains negative for \(m\ge2\) at every real \(\alpha>0\), but the non-normality and absence of a maximum principle for \(\alpha>1\) require separate analysis.
6. **Comparison with fractional mean-curvature flows.** Literature flows driven by fractional mean curvature arise as first variations of fractional perimeter and are different from the spectral-order flow (1.3). Comparing their extinction profiles and threshold behaviour is an open direction.
7. **Surfaces and homogeneous spaces.** Replacing curves by hypersurfaces in a closed Riemannian manifold requires a tensorial definition of \((-\Delta_g)^\alpha X\) and treatment of the ambient curvature term at \(\alpha=1\), where \(\Delta_g X\) is not simply mean curvature in general.
