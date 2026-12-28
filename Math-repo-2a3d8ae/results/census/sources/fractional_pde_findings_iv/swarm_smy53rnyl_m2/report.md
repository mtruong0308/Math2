# Nonlinear orbital instability of fractional cubic NLS plane waves for $0<\alpha<1$

**Member m2, swarm `smy53rnyl`, direction d6 (target P7).**

## 0. What is proved

Consider the defocusing cubic space-fractional NLS on the circle $\mathbb T_{2\pi}=\mathbb R/(2\pi\mathbb Z)$,
\[
i\,\partial_t u=A_\alpha u+|u|^2u,\qquad \widehat{A_\alpha u}_n=|n|^\alpha\widehat u_n,
\qquad 0<\alpha<1,
\tag{0.1}
\]
and the exact plane wave
\[
u_{A,k}(t,x)=A\,e^{i(kx-\omega t)},\qquad \omega=|k|^\alpha+A^2,\qquad A>0,\quad k\in\mathbb Z\setminus\{0\}.
\tag{0.2}
\]
The archived Part VIII linear analysis proves that for $|k|=1$ the linearized operator around $u_{A,k}$ has a pair of complex time eigenvalues with positive real part precisely when
\[
A>A_c(1,\alpha):=\frac12\sqrt{2-2^\alpha},
\tag{0.3}
\]
with growth rate
\[
\gamma=\gamma(A,\alpha):=\frac12\sqrt{(2-2^\alpha)\bigl(4A^2-(2-2^\alpha)\bigr)}>0.
\tag{0.4}
\]
The open point (1) of Part VIII asked for a nonlinear instability statement rather than only linear spectral instability.

**Theorem 1 (nonlinear orbital instability modulo global phase, with mass preserved).**
Fix $0<\alpha<1$, $k=\pm1$, $A>A_c(1,\alpha)$, and let $u_{A,k}$ be the plane wave (0.2). Let $s=2$ (the proof also works for every $s>\tfrac12$). There exists an explicit constant $\varepsilon>0$ depending only on $\alpha,A$ and the chosen Sobolev norm such that the following holds.

For every $\delta>0$ there is an initial datum $u_0\in H^2(\mathbb T_{2\pi})$ satisfying
\[
\mathcal M(u_0):=\int_0^{2\pi}|u_0(x)|^2\,dx
 =\int_0^{2\pi}|u_{A,k}(0,x)|^2\,dx=2\pi A^2,
\tag{0.5}
\]
\[
\inf_{\theta\in\mathbb R}\bigl\|u_0-e^{i\theta}Ae^{ikx}\bigr\|_{H^2}<\delta,
\tag{0.6}
\]
such that the maximal local solution $u(t)$ of (0.1) with $u(0)=u_0$ reaches, at some finite $t>0$,
\[
\inf_{\theta\in\mathbb R}\bigl\|u(t)-e^{i\theta}u_{A,k}(t,\cdot)\bigr\|_{H^2}
>\varepsilon .
\tag{0.7}
\]
Here the norm is the Fourier Sobolev norm
\[
\|f\|_{H^2}^2=\sum_{n\in\mathbb Z}(1+n^2)^2|\widehat f_n|^2
\quad\text{on }\mathbb T_{2\pi}.
\tag{0.8}
\]

Thus the linear exponential instability of Part VIII is genuine at the nonlinear level, after quotienting out the global phase symmetry and restricting to the exact mass shell of the plane wave. No assertion is made that the linear threshold (0.3) is also the boundary of nonlinear orbital stability below threshold, nor is the exact escape radius optimal. The proof removes the trivial $m=0$ linear growth (already present for every $\alpha>0$) by fixing the mass and the phase; the instability proved here is created by the genuinely negative-curvature sideband $m=\pm1$ with $S_1=2^\alpha-2<0$.

The result settles the nonlinear-instability part of Open Point (1) of Part VIII of the first volume, extending the accepted linear report `smy4zvbn2/m2`.

---

## 1. Definitions, norms and elementary ingredients

### 1.1 Fourier conventions

For $f\in L^2(\mathbb T_{2\pi})$ write
\[
\widehat f_n=\frac1{2\pi}\int_0^{2\pi}f(x)e^{-inx}\,dx,\qquad
f=\sum_{n\in\mathbb Z}\widehat f_n e^{inx},\qquad
\int_0^{2\pi}|f|^2=2\pi\sum_{n\in\mathbb Z}|\widehat f_n|^2.
\tag{1.1}
\]
For $s\ge0$ use the Fourier norm \(\|f\|_{H^s}^2=\sum_n(1+n^2)^s|\widehat f_n|^2\). We write \(\|w\|_{H^2,0}^2=\sum_{m\ne0}(1+m^2)^2|\widehat w_m|^2\) for the zero-mean part; the symbol \(X\) below denotes the space of zero-mean complex-valued $H^2$ functions with this norm.

For $w\in H^2$ we also use \(\|w\|_{2,c}:=(\sum_n|\widehat w_n|^2)^{1/2}\le\|w\|_{H^2}\).

### 1.2 Explicit periodic product inequalities

Set
\[
E_0:=\Bigl(\sum_{n\in\mathbb Z}\frac1{(1+n^2)^2}\Bigr)^{1/2},\qquad
E_1:=\Bigl(\sum_{n\in\mathbb Z}\frac{n^2}{(1+n^2)^2}\Bigr)^{1/2},\qquad
C_{\mathrm{alg}}:=6(E_0+E_1).
\tag{1.2}
\]
These series converge, so $E_0,E_1,C_{\mathrm{alg}}$ are finite explicit constants. By Cauchy–Schwarz,
\[
\|f\|_{L^\infty}\le\sum_n|\widehat f_n|\le E_0\|f\|_{H^2},\qquad
\|f'\|_{L^\infty}\le\sum_n|n||\widehat f_n|\le E_1\|f\|_{H^2}.
\tag{1.3}
\]
Moreover $H^2(\mathbb T_{2\pi})$ is a Banach algebra under pointwise multiplication and
\[
\|fg\|_{H^2}\le C_{\mathrm{alg}}\|f\|_{H^2}\|g\|_{H^2},
\qquad f,g\in H^2.
\tag{1.4}
\]
Indeed, with \(\|h\|_{2,c}:=(\sum_n|\widehat h_n|^2)^{1/2}\) one has
\(\|f\|_{H^2}^2=\|f\|_{2,c}^2+2\|f'\|_{2,c}^2+\|f''\|_{2,c}^2\); applying the pointwise product rule and then the coefficient Cauchy–Schwarz bound gives
\[
\|fg\|_{H^2}\le \|fg\|_{2,c}+\sqrt2\|(fg)'\|_{2,c}+\|(fg)''\|_{2,c},
\]
and each derivative term is bounded using (1.3) and \(\|h\|_{2,c}\le\|h\|_{H^2}\); collecting terms gives \(C_{\mathrm{alg}}\) (the displayed factor $6$ is conservative). Iteration gives, for $f,g,h\in H^2$,
\[
\|fgh\|_{H^2}\le C_{\mathrm{alg}}^2\|f\|_{H^2}\|g\|_{H^2}\|h\|_{H^2},\qquad
\|\,|f|^2f\,\|_{H^2}\le C_{\mathrm{alg}}^2\|f\|_{H^2}^3.
\tag{1.5}
\]

### 1.3 Exact plane waves and conserved mass

Let \(u_*(t,x)=A e^{i(kx-\omega t)}\) with \(\omega=|k|^\alpha+A^2\). Substitution into (0.1) gives
\[
i\partial_t u_*=\omega u_*=|k|^\alpha A e^{i(kx-\omega t)}+A^3e^{i(kx-\omega t)}
 =A_\alpha u_*+|u_*|^2u_*.
\]
Equation (0.1) conserves mass: multiplying by $\bar u$, taking the imaginary part, and integrating over the circle gives
\[
\frac{d}{dt}\int_0^{2\pi}|u|^2dx=2\operatorname{Re}\int_0^{2\pi}\bar u\,u_t\,dx=0,
\tag{1.6}
\]
because \(\int\bar u A_\alpha u\) is real. In the rotating frame \(u(t,x)=e^{i(kx-\omega t)}\psi(t,x)\), where \(\psi\) is $2\pi$-periodic, one has
\[
i\psi_t=(A_\alpha^{(k)}-\omega)\psi+|\psi|^2\psi,
\tag{1.7}
\]
where \(A_\alpha^{(k)}\) is the Fourier multiplier
\[
\widehat{A_\alpha^{(k)}\psi}_n=|k+n|^\alpha\widehat\psi_n,\qquad n\in\mathbb Z.
\tag{1.8}
\]
This is exactly equation (1.3) of the archived Part VIII / linear report.

---

## 2. A mass- and phase-fixed reduction

### 2.1 The section

Let $u$ be a solution of (0.1) with the same mass $2\pi A^2$ as the plane wave, and let $\psi$ be its rotating-frame profile. Near the plane wave we have
\[
\sum_{n\in\mathbb Z}|\widehat\psi_n|^2=A^2.
\tag{2.1}
\]
Multiplying $\psi$ by a constant phase does not change the set of possible distances to $e^{i\theta}A$, nor the equation up to the phase gauge. Choose the unique phase multiple
\[
\phi=e^{i\theta(t)}\psi
\tag{2.2}
\]
such that \(\operatorname{Im}\widehat\phi_0=0\) and \(\widehat\phi_0>0\). Writing \(\phi=A+\widetilde w\), with \(\widetilde w_n=\widehat\phi_n\) for $n\ne0$ and mean \(\widehat\phi_0-A\), condition (2.1) determines the mean exactly:
\[
\rho(w):=\widehat\phi_0=\Bigl(A^2-\sum_{m\ne0}|\widehat\phi_m|^2\Bigr)^{1/2}.
\tag{2.3}
\]
Here \(w:=P_{\ne0}\widetilde w\in X\), i.e. $w$ records the nonzero Fourier modes only. For $\|w\|_{H^2}$ small, $\rho(w)>A/2>0$ and $\rho$ is analytic in $w$.

Let \(\theta'(t)=\nu(t)\). Since the equation is $U(1)$-equivariant, $\phi$ satisfies
\[
i\phi_t=(A_\alpha^{(k)}-\omega)\phi+|\phi|^2\phi-\nu(t)\phi.
\tag{2.4}
\]
Write
\[
F(\phi):=|\phi|^2\phi=\phi^2\bar\phi,\qquad F_n:=\widehat{F(\phi)}_n.
\tag{2.5}
\]
The $n=0$ component of (2.4) is
\[
i\dot\phi_0=-A^2\phi_0+F_0-\nu\phi_0.
\tag{2.6}
\]
Because $\phi_0=\rho(w)$ is real, the real part of (2.6) determines the scalar gauge speed uniquely:
\[
\nu(w)=\frac{\operatorname{Re}F_0}{\rho(w)}-A^2.
\tag{2.7}
\]
The remaining imaginary part of (2.6) is automatically compatible with the algebraic constraint (2.3): differentiating (2.3) and using the $m\ne0$ equations below gives $\dot\rho=\operatorname{Im}F_0$, while (2.7) turns (2.6) into $i\dot\rho=i\operatorname{Im}F_0$. Thus (2.3), (2.7) and the nonzero-mode equations are consistent and define a closed system.

### 2.2 The reduced equation on nonzero modes

For $m\ne0$, equation (2.4) reads
\[
i\dot a_m=\bigl(|k+m|^\alpha-\omega\bigr)a_m+F_m-\nu a_m ,
\qquad a_m:=\widehat\phi_m=\widehat w_m.
\tag{2.8}
\]
Write \(\widetilde w:=\phi-A\), including its mean component. More precisely, with \(\widehat\phi_0=\rho=A+c(w)\), put
\[
\widetilde w(x):=\phi(x)-A=\sum_{m\in\mathbb Z}\widetilde w_m e^{imx},\qquad
\widetilde w_0=c(w):=\rho(w)-A,\qquad \widetilde w_m=a_m\ (m\ne0).
\]
Then
\[
F(\phi)=(A+\widetilde w)|A+\widetilde w|^2
=A^3+A^2(2\widetilde w+\bar{\widetilde w})
  +A(\widetilde w^2+2|\widetilde w|^2)+|\widetilde w|^2\widetilde w.
\tag{2.9}
\]
For $m\ne0$, the coefficient of $A^2(2\widetilde w+\bar{\widetilde w})$ is precisely $A^2(2a_m+\overline{a_{-m}})$; the constant part $\widetilde w_0$ contributes only to $m=0$. Hence (2.8) becomes
\[
i\dot a_m=\bigl(|k+m|^\alpha-|k|^\alpha+A^2\bigr)a_m
 +A^2\overline{a_{-m}}+N_m(w),\qquad m\ne0,
\tag{2.10}
\]
where
\[
N(w):=P_{\ne0}\Bigl[A(\widetilde w^2+2|\widetilde w|^2)
 +|\widetilde w|^2\widetilde w-\nu(w)\widetilde w\Bigr]\in X.
\tag{2.11}
\]

**Lemma 2.1 (nonlinear remainder).** There exist \(r_A>0\) and an explicit constant \(L_A<\infty\), depending only on $A$ and $C_{\mathrm{alg}}$, such that for all $w,z\in X$ with $\|w\|_{H^2},\|z\|_{H^2}\le r_A$,
\[
\|N(w)\|_{H^2}\le L_A\|w\|_{H^2}^2,
\qquad
\|N(w)-N(z)\|_{H^2}\le L_A\bigl(\|w\|_{H^2}+\|z\|_{H^2}\bigr)\|w-z\|_{H^2}.
\tag{2.12}
\]
In particular $N(0)=0$ and $DN(0)=0$.

*Proof.* Take \(r\le r_A:=\min(1,A/2)\). Then \(\rho\ge A/2\) and
\[
|c(w)|=|\rho-A|=\frac{\|w\|_{2,c}^2}{A+\rho}\le \frac{r^2}{A}.
\tag{2.13}
\]
Thus \(\|\widetilde w\|_{H^2}\le \|w\|_{H^2}+|c|\le 2r\). The mean component of (2.9) is
\[
F_0=A^3+A^2(2c+c)+A[(\widetilde w^2)_0+2(|\widetilde w|^2)_0]+(|\widetilde w|^2\widetilde w)_0.
\]
Using (1.4)–(1.5) (and \(|(\cdot)_0|\le\|\cdot\|_{2,c}\le\|\cdot\|_{H^2}\)) one gets
\[
|F_0-A^2\rho|\le C_0 r^2,
\]
with an explicit $C_0=C_0(A,C_{\mathrm{alg}})$ (for instance $C_0=2A+12AC_{\mathrm{alg}}+8C_{\mathrm{alg}}^2$). Dividing by $\rho\ge A/2$ gives
\[
|\nu(w)|=\frac{|F_0-A^2\rho|}{\rho}\le \frac{2C_0}{A}r^2=:L_\nu r^2.
\tag{2.14}
\]
Applying (1.4)–(1.5) to (2.11) now yields
\[
\|N(w)\|_{H^2}\le 12AC_{\mathrm{alg}}r^2+8C_{\mathrm{alg}}^2r^2+2L_\nu r^2
=:L_0 r^2.
\tag{2.15}
\]
The second inequality follows by differentiating the polynomial/rational expression (2.11) and applying (1.4)–(1.5) on $B_X(0,r_A)$; every derivative term is $O(r)$ in the above constants, so, for example, a common constant
\[
L_A:=100\,\bigl(1+A+C_{\mathrm{alg}}+L_\nu\bigr)^4
\tag{2.15a}
\]
is more than sufficient for both inequalities of (2.12). ∎

### 2.3 The linearization and its pairing

For $m\ge1$ put
\[
b_m:=a_m,\qquad c_m:=\overline{a_{-m}},\qquad
v_m:=\binom{b_m}{c_m}\in\mathbb C^2.
\tag{2.16}
\]
Then (2.10) with $N=0$ is equivalent to
\[
i\dot v_m=M_mv_m,
\tag{2.17}
\]
with the real matrix
\[
M_m=
\begin{pmatrix}
a_m^{(k)}+A^2&A^2\\
-A^2&-a_{-m}^{(k)}-A^2
\end{pmatrix},
\qquad
a_m^{(k)}:=|k+m|^\alpha-|k|^\alpha,\quad
a_{-m}^{(k)}:=|k-m|^\alpha-|k|^\alpha .
\tag{2.18}
\]
This is exactly the pair matrix of the archived linear report. Its trace and discriminant are
\[
T_m:=a_m^{(k)}-a_{-m}^{(k)},\qquad
\Delta_m:=(\operatorname{tr}M_m)^2-4\det M_m
=S_m\bigl(S_m+4A^2\bigr),
\tag{2.19}
\]
where
\[
S_m:=a_m^{(k)}+a_{-m}^{(k)}
=|k+m|^\alpha+|k-m|^\alpha-2|k|^\alpha.
\tag{2.20}
\]
The $H^2$ norm (0.8) is block diagonal in the pairs:
\[
\|w\|_{H^2}^2=\sum_{m\ge1}(1+m^2)^2\bigl(|b_m|^2+|c_m|^2\bigr).
\tag{2.21}
\]

---

## 3. An abstract unstable-manifold lemma

We isolate the infinite-dimensional step; its proof uses only a contraction argument and avoids any center-manifold or compactness hypothesis.

**Lemma 3.1 (one-dimensional unstable manifold and escape).**
Let $X$ be a complex Banach space, $S(t)$ a strongly continuous semigroup on $X$ for $t\ge0$, and suppose
\[
X=U\oplus Y,\qquad \dim_{\mathbb C}U=1,
\]
are $S(t)$-invariant closed subspaces. Assume that for some $\gamma>0$, $M\ge1$:
\[
S(t)|_U=e^{\lambda t},\quad \operatorname{Re}\lambda=\gamma>0,
\qquad
\|S(t)|_U\|\le e^{\gamma t}\quad(t\le0),
\qquad
\|S(t)|_Y\|\le M\quad(t\ge0).
\tag{3.1}
\]
Let $N$ be defined and continuous in a neighborhood of $0$ in $X$, with $N(0)=0$ and constants $L,r_N>0$ such that
\[
\|N(x)\|\le L\|x\|^2,\qquad
\|N(x)-N(z)\|\le L(\|x\|+\|z\|)\|x-z\|
\quad(\|x\|,\|z\|\le r_N).
\tag{3.2}
\]
Assume mild local solutions of
\[
\dot x=A x+N(x),\qquad x(0)=x_0,
\tag{3.3}
\]
exist, are unique, and extend until leaving every ball. Then there exists $\varepsilon>0$ such that for every $\delta>0$ there is $x_0\in X$ with $\|x_0\|<\delta$ whose maximal forward mild solution reaches $\|x(t)\|\ge\varepsilon$ at finite time $t>0$.

*Proof.*

**Step 1: unstable graph via backward fixed point.**
Let \(P_U,P_Y\) be the projections onto $U,Y$. Write \(\widetilde L:=L\max\{\|P_U\|,\|P_Y\|\}\); then \(N_U:=P_UN\) and \(N_Y:=P_YN\) satisfy (3.2) with $L$ replaced by \(\widetilde L\). Choose
\[
\eta\in(0,\gamma/2)\qquad(\text{for example }\eta=\gamma/4),
\tag{3.4}
\]
and consider the Banach space
\[
\mathcal E_\eta:=\{x:(-\infty,0]\to X\text{ continuous}:\ 
\|x\|_\eta:=\sup_{t\le0}e^{-\eta t}\|x(t)\|<\infty\}.
\tag{3.5}
\]
For \(u_0\in U\), define
\[
(\Phi_{u_0}x)_U(t):=e^{\lambda t}u_0+\int_0^t S(t-s)|_U N_U(x(s))\,ds,
\tag{3.6}
\]
\[
(\Phi_{u_0}x)_Y(t):=\int_{-\infty}^t S(t-s)|_Y N_Y(x(s))\,ds.
\tag{3.7}
\]
These integrals converge for $x\in\mathcal E_\eta$: in (3.6), $t-s\le0$ for $s\in[t,0]$ so the unstable kernel decays as $e^{\gamma(t-s)}$ while $s$ stays in $[t,0]$; in (3.7), $t-s\ge0$ and $N_Y(x(s))=O(e^{2\eta s})$ with $2\eta>0$.

Let \(K:=\widetilde L\bigl((\gamma-2\eta)^{-1}+M/(2\eta)\bigr)\). If \(\|x\|_\eta\le\rho\), then \(\|x(s)\|\le \rho e^{\eta s}\) and the elementary estimates
\[
e^{-\eta t}\int_t^0 e^{\gamma(t-s)}e^{2\eta s}\,ds
 \le \frac1{\gamma-2\eta},
\qquad
e^{-\eta t}\int_{-\infty}^t e^{2\eta s}\,ds
 \le \frac1{2\eta}
\quad(t\le0)
\tag{3.8}
\]
give
\[
\|\Phi_{u_0}x\|_\eta\le \|u_0\|+K\rho^2.
\tag{3.9}
\]
If $x,z$ both lie in the $\rho$-ball,
\[
\|\Phi_{u_0}x-\Phi_{u_0}z\|_\eta
 \le 2K\rho\,\|x-z\|_\eta.
\tag{3.10}
\]
Choose $\rho>0$ so small that $2K\rho\le\frac12$ and $K\rho\le\frac14$. Then for every $u_0$ with $\|u_0\|\le\rho/4$, $\Phi_{u_0}$ is a contraction of the closed $\rho$-ball into itself. Banach's theorem yields a unique fixed point \(x^{(u_0)}\) with \(\|x^{(u_0)}\|_\eta\le\rho\).

For sufficiently small $u_0$ one also has the linear bound \(\|x^{(u_0)}\|_\eta\le 2\|u_0\|\) (put this quantity into (3.9) when $K\cdot 2\|u_0\|\le1/2$). Consequently, writing
\[
x^{(u_0)}(0)=u_0+h(u_0)\in U\oplus Y,
\tag{3.11}
\]
formula (3.7) gives the explicit quadratic bound
\[
\|h(u_0)\|\le \frac{M \widetilde L}{2\eta}\,(2\|u_0\|)^2
      =:C_h\|u_0\|^2.
\tag{3.12}
\]
Also $h(0)=0$ and $h$ is continuous near $0$. The graph $\{u+h(u)\}$ is a local unstable manifold. To see this explicitly, let $x$ be a forward mild solution starting at $G(u):=u+h(u)$ and remaining small on $0\le t\le T$. Extend it backward by $x(t):=x^{(u)}(t)$ for $t\le0$. For a sufficiently small time shift $\tau\ge0$, the function $z_\tau(s):=x(\tau+s)$, $s\le0$, belongs to the same fixed-point ball of $\mathcal E_\eta$ (the weight changes by at most a fixed factor $e^{\eta\tau}$) and solves the fixed-point equations with parameter $P_Ux(\tau)$. Uniqueness of the fixed point gives
\[
x(\tau)=G(P_Ux(\tau))\qquad(0\le\tau\le\tau_0)
\tag{3.12a}
\]
for a small uniform $\tau_0>0$ as long as $x$ stays in the small ball. Repeating this argument on finitely many consecutive intervals proves invariance of the graph until the trajectory leaves the ball.

**Step 2: radial growth on the graph.**
For $\|u\|\le r$ small, (3.12) yields \(\|u+h(u)\|\le2\|u\|\). Therefore, by (3.2),
\[
\|N_U(u+h(u))\|\le \|P_U\|\,L\,\|u+h(u)\|^2\le 4\|P_U\|L\,\|u\|^2.
\tag{3.13}
\]
On the unstable graph the $U$-component satisfies the finite-dimensional equation
\[
\dot u=A_Uu+N_U(u+h(u)),\qquad A_Uu=\lambda u.
\tag{3.14}
\]
Hence, writing $r(t):=\|u(t)\|$ and using $\operatorname{Re}\lambda=\gamma$,
\[
\frac{d}{dt}r(t)
 =\frac{\operatorname{Re}\langle\lambda u+N_U(\cdot),u\rangle_{\mathbb C}}{r(t)}
 \ge \gamma r(t)-4\|P_U\|L\,r(t)^2.
\tag{3.15}
\]
Set \(C_R:=4\|P_U\|L\) and choose
\[
r_{\rm esc}<\min\{r,\ \gamma/(2C_R)\}.
\tag{3.16}
\]
Then whenever $0<r(t)<r_{\rm esc}$ one has \(r'(t)\ge \frac{\gamma}{2}r(t)>0\), so starting from any nonzero \(u_0\) small the trajectory reaches \(r_{\rm esc}\) in finite time. At that time \(P_Ux(t)=u(t)\), so
\[
r_{\rm esc}=\|P_Ux(t)\|\le\|P_U\|\,\|x(t)\|,
\qquad\text{thus}\qquad
\|x(t)\|\ge \frac{r_{\rm esc}}{\|P_U\|}=:\varepsilon>0.
\tag{3.17}
\]
Finally, for any $\delta>0$ take $u_0\ne0$ so small that $\|u_0+h(u_0)\|<\delta$; then (3.17) gives the required escape. ∎

Notice that the neutral subspace $Y$ needs no exponential decay forward; only the uniform bound $\|S_Y(t)\|\le M$ for $t\ge0$ is used in (3.7). This is why the lemma applies to the dispersive fractional NLS on the torus.

---

## 4. Verification of the hypotheses for the fractional NLS

We now specialize to $k=1$ (the case $k=-1$ follows by $x\mapsto-x$), $0<\alpha<1$ and $A>A_c(1,\alpha)$.

### 4.1 The linear pair blocks and the single unstable mode

For $k=1$:
\[
S_1=|2|^\alpha+|0|^\alpha-2|1|^\alpha=2^\alpha-2=:-(2-2^\alpha)<0,
\qquad
T_1=|2|^\alpha-|0|^\alpha=2^\alpha.
\tag{4.1}
\]
Thus
\[
\Delta_1=S_1(S_1+4A^2)
 =-(2-2^\alpha)\bigl(4A^2-(2-2^\alpha)\bigr)<0
\]
if and only if \(A>A_c(1,\alpha)=\frac12\sqrt{2-2^\alpha}\). Define
\[
\gamma:=\frac12\sqrt{-\Delta_1}
 =\frac12\sqrt{(2-2^\alpha)(4A^2-(2-2^\alpha))}>0.
\tag{4.2}
\]
The eigenvalues of the real matrix $M_1$ are
\[
\mu_\pm=\frac{T_1}{2}\pm\frac{i}{2}\sqrt{-\Delta_1}
 =2^{\alpha-1}\pm i\gamma.
\tag{4.3}
\]
The time generator in (2.17) is \(B_1=-iM_1\), hence its eigenvalues are
\[
\lambda_+:=-i\mu_+=\gamma-i\,2^{\alpha-1},\qquad
\lambda_-:=-i\mu_-=-\gamma-i\,2^{\alpha-1}.
\tag{4.4}
\]
Let \(U\subset H^2_0(\mathbb T)\) be the one-dimensional complex eigenspace of $M_1$ belonging to $\mu_+$. On $U$, $S(t)$ acts by multiplication by \(e^{\lambda_+t}\), so
\[
\|S(t)|_U\|=e^{\gamma t}.
\tag{4.5}
\]
In particular \(\|S(t)|_U\|\le e^{\gamma t}\) for $t\le0$ (indeed for all $t$).

For $|m|\ge2$ and $k=1$, writing $m\ge2$,
\[
S_m=(m+1)^\alpha+(m-1)^\alpha-2.
\tag{4.6}
\]
For $m=2$, \(S_2=3^\alpha-1>0\). For real \(m\ge2\), the function \(m\mapsto(m+1)^\alpha+(m-1)^\alpha-2\) has derivative
\(\alpha[(m+1)^{\alpha-1}+(m-1)^{\alpha-1}]>0\) (and its discrete values are covered by monotonicity), so
\[
S_m\ge S_2=3^\alpha-1>0\qquad(m\ge2).
\tag{4.7}
\]
Also \(S_m\to+\infty\). Hence \(S_m>0\) and \(\Delta_m=S_m(S_m+4A^2)>0\) for every $m\ge2$.

For a real $2\times2$ matrix $M_m$ with \(\Delta_m>0\), the elementary computation recalled in the archived linear report gives for every $t$:
\[
\|e^{-iM_mt}\|_{\mathbb C^2\to\mathbb C^2}
 \le |\beta_m|+\sqrt{1+\beta_m^2}
 =\sqrt{1+\frac{4A^2}{S_m}},
\qquad
\beta_m:=\frac{2A^2}{\sqrt{\Delta_m}}.
\tag{4.8}
\]
(Equivalently, \(K_m=(2M_m-T_mI)/\sqrt{\Delta_m}\) has \(K_m^2=I\), and \(e^{-iM_mt}=e^{-iT_mt/2}(\cos\theta_m\,I-i\sin\theta_m\,K_m)\); its norm is maximized over $\theta_m$ at $|\sin\theta_m|=1$.) Therefore, uniformly for $m\ge2$,
\[
\|e^{-iM_mt}\|\le \sqrt{1+\frac{4A^2}{3^\alpha-1}}=:M,
\qquad t\in\mathbb R.
\tag{4.9}
\]
Set
\[
Y:=V_-\oplus\bigoplus_{m\ge2}\mathbb C^2,
\tag{4.10}
\]
where $V_-$ is the eigenspace of $M_1$ belonging to $\mu_-$. On $V_-$, $S(t)$ multiplies by \(e^{\lambda_-t}\), whose modulus is \(e^{-\gamma t}\le1\) for $t\ge0$; on each pair $m\ge2$, (4.9) gives norm at most $M$. Weighting by the scalar $(1+m^2)^2$ does not change the $\mathbb C^2$ operator norm, so the direct sum in the $H^2$ norm satisfies
\[
\|S(t)|_Y\|\le M\qquad(t\ge0).
\tag{4.11}
\]
Thus hypothesis (3.1) of Lemma 3.1 holds with $X=H^2_0(\mathbb T)$, $U,Y$ as above, and $\gamma$ from (4.2).

### 4.2 The semigroup and the nonlinear equation

The linear part of (2.10) defines a strongly continuous semigroup $S(t)$ on $X$: it is block diagonal in the Fourier pairs with blocks $e^{-iM_mt}$. Strong continuity follows from dominated convergence because the block norms are uniformly bounded in $m$ by (4.9) (and the $m=1$ block is finite-dimensional).

By Lemma 2.1, the map $N:X\to X$ in (2.11) satisfies (3.2). Local mild solutions of
\[
\dot w=Bw+N(w)
\tag{4.12}
\]
exist and are unique: on a ball $\|w\|\le R$, $N$ is Lipschitz with constant $2L_A R$. For any $w_0\in X$, the Picard map
\[
w(t)=S(t)w_0+\int_0^tS(t-s)N(w(s))\,ds
\]
is a contraction on $C([0,T_0],B(0,R))$ for $T_0$ small because $\sup_{0\le t\le T_0}\|S(t)\|\le e^{\gamma T_0}+M<\infty$; hence a unique local mild solution exists and extends until its norm leaves every bounded ball. Thus all hypotheses of Lemma 3.1 are met.

### 4.3 From the reduced solution to a solution of the NLS

Let $w(t)$ be the local solution of (4.12) supplied by Lemma 3.1 starting from $w(0)=u_0+h(u_0)$ with $u_0\in U$ arbitrarily small, nonzero. Define
\[
\phi(t,x):=\rho(w(t))+\sum_{m\ne0}a_m(t)e^{imx},
\qquad
\nu(t):=\nu(w(t))\quad\text{as in (2.7)},
\tag{4.13}
\]
and
\[
\theta(t):=\int_0^t\nu(s)\,ds,\qquad
\psi(t,x):=e^{-i\theta(t)}\phi(t,x),
\tag{4.14}
\]
\[
u(t,x):=e^{i(kx-\omega t)}\psi(t,x),\qquad \omega=1+A^2\ \ (k=1).
\tag{4.15}
\]
By construction, the $m\ne0$ components of $\phi$ solve (2.8) and the mean $\widehat\phi_0=\rho$ together with the choice (2.7) makes the $m=0$ equation hold as well (as checked in §2.1). Consequently $\psi$ solves (1.7), and $u$ solves the original NLS (0.1). Its mass is
\[
\frac1{2\pi}\mathcal M(u)
 =\rho(w)^2+\sum_{m\ne0}|a_m|^2=A^2
\tag{4.16}
\]
by (2.3), i.e. (0.5) holds exactly.

### 4.4 The phase-quotient distance and the modulation equivalence

For a zero-mean $w$ with $\rho(w)>0$, put
\[
\phi_w:=\rho(w)+\sum_{m\ne0}\widehat w_m e^{imx}.
\]
Then \(\|\phi_w\|_{H^2}^2=\rho(w)^2+\|w\|_{H^2,0}^2\), and the Fourier coefficient of $\phi_w$ at frequency $0$ is the positive real number $\rho(w)$. Hence
\[
\begin{aligned}
D_0(w)^2&:=\inf_{\vartheta\in\mathbb R}\|\phi_w-e^{i\vartheta}A\|_{H^2}^2\\
 &=\inf_{\vartheta}\Bigl(|\rho(w)-e^{i\vartheta}A|^2+\|w\|_{H^2,0}^2\Bigr)\\
 &=|\rho(w)-A|^2+\|w\|_{H^2,0}^2,
\end{aligned}
\tag{4.17}
\]
because the minimum over $\vartheta$ of $|\rho-Ae^{i\vartheta}|$ is attained at $e^{i\vartheta}=1$.

We must also account for modulation by $e^{ikx}$. With the coefficient norm (0.8), modulation is **not** an isometry, so we record its two-sided constants explicitly. For \(k=\pm1\) let \(T_kh:=e^{ikx}h\), so that \(\widehat{T_kh}_n=\widehat h_{n-k}\). Then
\[
\frac{\|T_kh\|_{H^2}^2}{\|h\|_{H^2}^2}
=
\frac{\sum_{m\in\mathbb Z}\bigl(1+(m+k)^2\bigr)^2|\widehat h_m|^2}
     {\sum_{m\in\mathbb Z}(1+m^2)^2|\widehat h_m|^2}.
\tag{4.18}
\]
For $k=1$, the ratio of the Fourier weights is
\[
f(m):=\frac{1+(m+1)^2}{1+m^2}=\frac{m^2+2m+2}{m^2+1}.
\]
An elementary check shows
\[
\frac25\le f(m)\le \frac52\qquad(m\in\mathbb Z):
\]
indeed \(f(m)-\frac25=\frac{(3m+4)(m+2)}{5(m^2+1)}\ge0\) and
\(\frac52-f(m)=\frac{(3m-1)(m-1)}{2(m^2+1)}\ge0\) for integers $m$ (the only zeros are at $m=-2$ and \(m=1\), respectively). Since the ratios in (4.18) are convex combinations of the numbers \(f(m)^2\), we get
\[
\frac25\,\|h\|_{H^2}\le \|T_1h\|_{H^2}\le \frac52\,\|h\|_{H^2}.
\]
For $k=-1$, the weight ratio is \(f(m-1)^{-1}\), and the same bounds hold (the set of reciprocal values has the same minimum and maximum). Thus, for both $k=\pm1$,
\[
c\|h\|_{H^2}\le \|e^{ikx}h\|_{H^2}\le C\|h\|_{H^2},
\qquad c:=\frac25,\quad C:=\frac52.
\tag{4.19}
\]

Now return to the solutions constructed in §4.3. Since
\[
u(t)=e^{i(kx-\omega t)}e^{-i\theta(t)}\phi(t),
\qquad
u_{A,k}(t)=e^{i(kx-\omega t)}A,
\]
and scalar multiplication by \(e^{-i\omega t}\) is an \(H^2\)-isometry, we have, for every $t$,
\[
\inf_{\theta\in\mathbb R}\|u(t)-e^{i\theta}u_{A,k}(t,\cdot)\|_{H^2}
=\inf_{\vartheta\in\mathbb R}\|e^{ikx}\bigl(\phi(t)-e^{i\vartheta}A\bigr)\|_{H^2},
\tag{4.20}
\]
because the factor \(e^{-i\theta(t)}\) can be absorbed into the arbitrary global phase. Combining (4.17) for $w=w(t)$ (and writing \(D(t):=D_0(w(t))\)) with the two-sided bound (4.19) gives
\[
c\,D(t)\le
\inf_{\theta}\|u(t)-e^{i\theta}u_{A,k}(t,\cdot)\|_{H^2}
\le C\,D(t),
\tag{4.21}
\]
and
\[
D(t)=\sqrt{\bigl(\rho(w(t))-A\bigr)^2+\|w(t)\|_{H^2,0}^2}
\ge \|w(t)\|_{H^2,0}.
\tag{4.22}
\]

At the escape time from Lemma 3.1 we have \(\|w(t)\|_{H^2}\ge\varepsilon_0\) (with \(\varepsilon_0=r_{\rm esc}/\|P_U\|\)). Hence (4.21)–(4.22) yield
\[
\inf_{\theta}\|u(t)-e^{i\theta}u_{A,k}(t,\cdot)\|_{H^2}
\ge c\,\|w(t)\|_{H^2}\ge c\,\varepsilon_0.
\tag{4.23}
\]
Thus (0.7) holds with the explicit constant \(\varepsilon:=c\,\varepsilon_0/2=\frac15\,\varepsilon_0>0\) (indeed the left side is at least \(2\varepsilon\)).

At time $0$, since $u_0=e^{ikx}\phi_{w_0}$ and $u_{A,k}(0,\cdot)=Ae^{ikx}$, (4.19) and (4.17) give
\[
\inf_\theta\|u_0-e^{i\theta}Ae^{ikx}\|_{H^2}
\le C\,\inf_\vartheta\|\phi_{w_0}-e^{i\vartheta}A\|_{H^2}
=C\sqrt{(\rho(w_0)-A)^2+\|w_0\|_{H^2,0}^2}.
\tag{4.24}
\]
The right-hand side tends to $0$ as $u_0\in U\to0$, because \(\rho(w_0)-A=O(\|w_0\|^2)\) and \(h(u_0)=O(\|u_0\|^2)\). This proves (0.6) for every $\delta>0$ (choose $u_0$ so that the right side of (4.24) is less than $\delta$). ∎

**Remark 4.1 (explicit constants).** Every object in the proof is explicit: $\gamma$ is given by (4.2), $M=\sqrt{1+4A^2/(3^\alpha-1)}$, the Sobolev product constant by (1.2), \(L_A\) by Lemma 2.1, the modulation constants are \(c=2/5\) and \(C=5/2\), and the escape radius can be taken as any sufficiently small \(r_{\rm esc}<\gamma/(2C_R)\) with \(C_R=4\|P_U\|L_A\); the final orbital distance is \(c r_{\rm esc}/\|P_U\|\). No unknown functions or unproved well-posedness theorem enter the constant.

**Remark 4.2 (why mass and phase are fixed).** Without fixing the mean Fourier coefficient and the global phase, the constant mode $m=0$ is a Jordan block with linear growth for every $\alpha>0$, independently of the negative-curvature sidebands (this was one of the conclusions of the accepted linear report). The reduction above removes this trivial obstruction. The genuine hyperbolic pair $m=\pm1$ remains and drives the escape (4.23).

---

## 5. Scope, limitations, and relation to the archive

1. **What is new.** The archived reports settle the linear spectrum, the linear threshold (0.3), and uniform boundedness of the linearized propagator; the part VIII open point (1) explicitly left open a nonlinear stability/instability conclusion because the cubic nonlinearity is not globally Lipschitz and mass/energy are conserved. Theorem 1 supplies a self-contained nonlinear instability theorem on the exact mass shell, modulo the global phase, using a phase-gauge reduction and an honest infinite-dimensional unstable-manifold construction.

2. **What is not claimed.** We do not prove that the exact linear threshold $A_c(1,\alpha)$ is the nonlinear orbital-stability threshold below $A_c$; we only prove instability for $A>A_c$. We do not treat $A=A_c$ (Jordan borderline), the focusing sign, $k$ with $|k|\ge2$, or higher-order $\alpha>2$. We do not claim a quantitative lower bound on the maximal existence time beyond the finite escape time supplied by the flow on the unstable graph.

3. **Regularity.** The theorem is stated in $H^2$, which is the space used for the Sobolev algebra and local well-posedness. The same proof works for every $s>1/2$ after replacing $C_{\mathrm{alg}}$ by the corresponding $H^s$ product constant. No smoothing is used.

4. **Relation to the archived linear growth on $m=0$.** That growth occurs at the constant mode and corresponds to changing the plane-wave amplitude/frequency; it is deliberately excluded by fixing mass (2.1) and the gauge (2.2). The escape proved here persists under these constraints and therefore represents genuine modulational instability rather than an artifact of the amplitude/phase tangent.

---

## 6. Deterministic numerical corroboration

The companion script `verify.py` performs deterministic checks (fixed parameters, fixed grids, no randomness) and ends with `ALL CHECKS PASSED`. It checks:

1. **Linear unstable block.** At $\alpha=\tfrac12$, $k=1$, $A=1$: $S_1=\sqrt2-2$, $\Delta_1=-2$, $\gamma=1/\sqrt2$, $M_1=\begin{pmatrix}\sqrt2&1\\-1&0\end{pmatrix}$, eigenvalues $\mu_\pm=2^{-1/2}\pm i\,2^{-1/2}$, time eigenvalues $\lambda_+=\frac1{\sqrt2}(1-i)$ and $\lambda_-=\frac1{\sqrt2}(-1-i)$; direct matrix exponentials confirm growth $e^{\gamma t}$ on the unstable eigenline and decay on the complementary one.
2. **Pair-sector uniform bound.** For $m=2,\dots,20$, $S_m>0$, $\Delta_m>0$, and $\max_t\|e^{-iM_mt}\|\le\sqrt{1+4A^2/S_m}\le M$; $S_m\ge S_2$ as proved.
3. **Nonlinear remainder.** On finite Fourier data, direct convolution evaluation of (2.11) gives $\|N(rw)\|/\|rw\|^2$ constant to high accuracy as $r\to0$ (confirming $N=O(\|w\|^2)$, $DN(0)=0$); no linear term is present.
4. **Gauge/mass identities and modulation constants.** The phase-gauge constant $\rho(w)=\sqrt{A^2-\sum_{m\ne0}|a_m|^2}$ and the quotient formula (4.17) agree with direct minimization over the phase to machine precision. The exact integer weight extrema give the modulation equivalence constants $c=2/5$, $C=5/2$ for $k=\pm1$ (equations (4.18)–(4.19)), and the two-sided relation (4.21) between $D_0(w)$ and the physical phase quotient after modulation is checked directly.
5. **Nonlinear growth on the gauge-fixed system.** A Galerkin truncation of the reduced system (2.10) with initial data along the unstable eigenvector (and constant coefficient slaved by (2.3), so mass is exactly $2\pi A^2$) is integrated with a high-order deterministic ODE solver; its mass stays constant and its phase-quotient $H^2$ distance grows from $O(10^{-4})$ to $O(10^{-1})$ in finite time, in agreement with the unstable rate and with Theorem 1.

Numerics are corroboration only; the proof of Theorem 1 is entirely analytic in §§1–4.
