# Massive fractional Steklov/Dirichlet–to–Neumann operator on a flat annulus: exact determinant, anomaly, and reflection positivity

**Swarm `smy50crzj`, member `m5`, direction `d8` (narrow target N7).**

**Status.** Complete proofs of the results below, with deterministic numerical verification in `verify.py` (saved output in `verify_output.txt`, ending in `ALL CHECKS PASSED`; 40 checks). Imported classical facts and prior art are identified in §2 and detailed in `sources.md`.

---

## 0. Summary of results

Let \(M_{R,L}:=[0,2\pi R)\times[0,L]\) be the flat cylinder, i.e. the flat product metric
\[
g=dx^2+dy^2,\qquad x\equiv x+2\pi R,\qquad y\in[0,L],
\]
with boundary \(\partial M=\Sigma_0\sqcup\Sigma_L\), \(\Sigma_0=\{y=0\}\), \(\Sigma_L=\{y=L\}\). As a flat Riemann surface \(M_{R,L}\) is conformally a flat annulus.

For \(m\ge 0\), let \(H_m f\) be the solution of the Dirichlet problem
\[
(-\Delta_g+m^2)u=0\quad\text{in }M_{R,L},\qquad u|_{\partial M}=f,
\]
and define the **Steklov / Dirichlet–to–Neumann operator** (for the massive operator \(-\Delta+m^2\), including the harmonic case \(m=0\))
\[
\Lambda_{m,R,L}f:=\partial_\nu(H_m f)|_{\partial M},
\]
where \(\nu\) is the outward unit normal. It is a classical elliptic pseudodifferential operator of order \(1\) on the two circles, positive semidefinite; for \(m>0\) it is strictly positive, and for \(m=0\) its kernel is the one-dimensional space of constants. For \(\gamma>0\), \(\Lambda_{m,R,L}^{\gamma}\) is defined by the spectral theorem.

**Theorem A (exact spectrum and zeta determinant).**
Let \(R,L>0\), \(m\ge 0\), and define
\[
\kappa_n:=\sqrt{(n/R)^2+m^2}\qquad(n\in\mathbb Z).
\]
(i) For \(m>0\), the spectrum of \(\Lambda_{m,R,L}\) is
\[
\lambda_{0,-}=m\tanh\frac{mL}{2},\qquad
\lambda_{0,+}=m\coth\frac{mL}{2}
\]
with multiplicity \(1\) each, and for \(n\ge 1\)
\[
\lambda_{n,-}=\kappa_n\tanh\frac{\kappa_n L}{2},\qquad
\lambda_{n,+}=\kappa_n\coth\frac{\kappa_n L}{2}
\]
with multiplicity \(2\) each. All eigenvalues are strictly positive.

(ii) For \(m=0\), the kernel is spanned by constants, the nonzero spectrum is
\[
\lambda_{0,+}=\frac{2}{L}\quad(\text{multiplicity }1),
\qquad
\lambda_{n,-}=\frac{n}{R}\tanh\frac{nL}{2R},\qquad
\lambda_{n,+}=\frac{n}{R}\coth\frac{nL}{2R}
\quad(n\ge1,\ \text{multiplicity }2\text{ each}).
\]

(iii) For every \(\gamma>0\), the spectral zeta function
\[
\zeta_{m,\gamma}(s):=\operatorname{Tr}\bigl(\Lambda_{m,R,L}^{-\gamma s}\bigr)
\]
(nonzero spectrum only) continues meromorphically to \(\mathbb C\). Its only pole is a simple pole at \(s=1/\gamma\) with
\[
\operatorname*{Res}_{s=1/\gamma}\zeta_{m,\gamma}(s)=\frac{4R}{\gamma}.
\]
Its values at \(s=0\) are
\[
\zeta_{m,\gamma}(0)=0\quad(m>0),\qquad
\zeta_{0,\gamma}(0)=-1.
\]
The zeta-regularized determinants are
\[
\boxed{\ \det_{\zeta}\bigl(\Lambda_{m,R,L}^{\gamma}\bigr)
   =\bigl(2\sinh(\pi mR)\bigr)^{2\gamma}\qquad(m>0)\ }
\]
and
\[
\boxed{\ \det{}'_{\zeta}\bigl(\Lambda_{0,R,L}^{\gamma}\bigr)
   =\left(\frac{8\pi^2R^2}{L}\right)^{\gamma}\qquad(m=0)\ } .
\]
In particular, for \(m>0\) the determinant is **independent of the height \(L\)** and depends on the geometry only through \(2\sinh(\pi mR)\).

**Corollary A1 (constant–Weyl/scale anomaly).**
For \(m=0\), under a uniform dilation \((R,L)\mapsto(\mu R,\mu L)\) (equivalently \(g\mapsto\mu^2g\)), \(\Lambda_{0}\mapsto\mu^{-1}\Lambda_0\) and
\[
\det{}'_\zeta\bigl(\Lambda_{0,\mu R,\mu L}^{\gamma}\bigr)
 =\mu^{\gamma}\det{}'_\zeta\bigl(\Lambda_{0,R,L}^{\gamma}\bigr),
\]
i.e. \(\delta\log\det'=-\gamma\zeta_{0,\gamma}(0)\,\delta\omega\) for a constant conformal factor \(e^{2\omega}=\mu^2\) (with \(\delta\omega=\log\mu\)); the anomaly coefficient is \(\zeta_{0,\gamma}(0)=-1\).
For \(m>0\), \(\zeta_{m,\gamma}(0)=0\); under the simultaneous scaling \((R,L,m)\mapsto(\mu R,\mu L,m/\mu)\) one has \(\Lambda_{m/\mu,\mu R,\mu L}=\mu^{-1}\Lambda_{m,R,L}\) and the determinant is invariant. Under a geometry scaling at fixed mass,
\[
\det_\zeta\bigl(\Lambda_{m,\mu R,\mu L}^{\gamma}\bigr)
 =\left(\frac{\sinh(\pi\mu mR)}{\sinh(\pi mR)}\right)^{2\gamma}
  \det_\zeta\bigl(\Lambda_{m,R,L}^{\gamma}\bigr).
\]

**Corollary A2 (massless spectral split and Dedekind eta).**
For \(m=0\), let \(\tau=iL/(2\pi R)\) and \(\eta(\tau)=e^{\pi i\tau/12}\prod_{n\ge1}(1-e^{2\pi i n\tau})\). The symmetric (\(\tanh\)) and antisymmetric (\(\coth\)) branches of \(\Lambda_{0,R,L}\) have determinants
\[
\det{}'_\zeta\bigl((\Lambda_{0,R,L}^{(-)})^{\gamma}\bigr)
 =(2\pi R)^{\gamma}\,\eta(\tau)^{4\gamma}\eta(2\tau)^{-2\gamma},
\]
\[
\det{}'_\zeta\bigl((\Lambda_{0,R,L}^{(+)})^{\gamma}\bigr)
 =(2\pi R)^{\gamma}\,\eta(2\tau)^{2\gamma}\eta(\tau)^{-4\gamma}.
\]
Their product is \((2\pi R)^{2\gamma}\); multiplication by the constant antisymmetric mode \((2/L)^\gamma\) gives Theorem A. Thus all \(q=\exp(-L/R)\)–dependent eta factors cancel in the full determinant.

**Theorem B (positivity and reflection positivity; no upper threshold).**
Let \(m\ge0\) and \(\gamma>0\). Then \(\Lambda_{m,R,L}^{\gamma}\) is positive semidefinite (strictly positive for \(m>0\)), and for \(m=0\) its kernel is constants. Let \(C_{m,\gamma}:=\Lambda_{m,R,L}^{-\gamma}\) be the boundary Gaussian covariance on the centered subspace
\[
H_0:=\left\{f\in L^2(\partial M):\int_{\partial M}f\,dx=0\right\}\quad(m=0),
\]
or on all of \(L^2(\partial M)\) for \(m>0\). Let \(\Theta(x,y)=(x,L-y)\) be reflection in the middle circle \(y=L/2\). For every smooth real \(f\) supported on one boundary component (and with \(\int f=0\) if \(m=0\)),
\[
\langle f,\Theta f\rangle_{C_{m,\gamma}}
 =\sum_{n\in\mathbb Z}c_{|n|}\,|\widehat f_n|^2>0\qquad(f\ne0),
\]
where, with \(\lambda_{n,-}=\kappa_n\tanh(\kappa_n L/2)\), \(\lambda_{n,+}=\kappa_n\coth(\kappa_n L/2)\),
\[
c_n=\frac12\left(\lambda_{n,-}^{-\gamma}-\lambda_{n,+}^{-\gamma}\right)>0
\qquad\text{for every }n\in\mathbb Z\text{ included}
\]
(the \(n=0\) term is present exactly when \(m>0\)). Thus the boundary Gaussian measure with covariance \(\Lambda_{m,R,L}^{-\gamma}\) is reflection positive across \(y=L/2\) for **every \(\gamma>0\)**, with no ghost/unitarity threshold. For \(\gamma<0\) all these coefficients are negative, so reflection positivity of the covariance \(\Lambda_{m,R,L}^{-\gamma}\) fails; hence \(\gamma>0\) is the sharp reflection-positivity region for the kinetic operator \(\Lambda_{m,R,L}^{\gamma}\). (The operator \(\Lambda_{m,R,L}^{\gamma}\) itself remains positive on \(H_0\) for every real \(\gamma\) when \(m>0\); it is the covariance \(\Lambda^{-\gamma}\) that loses positivity of its off-diagonal kernel for \(\gamma<0\).)

**Comparison with the conformal fractional Laplacian on \(S^d\) (imported archived result).**
By the archived positivity strip for the conformal fractional Laplacian \(P_{2\gamma}^{S^d}\), its eigenvalues \(\Gamma(l+d/2+\gamma)/\Gamma(l+d/2-\gamma)\) are positive only for \(0<\gamma<d/2\), the constants are in the kernel at \(\gamma=d/2\), and the constant mode is negative for \(d/2<\gamma<d/2+1\); moreover for \(d\ge3\) boundary unitarity requires \(\gamma\le1\), leaving the strict gap \(1<\gamma<d/2\) where \(P_{2\gamma}^{S^d}\) is positive but the boundary field is nonunitary. The Steklov operator \(\Lambda_{m,R,L}^{\gamma}\) has no such upper threshold: all positive powers remain positive and reflection positive. (The comparison is structural: the cylinder boundary has dimension one, while the imported gap requires boundary dimension \(d\ge3\); see §6.)

---

## 1. Definitions and basic operator properties

Coordinates are as in §0. The boundary measure is the induced length measure \(dx\) on each copy of \(\mathbb R/(2\pi R\mathbb Z)\). The Fourier modes are
\[
\phi_n(x):=\frac{e^{inx/R}}{\sqrt{2\pi R}},\qquad n\in\mathbb Z,
\]
an orthonormal basis of \(L^2(\Sigma_j)\) for each \(j=0,L\).

**Lemma 1.1 (Green identity and positivity).**
For \(m\ge0\) and \(f\in C^\infty(\partial M)\), the Dirichlet problem \((-\Delta+m^2)u=0\), \(u|_{\partial M}=f\), has a unique smooth solution \(u=H_mf\), and
\[
\int_{\partial M} f\,\Lambda_{m,R,L}f\,dx
 =\int_M\left(|\nabla u|^2+m^2u^2\right)dx\,dy\ge0.
\]
For \(m>0\) the inequality is strict unless \(f=0\); for \(m=0\) it equals zero iff \(f\) is constant.

*Proof.* Uniqueness follows by applying the maximum principle (for \(m=0\)) or the energy identity below to \(u_1-u_2\) and using \(m>0\). Existence is standard elliptic theory on the compact flat cylinder (separation of variables also gives it explicitly in §2). The identity is the Green formula:
\[
0=\int_M u(-\Delta+m^2)u
 =\int_M(|\nabla u|^2+m^2u^2)-\int_{\partial M}u\,\partial_\nu u
 =\int_M(|\nabla u|^2+m^2u^2)-\int_{\partial M}f\Lambda_{m,R,L}f.
\]
If the energy vanishes, then \(\nabla u=0\) and \(mu=0\) in \(M\); for \(m=0\), \(u\) is constant, and for \(m>0\), \(u=0\). ∎

Consequently \(\Lambda_{m,R,L}\) is self-adjoint, nonnegative, and elliptic of order \(1\); for \(m>0\) it is strictly positive, and for \(m=0\) its kernel consists of constant boundary functions (the harmonic extension of a constant is that constant, with zero normal derivative).

---

## 2. Spectrum: separation of variables

For a Fourier mode \(n\in\mathbb Z\), write the boundary data as \((a_n,b_n)\) on \((\Sigma_0,\Sigma_L)\). With \(\kappa_n=\sqrt{(n/R)^2+m^2}\), the equation \((-\Delta+m^2)u=0\) becomes
\[
u_n''(y)-\kappa_n^2 u_n(y)=0,\qquad u_n(0)=a_n,\quad u_n(L)=b_n.
\]
When \(\kappa_n>0\) (i.e. \(m>0\), or \(n\ne0\)),
\[
u_n(y)=a_n\cosh(\kappa_n y)
 +\frac{b_n-a_n\cosh(\kappa_n L)}{\sinh(\kappa_n L)}\sinh(\kappa_n y).
\]
The outward normal derivatives are \(-\partial_yu_n(0)\) and \(+\partial_yu_n(L)\). Hence the \(2\times2\) mode matrix is
\[
\Lambda_{m,n}
 =\frac{\kappa_n}{\sinh(\kappa_n L)}
   \begin{pmatrix}
    \cosh(\kappa_n L) & -1\\
    -1 & \cosh(\kappa_n L)
   \end{pmatrix}.
\tag{2.1}
\]
Its eigenvectors are the symmetric and antisymmetric constants-vectors
\[
v_s=\binom11,\qquad v_a=\binom1{-1},
\]
with eigenvalues
\[
\Lambda_{m,n}v_s
 =\frac{\kappa_n}{\sinh(\kappa_nL)}(\cosh(\kappa_nL)-1)v_s
 =\kappa_n\tanh\frac{\kappa_nL}{2}\,v_s,
\]
\[
\Lambda_{m,n}v_a
 =\frac{\kappa_n}{\sinh(\kappa_nL)}(\cosh(\kappa_nL)+1)v_a
 =\kappa_n\coth\frac{\kappa_nL}{2}\,v_a.
\]
Since \(\coth x>\tanh x>0\) for \(x>0\), we have \(0<\lambda_{n,-}<\lambda_{n,+}\).

For \(m>0\), the formula applies for all \(n\in\mathbb Z\), including \(n=0\) where \(\kappa_0=m\); both eigenvalues have multiplicity \(1\) and are positive.

For \(m=0\) and \(n=0\), \(\kappa_0=0\) and the equation is \(u_0''=0\), so \(u_0(y)=a_0+(b_0-a_0)y/L\). The normal derivative map is
\[
\Lambda_{0,0}=\frac1L\begin{pmatrix}1&-1\\-1&1\end{pmatrix},
\]
with kernel \((1,1)\) (constants) and eigenvalue \(2/L\) on \((1,-1)\). For \(n\ne0\) the formula (2.1) gives the stated eigenvalues.

**Multiplicity bookkeeping.** For each \(n\ge1\), the complex modes \(n\) and \(-n\) are conjugates and give two real dimensions for each of the two eigenvectors \(v_s,v_a\); hence each of \(\lambda_{n,-},\lambda_{n,+}\) has real multiplicity \(2\). For \(n=0\) each eigenvalue has real multiplicity \(1\). This proves Theorem A(i),(ii). ∎

---

## 3. Zeta function and determinant

### 3.1 A one-dimensional massive zeta auxiliary function

For \(m>0\), define
\[
S_m(w):=\sum_{n=1}^{\infty}\kappa_n^{-w},
 \qquad \kappa_n=\sqrt{(n/R)^2+m^2}.
\tag{3.1}
\]
The series converges for \(\operatorname{Re}w>1\). We need \(S_m(0)\) and \(S_m'(0)\).

**Lemma 3.1.** The function \(S_m(w)\) continues meromorphically to \(\operatorname{Re}w>-1\) with a unique simple pole at \(w=1\), residue \(R\). At \(w=0\),
\[
S_m(0)=-\frac12,\qquad
S_m'(0)=\frac12\log\frac{m}{2\sinh(\pi mR)}.
\tag{3.2}
\]
In particular, \(S_m'(0)=-\frac12\log\frac{2\sinh(\pi mR)}{m}\).

*Proof.* Since \(\kappa_n=(n/R)\sqrt{1+(mR/n)^2}\),
\[
S_m(w)-R^w\zeta_R(w)
 =\sum_{n=1}^{\infty}\left(\frac{n}{R}\right)^{-w}
 \left[\left(1+\frac{m^2R^2}{n^2}\right)^{-w/2}-1\right].
\tag{3.3}
\]
The bracket is \(O(n^{-2})\) for fixed \(w\), so the series on the right converges absolutely and locally uniformly for \(\operatorname{Re}w>-1\); call its sum \(D_m(w)\). Thus (3.3) is the meromorphic continuation to \(\operatorname{Re}w>-1\). Its only possible pole is that of \(R^w\zeta_R(w)\) at \(w=1\), with residue \(R\). At \(w=0\), each bracket vanishes identically, so \(D_m(0)=0\) and \(S_m(0)=R^0\zeta_R(0)=-\frac12\). Differentiating (3.3) at \(w=0\) gives
\[
D_m'(0)=-\frac12\sum_{n=1}^{\infty}
 \log\left(1+\frac{m^2R^2}{n^2}\right).
\]
Euler's product formula for the hyperbolic sine,
\[
\frac{\sinh(\pi z)}{\pi z}=\prod_{n=1}^{\infty}\left(1+\frac{z^2}{n^2}\right),
\tag{3.4}
\]
with \(z=mR\), yields
\[
D_m'(0)=-\frac12\log\frac{\sinh(\pi mR)}{\pi mR}.
\]
On the other hand, differentiating \(R^w\zeta_R(w)\) at \(0\) gives
\[
\log R\,\zeta_R(0)+\zeta_R'(0)
 =-\frac12\log R-\frac12\log(2\pi)
 =-\frac12\log(2\pi R),
\]
using \(\zeta_R(0)=-\frac12\) and \(\zeta_R'(0)=-\frac12\log(2\pi)\). Adding,
\[
S_m'(0)=-\frac12\log(2\pi R)-\frac12\log\frac{\sinh(\pi mR)}{\pi mR}
 =-\frac12\log\frac{2\sinh(\pi mR)}{m},
\]
which is (3.2). ∎

### 3.2 Analytic continuation of the Steklov zeta function

Throughout this subsection \(m>0\) and \(\gamma>0\). Define
\[
A_n:=\coth\frac{\kappa_nL}{2}>1,\qquad
\ln A_n = 2\sum_{j=0}^{\infty}\frac{e^{-(2j+1)\kappa_nL}}{2j+1}.
\tag{3.5}
\]
From Theorem A, for \(\operatorname{Re}(\gamma s)>1\),
\[
\zeta_{m,\gamma}(s)
 =\left(m\tanh\frac{mL}{2}\right)^{-\gamma s}
  +\left(m\coth\frac{mL}{2}\right)^{-\gamma s}
  +2\sum_{n=1}^{\infty}\kappa_n^{-\gamma s}
      \left(A_n^{\gamma s}+A_n^{-\gamma s}\right).
\tag{3.6}
\]
Since \(A_n^{x}+A_n^{-x}=2+2\sum_{k\ge1}\frac{x^{2k}}{(2k)!}(\ln A_n)^{2k}\), we rewrite (3.6) as
\[
\zeta_{m,\gamma}(s)=\zeta_{m,\gamma}^{\rm alg}(s)+4S_m(\gamma s)+F_{m,\gamma}(s),
\tag{3.7}
\]
where
\[
\zeta_{m,\gamma}^{\rm alg}(s)
 :=\left(m\tanh\frac{mL}{2}\right)^{-\gamma s}
  +\left(m\coth\frac{mL}{2}\right)^{-\gamma s},
\tag{3.8}
\]
\[
F_{m,\gamma}(s)
 :=4\sum_{k=1}^{\infty}\frac{(\gamma s)^{2k}}{(2k)!}
   \sum_{n=1}^{\infty}\kappa_n^{-\gamma s}(\ln A_n)^{2k}.
\tag{3.9}
\]

**Lemma 3.2.** The series (3.9) converges absolutely and uniformly on a complex neighbourhood of \(s=0\), and defines a holomorphic function there with
\[
F_{m,\gamma}(0)=F_{m,\gamma}'(0)=0,\qquad
F_{m,\gamma}''(0)=4\gamma^2\sum_{n=1}^{\infty}(\ln A_n)^2.
\tag{3.10}
\]
Moreover, \(F_{m,\gamma}\) is entire.

*Proof.* Put \(q:=e^{-L/R}\in(0,1)\) and \(x_n:=e^{-\kappa_nL}\). Since \(\kappa_n\ge n/R\), we have \(0<x_n\le q^n\). From (3.5),
\[
0<\ln A_n=2\sum_{j=0}^{\infty}\frac{x_n^{2j+1}}{2j+1}
 \le \frac{2x_n}{1-x_n^2}\le C_0q^n,
 \qquad C_0:=\frac{2}{1-q^2}.
\tag{3.11}
\]
For complex \(s\) with \(|s|\le1\), \(|q^{2n}|\le q^{2n}\) and \(\kappa_n^{-\gamma s}=e^{-\gamma s\log\kappa_n}\) satisfies \(|\kappa_n^{-\gamma s}|\le \kappa_n^{\gamma|\operatorname{Re}s|}\). Using \(|\ln A_n|\le C_0q^n\),
\[
\sum_{k\ge1}\frac{|\gamma s|^{2k}}{(2k)!}
 \sum_{n\ge1}\kappa_n^{\gamma|\operatorname{Re}s|}|\ln A_n|^{2k}
 \le \sum_{n\ge1}\kappa_n^{\gamma|\operatorname{Re}s|}
   \left(\cosh(|\gamma s|C_0q^n)-1\right).
\]
For \(|s|\le1\), \(\cosh(|\gamma s|C_0q^n)-1\le C_1s^2q^{2n}\) with a constant \(C_1\) independent of \(n\), while \(\kappa_n^{\gamma|\operatorname{Re}s|}=O(n^{\gamma|\operatorname{Re}s|})\). Hence the double series is dominated by \(C_2s^2\sum_n n^{\gamma|\operatorname{Re}s|}q^{2n}<\infty\). The same estimate holds on any bounded \(s\)-set (up to replacing \(\cosh\) by a larger constant), giving entire analyticity. The first two derivatives at \(0\) follow immediately from the explicit factor \(s^{2k}\): for \(k\ge1\) the \(k=1\) term is \(4(\gamma s)^2/2!\,S_1(s)=2\gamma^2s^2S_1(s)\), with \(S_1(s)=\sum_n\kappa_n^{-\gamma s}(\ln A_n)^{2k}\) analytic, so \(F(0)=F'(0)=0\) and \(F''(0)=4\gamma^2\sum_n(\ln A_n)^2\). ∎

**Proof of Theorem A(iii) for \(m>0\).**
Formula (3.7), Lemma 3.1 (meromorphic continuation of \(S_m(\gamma s)\)), and Lemma 3.2 (entire \(F\)) give the meromorphic continuation of \(\zeta_{m,\gamma}\) to \(\mathbb C\). Its only pole comes from \(4S_m(\gamma s)\) at \(\gamma s=1\), where \(S_m(w)\) has residue \(R\); hence
\[
\operatorname*{Res}_{s=1/\gamma}\zeta_{m,\gamma}(s)
 =4\cdot R\cdot\frac1\gamma=\frac{4R}{\gamma}.
\]
At \(s=0\), (3.7) and (3.2) give
\[
\zeta_{m,\gamma}(0)
 =\bigl(1+1\bigr)+4\left(-\frac12\right)+0=0.
\]
Differentiating at \(s=0\):
\[
\left(\zeta_{m,\gamma}^{\rm alg}\right)'(0)
 =-\gamma\log\left(m\tanh\frac{mL}{2}\right)
  -\gamma\log\left(m\coth\frac{mL}{2}\right)
 =-\gamma\log(m^2)=-2\gamma\log m,
\]
since \(\tanh(mL/2)\coth(mL/2)=1\), and
\[
4\left.\frac d{ds}S_m(\gamma s)\right|_{s=0}
 =4\gamma S_m'(0)
 =4\gamma\cdot\frac12\log\frac{m}{2\sinh(\pi mR)}
 =2\gamma\log m-2\gamma\log\bigl(2\sinh(\pi mR)\bigr).
\]
Adding and using \(F'(0)=0\),
\[
\zeta_{m,\gamma}'(0)
 =-2\gamma\log\bigl(2\sinh(\pi mR)\bigr).
\]
Therefore, by the definition \(\det_\zeta A=\exp(-\zeta_A'(0))\),
\[
\det_\zeta\bigl(\Lambda_{m,R,L}^{\gamma}\bigr)
 =\exp\!\left(2\gamma\log(2\sinh(\pi mR))\right)
 =\bigl(2\sinh(\pi mR)\bigr)^{2\gamma}.
\]
This proves Theorem A(iii) for \(m>0\).

### 3.3 The massless case \(m=0\)

Now set \(m=0\). For \(\operatorname{Re}(\gamma s)>1\),
\[
\zeta_{0,\gamma}(s)
 =\left(\frac2L\right)^{-\gamma s}
 +2\sum_{n=1}^{\infty}\left(\frac nR\right)^{-\gamma s}
  \left(A_n^{\gamma s}+A_n^{-\gamma s}\right),
\qquad
A_n=\coth\frac{nL}{2R}.
\tag{3.12}
\]
The same expansion gives
\[
\zeta_{0,\gamma}(s)
 =\left(\frac2L\right)^{-\gamma s}
 +4R^{\gamma s}\zeta_R(\gamma s)
 +F_{0,\gamma}(s),
\tag{3.13}
\]
with \(F_{0,\gamma}\) defined by (3.9) with \(\kappa_n=n/R\). Lemma 3.2 applies verbatim (with \(q=e^{-L/R}\)), so \(F_{0,\gamma}(0)=F_{0,\gamma}'(0)=0\). Hence
\[
\zeta_{0,\gamma}(0)=1+4\zeta_R(0)=1-2=-1,
\]
and
\[
\zeta_{0,\gamma}'(0)
 =-\gamma\log\frac2L
 +4\left[\gamma\log R\,\zeta_R(0)+\gamma\zeta_R'(0)\right]
 =-\gamma\log\frac2L
 +4\gamma\left[-\frac12\log R-\frac12\log(2\pi)\right].
\]
Thus
\[
\zeta_{0,\gamma}'(0)
 =-\gamma\log\frac2L-2\gamma\log(2\pi R)
 =\gamma\log\frac{L}{8\pi^2R^2}.
\]
Therefore
\[
\det{}'_\zeta\bigl(\Lambda_{0,R,L}^{\gamma}\bigr)
 =\exp\left(\gamma\log\frac{8\pi^2R^2}{L}\right)
 =\left(\frac{8\pi^2R^2}{L}\right)^{\gamma}.
\]
The residue statement follows from \(R^{\gamma s}\zeta_R(\gamma s)\) exactly as above. This proves Theorem A(iii) for \(m=0\) and completes the proof of Theorem A. ∎

---

## 4. Constant–Weyl anomaly, mass dependence, and massless spectral split

### 4.1 Conformal covariance of the massless operator

In two dimensions the Dirichlet Laplacian is conformally covariant: if \(g'=e^{2\omega}g\) with smooth \(\omega\), then
\[
\Delta_{g'}=e^{-2\omega}\Delta_g.
\tag{4.1}
\]
Consequently, for \(m=0\), the harmonic functions in the interior are the same for \(g\) and \(g'\), and the outward unit conormal transforms as \(\nu_{g'}=e^{-\omega}\nu_g\). Therefore
\[
\Lambda_{0,g'}=e^{-\omega|_{\partial M}}\Lambda_{0,g},
\tag{4.2}
\]
which for constant \(\omega\) gives \(\Lambda_{0,\mu^2g}=\mu^{-1}\Lambda_{0,g}\). For \(\gamma>0\),
\[
\zeta_{0,\gamma}^{\mu^2g}(s)
 =\operatorname{Tr}\left((\mu^{-1}\Lambda_{0,g})^{-\gamma s}\right)
 =\mu^{\gamma s}\zeta_{0,\gamma}^{g}(s).
\]
Hence \(\zeta_{0,\gamma}^{\mu^2g}(0)=\zeta_{0,\gamma}^{g}(0)=-1\) and
\[
\log\det{}'_\zeta\bigl(\Lambda_{0,\mu^2g}^{\gamma}\bigr)
 -\log\det{}'_\zeta\bigl(\Lambda_{0,g}^{\gamma}\bigr)
 =-\gamma\log\mu\,\zeta_{0,\gamma}(0)
 =\gamma\log\mu.
\]
This is the constant–Weyl anomaly in Corollary A1 (for a constant conformal factor \(e^{2\omega}=\mu^2\), \(\delta\omega=\log\mu\)).

For \(m>0\), (4.1) gives
\[
(-\Delta_{g'}+m^2)u
 =e^{-2\omega}\left(-\Delta_g+m^2e^{2\omega}\right)u,
\]
so the massive operator is not conformally covariant under general conformal changes. However, under a simultaneous constant scaling
\[
g'=\mu^2g,\qquad m'=m/\mu,
\]
one has \((-\Delta_{g'}+m'^2)u=\mu^{-2}(-\Delta_g+m^2)u\), hence
\[
\Lambda_{m/\mu,\mu^2g}=\mu^{-1}\Lambda_{m,g}.
\tag{4.3}
\]
Since \(\zeta_{m,\gamma}(0)=0\), the determinant is invariant under (4.3). With \(m\) fixed, the exact determinant formula gives the stated ratio. This proves Corollary A1.

### 4.2 Massless branch determinants and eta factorisation

Let \(m=0\), \(q:=e^{-L/R}\), and \(\tau:=iL/(2\pi R)\), so \(q=e^{2\pi i\tau}\). Define the symmetric (\(\tanh\)) and antisymmetric (\(\coth\)) branch zeta functions
\[
\zeta_-^{0}(s):=2\sum_{n=1}^{\infty}
 \left(\frac nR\tanh\frac{nL}{2R}\right)^{-\gamma s},
\qquad
\zeta_+^{0}(s):=2\sum_{n=1}^{\infty}
 \left(\frac nR\coth\frac{nL}{2R}\right)^{-\gamma s}.
\tag{4.4}
\]
Since \(A_n=\coth(nL/(2R))=(1+q^n)/(1-q^n)\),
\[
\zeta_-^{0}(s)=2R^{\gamma s}\sum_{n\ge1}n^{-\gamma s}e^{\gamma s\ln A_n},
\qquad
\zeta_+^{0}(s)=2R^{\gamma s}\sum_{n\ge1}n^{-\gamma s}e^{-\gamma s\ln A_n}.
\]
Because \(\ln A_n=O(q^n)\), the sums \(\sum n^{-\gamma s}\ln A_n\) and \(\sum n^{-\gamma s}(e^{\pm\gamma s\ln A_n}-1\mp\gamma s\ln A_n)\) converge exponentially and define entire functions of \(s\). Therefore, near \(s=0\),
\[
\zeta_-^{0}(s)=2R^{\gamma s}\zeta_R(\gamma s)
 +2\gamma s R^{\gamma s}\sum_{n\ge1}n^{-\gamma s}\ln A_n
 +2R^{\gamma s}\sum_{n\ge1}n^{-\gamma s}
   \left(e^{\gamma s\ln A_n}-1-\gamma s\ln A_n\right),
\tag{4.5}
\]
\[
\zeta_+^{0}(s)=2R^{\gamma s}\zeta_R(\gamma s)
 -2\gamma s R^{\gamma s}\sum_{n\ge1}n^{-\gamma s}\ln A_n
 +2R^{\gamma s}\sum_{n\ge1}n^{-\gamma s}
   \left(e^{-\gamma s\ln A_n}-1+\gamma s\ln A_n\right).
\tag{4.6}
\]
At \(s=0\), \(\zeta_\pm^0(0)=2\zeta_R(0)=-1\). Differentiating and using \(\sum_{n\ge1}\ln A_n=\log\prod_{n\ge1}\coth(nL/(2R))\),
\[
(\zeta_-^0)'(0)=-\gamma\log(2\pi R)+2\gamma\log\prod_{n\ge1}A_n,
\]
\[
(\zeta_+^0)'(0)=-\gamma\log(2\pi R)-2\gamma\log\prod_{n\ge1}A_n.
\tag{4.7}
\]
From \(\eta(\tau)=q^{1/24}\prod_{n\ge1}(1-q^n)\),
\[
\prod_{n\ge1}(1+q^n)
 =\frac{\prod_{n\ge1}(1-q^{2n})}{\prod_{n\ge1}(1-q^n)}
 =\frac{q^{-1/12}\eta(2\tau)}{q^{-1/24}\eta(\tau)}
 =q^{-1/24}\frac{\eta(2\tau)}{\eta(\tau)}.
\]
Hence
\[
\prod_{n\ge1}\tanh\frac{nL}{2R}
 =\prod_{n\ge1}\frac{1-q^n}{1+q^n}
 =\frac{\eta(\tau)^2}{\eta(2\tau)},
\qquad
\prod_{n\ge1}\coth\frac{nL}{2R}
 =\frac{\eta(2\tau)}{\eta(\tau)^2}.
\tag{4.8}
\]
Substituting (4.8) into (4.7),
\[
(\zeta_-^0)'(0)
 =-\gamma\left[\log(2\pi R)+4\log\eta(\tau)-2\log\eta(2\tau)\right],
\]
\[
(\zeta_+^0)'(0)
 =-\gamma\left[\log(2\pi R)+2\log\eta(2\tau)-4\log\eta(\tau)\right].
\]
Exponentiating with a minus sign gives the two branch determinants in Corollary A2. Their product is
\[
(2\pi R)^{2\gamma}\,
\eta(\tau)^{4\gamma-4\gamma}\eta(2\tau)^{-2\gamma+2\gamma}
 =(2\pi R)^{2\gamma}.
\]
Multiplying by the constant antisymmetric mode determinant \((2/L)^\gamma\) yields \((8\pi^2R^2/L)^\gamma\), as claimed. ∎

---

## 5. Positivity and reflection positivity

### 5.1 Positivity of the operator

From Lemma 1.1, \(\Lambda_{m,R,L}\) is nonnegative for \(m\ge0\) and strictly positive for \(m>0\); for \(m=0\), \(\ker\Lambda_{0,R,L}=\mathbb C\mathbf 1\). By the spectral theorem, for every \(\gamma>0\), \(\Lambda_{m,R,L}^{\gamma}\) is nonnegative with the same kernel, and for \(m>0\) strictly positive. Thus there are no negative eigenvalues (no ghosts) for any \(\gamma>0\). ∎

### 5.2 Reflection positivity of the boundary Gaussian covariance

Let \(m\ge0\), \(\gamma>0\), and put \(C_{m,\gamma}:=\Lambda_{m,R,L}^{-\gamma}\), defined on \(H_0\) for \(m=0\) and on all of \(L^2(\partial M)\) for \(m>0\). This is the covariance operator (positive quadratic form) of the centered boundary Gaussian field with quadratic form \(\langle f,\Lambda_{m,R,L}^{\gamma}f\rangle\). For \(\gamma>1\) it is trace class on the one-dimensional boundary, so it defines a genuine Gaussian probability measure; for \(0<\gamma\le1\) the same quadratic-form inequality is the standard OS reflection-positivity statement (a Gaussian measure exists on the usual distributional extension). We only use the explicit form inequality (5.1).

Let \(\Theta\) be the reflection \((x,y)\mapsto(x,L-y)\). For real \(f\) supported on one boundary component (say \(\Sigma_0\)), reflection positivity in the sense of Osterwalder–Schrader is the inequality
\[
\langle f,\Theta f\rangle_{C_{m,\gamma}}\ge0.
\tag{5.1}
\]
We compute it explicitly. In the Fourier basis \(\phi_n(x)=e^{inx/R}/\sqrt{2\pi R}\), the covariance acts mode-wise by the \(2\times2\) matrix
\[
C_{m,\gamma,n}
 =\lambda_{n,-}^{-\gamma}P_s+\lambda_{n,+}^{-\gamma}P_a,
\qquad
P_s=\frac12\begin{pmatrix}1&1\\1&1\end{pmatrix},\quad
P_a=\frac12\begin{pmatrix}1&-1\\-1&1\end{pmatrix},
\tag{5.2}
\]
where \(n\) runs over all integers when \(m>0\), and over \(n\ne0\) on \(H_0\) when \(m=0\). The off-diagonal entry between the two boundary components is
\[
c_n:=(C_{m,\gamma,n})_{0,L}
 =\frac12\left(\lambda_{n,-}^{-\gamma}-\lambda_{n,+}^{-\gamma}\right).
\tag{5.3}
\]
Because \(0<\lambda_{n,-}<\lambda_{n,+}\), we have \(\lambda_{n,-}^{-\gamma}>\lambda_{n,+}^{-\gamma}>0\) for every \(\gamma>0\). Hence \(c_n>0\) for all included \(n\) (including \(n=0\) when \(m>0\)).

If \(f\) is supported on \(\Sigma_0\) with Fourier coefficients \(\widehat f_n\) (and \(\widehat f_0=0\) when \(m=0\)), then only the \((0,L)\)-entry contributes to \(\langle f,\Theta f\rangle\):
\[
\langle f,\Theta f\rangle_{C_{m,\gamma}}
 =\sum_{n\in\mathbb Z}c_{|n|}\,|\widehat f_n|^2\ge0,
\tag{5.4}
\]
with the sum over the included modes; for nonzero \(f\) it is strictly positive because every \(c_n>0\). This proves Theorem B. ∎

**Sharpness.** If \(\gamma<0\), then \(\lambda_{n,-}^{-\gamma}<\lambda_{n,+}^{-\gamma}\) and therefore \(c_n<0\) for every included \(n\); an explicit function supported on one component with a nonzero Fourier mode gives \(\langle f,\Theta f\rangle<0\). For \(\gamma=0\), \(C=\mathrm{id}\) and \(\langle f,\Theta f\rangle=0\) for disjoint supports. Thus, for the covariance associated with the forward fractional kinetic operator \(\Lambda_{m,R,L}^{\gamma}\), reflection positivity holds precisely for \(\gamma>0\). ∎

**Remark 5.1 (no ghost threshold).** For the forward fractional Steklov operator, \(\Lambda_{m,R,L}^{\gamma}\) is positive semidefinite and its covariance is reflection positive for every \(\gamma>0\). In particular, the supercritical range \(\gamma>1\) has no negative modes and no failure of reflection positivity.

---

## 6. Comparison with the conformal fractional Laplacian on \(S^d\) (imported)

The archived report `results/fractional_qft_string_findings/swarm_smy45encj_m5/proof.md` (Proposition 1.1) proves that the conformal fractional Laplacian \(P_{2\gamma}^{S^d}\) on the round \(d\)-sphere has eigenvalues
\[
\lambda_l(\gamma)=\frac{\Gamma(l+d/2+\gamma)}{\Gamma(l+d/2-\gamma)},\qquad l=0,1,2,\dots,
\]
is positive definite for \(0<\gamma<d/2\), has constants in its kernel at \(\gamma=d/2\), and has the constant mode as a unique negative eigenvalue for \(d/2<\gamma<d/2+1\). The archived audit (`results/fractional_qft_string_findings/swarm_smy45encj_m8/report.md`, §3.4) further records that the boundary generalized free field of dimension \(\Delta=d/2-\gamma\) satisfies the scalar unitarity/OS bound only for \(\gamma\le1\) (for \(d\ge2\)) or \(\gamma\le1/2\) (for \(d=1\)), leaving the strict gap \(1<\gamma<d/2\) for \(d\ge3\) where \(P_{2\gamma}^{S^d}\) is positive but the boundary field is nonunitary. We import these archived statements and do not re-prove them.

The contrast with Theorem B is structural and sharp:

* \(P_{2\gamma}^{S^d}\) is a conformally covariant operator with a \(\gamma\)-dependent ratio of Gamma functions, whose positivity can fail at \(\gamma\ge d/2\).
* The Steklov operator \(\Lambda_{m,R,L}\) is a positive order-one operator whose positive powers are simply its spectral powers; hence all \(\gamma>0\) are positive and reflection positive, with no ghost threshold and no \(1<\gamma<d/2\) gap.
* The massless cylinder operator is conformally covariant (4.2) but has a nonzero constant-scale anomaly \(\zeta_{0,\gamma}(0)=-1\); the massive operator breaks conformal covariance for nonconstant \(\omega\) while its zeta anomaly vanishes, \(\zeta_{m,\gamma}(0)=0\).

---

## 7. Verification

`verify.py` is deterministic (mpmath at 60 decimal digits, fixed loops and parameter sets; sympy for symbolic identities). It performs 40 checks:

1. symbolic eigenvector/eigenvalue, determinant, trace and positivity checks for the mode matrix (2.1) and the constant mode matrix;
2. classical values \(\zeta_R(0)=-1/2\), \(\zeta_R(-1)=-1/12\), \(\zeta_R'(0)=-\frac12\log(2\pi)\);
3. positivity of the spectrum for sample parameters and the direct-sum vs. analytically continued zeta identity at \(s=8/\gamma\) (six parameter sets, \(m=0\) and \(m>0\));
4. analyticity of the correction \(F\): \(F(0)=0\), \(F'(0)=0\), \(F''(0)=4\gamma^2\sum(\ln A_n)^2\);
5. the product lemma \(\prod(1+(mR/n)^2)=\sinh(\pi mR)/(\pi mR)\), the zeta-regularized product \(\prod(n/R)=\sqrt{2\pi R}\), and \(S_m'(0)=\frac12\log[m/(2\sinh(\pi mR))]\);
6. determinant formulas, scale laws, \(L\)-independence of the massive determinant, the \(m\to0\) ratio, and the massless \(\gamma=1\) matching with the prior-art formula;
7. the residue \(4R/\gamma\) at \(s=1/\gamma\);
8. the massless branch eta formulas, eta \(S\)-law, and product identities;
9. positivity of \(c_n\) for \(\gamma\in\{0.5,1,1.5,3\}\), an explicit positive reflection-positive quadratic form, and comparison of \(c_n\) with the matrix eigen-decomposition.

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.

---

## 8. Scope, limitations, and prior art

* **Prior art.** The massless (\(\gamma=1\), \(m=0\)) Steklov determinant on a flat cylinder/annulus is known: Guillarmou–Guillopé, arXiv:math/0701727 (appendix on the cylinder), and Jin–Wang, arXiv:2607.10108, Proposition 3.4, where for circumference \(2\pi\) and height \(L\) it is \(\log\det' \Lambda=\log(2/L)+2\log(2\pi)=\log(8\pi^2/L)\), matching our \(m=0,\gamma=1,R=1\) case. We make no novelty claim for that special case. The massive \(m>0\) determinant \(\det\Lambda_{m,R,L}=[2\sinh(\pi mR)]^2\), its \(L\)-independence, the fractional-order statement, the eta branch split, and the reflection-positivity theorem for all \(\gamma>0\) are the content of this report; according to the searches recorded in `sources.md`, no prior source for the massive determinant was found.
* **What is not claimed.** We do not compute a general nonconstant–Weyl Polyakov formula for the Steklov determinant (for nonconstant \(\omega\), \(e^{-\omega}\Lambda\) is not a simple power of \(\Lambda\), although the operator identity (4.2) is exact). We do not construct an interacting boundary field theory; Theorem B is the exact Gaussian covariance reflection-positivity statement. The comparison with \(S^d\) uses archived results, not new proofs of the conformal fractional Laplacian theory.
