# Sources, provenance and separation of material

No literature-priority claim is made. This file separates classical background, archived accepted material, and the new results of the present report.

## 1. Classical background (used as standard inputs)

1. **Spectral theory on \(S^2\) and spherical harmonics.** The eigenvalues \(l(l+1)\) with multiplicity \(2l+1\), and the addition theorem \(\sum_{m=1}^{2l+1}Y_{lm}(x)Y_{lm}(y)=\frac{2l+1}{4\pi}P_l(\cos\gamma)\). Standard spectral theory of the Laplace–Beltrami operator on a compact Riemannian manifold.
2. **Legendre polynomials and Gegenbauer polynomials.** The generating functions
   \[
   (1-2xr+r^2)^{-1/2}=\sum_{l=0}^\infty P_l(x)r^l,\qquad
   (1-2xr+r^2)^{-\lambda}=\sum_{n=0}^\infty C_n^\lambda(x)r^n,
   \]
   the identity \(P_{n+1}'(x)=C_n^{3/2}(x)\), the bounds \(|P_l(x)|\le1\), \(|P_l'(x)|\le l(l+1)/2\), and \(|C_n^{3/2}(x)|\le C_n^{3/2}(1)=(n+1)(n+2)/2\). These are standard facts from orthogonal polynomials (e.g. Szegő, *Orthogonal Polynomials*; DLMF Chapter 18).
3. **Modified Bessel functions.** The positive power series
   \[
   I_\nu(z)=\sum_{k=0}^{\infty}\frac{(z/2)^{2k+\nu}}{k!\,\Gamma(k+\nu+1)}
   \quad(\nu>-1,\ z>0),
   \]
   the recurrences \(I_\nu'=I_{\nu+1}+\nu I_\nu/z\) and \(I_\mu'=I_{\mu-1}-\mu I_\mu/z\), and the elementary asymptotics near \(0\) and infinity. Standard special-function references (DLMF Chapter 10; Watson, *A Treatise on the Theory of Bessel Functions*).
4. **Gamma function identities.** Legendre duplication formula
   \[
   \Gamma(2z)=\frac{2^{2z-1}}{\sqrt\pi}\,\Gamma(z)\Gamma\!\left(z+\tfrac12\right)
   \]
   and \(\Gamma(p)^{-1}\int_0^\infty e^{-pt}t^{p-1}dt\).
5. **Analytic tools.** Tonelli/Fubini, dominated convergence, the standard differentiation theorem for pointwise convergent sequences with uniformly convergent derivatives, Abel summation regularization, and the layer-cake representation \(\phi(v)=\int_v^\infty(-\phi'(r))dr\) for a decreasing absolutely continuous function with zero limit at infinity.
6. **Elementary inequalities.** The spherical triangle inequality; concavity implies subadditivity when \(f(0)=0\); the power-series facts \(t\cosh t-\sinh t\ge t^3/3\) and monotonicity of \(\sinh t/t\) on \(t>0\); and elementary bounds used in the coth inequality.

## 2. Archived accepted material (not re-proved)

1. **Volume I, Part VII (`smy3n6sgg/m3`, report.md).** Definition of the spectral Green resistance \(R_s\), the exact sphere formula (6.4), the finiteness threshold \(s>n/2\), the Hilbert-metric property of \(\sqrt{R_s}\), the local three-regime asymptotics, the failure of the triangle inequality for all \(s>(n+1)/2\) via small collinear triple, and the circle threshold. On \(S^2\) these give finiteness for \(s>1\) and failure for \(s>3/2\).
2. **Volume III accepted report `smy52qsdd_m5`.** Exact \(R_2\) and \(R_3\) formulas on \(S^2\), with the explicit \(s=2\) witness \(R_2(\pi/2)>2R_2(\pi/4)\). Its "What is not claimed" section explicitly leaves global metricity in \(1<s\le3/2\) (including \(s=3/2\)) open. The present report addresses that point and does not re-prove its exact closed forms.
3. **Volume III's collection / Volume I summary tables.** The statement that \(R_s\) fails above \((n+1)/2\) and that the global metricity range in dimensions \(n\ge2\) remained open.

## 3. New material in this report

All of the following are derived in this report and are not taken from the classical or archived list.

1. The **Bessel–Abel integral representation** (Lemma 1)
   \[
   R_s'(\gamma)=\frac{\sin\gamma}{2^{5/2}\sqrt{\pi}\,\Gamma(s)}
   \int_0^\infty\frac{t^{s-1/2}I_{s-3/2}(t/2)}
   {(\cosh t-\cos\gamma)^{3/2}}\,dt,
   \]
   with the justification of differentiability via Abel regularization, the coefficient moment representation (2.3)–(2.9), and the integrated formula (0.5). The core coefficient identity (2.8)–(2.9) is the closed-form summation of the binomial expansion of \([l(l+1)]^{-s}\) in terms of \(I_{s-3/2}\).
2. **Lemma A:** for \(1<s\le3/2\), the density
   \(\sigma_s(t)=t^{s-1/2}I_{s-3/2}(t/2)/\sinh t\)
   is strictly decreasing on \((0,\infty)\). The proof uses Bessel ratio bounds \(R_\nu(z)\le z/(a+1)\), \(R_\nu(z)<1\) for \(z\ge1\), the Riccati equation \(R_\nu'=1-R_\nu^2-aR_\nu/z\), and the elementary coth bound \(\coth t\ge1/t+t/8\) for \(0<t\le2\).
3. **Lemma B:** for any positive continuous nonincreasing density \(\phi\) on \((0,\infty)\) with \(\phi(\infty)=0\),
   \[
   \frac{M_{5/2}(d)}{M_{3/2}(d)}\ge\frac{1}{3d},
   \qquad M_q(d)=\int_0^\infty\phi(u)(u+d)^{-q}\,du.
   \]
   This is proved by integrating by parts/layer cake and evaluating the truncated intervals explicitly.
4. **Strict concavity theorem:** \(R_s''(\gamma)<0\) for every \(0<\gamma<\pi\) and every \(1<s\le3/2\), obtained by combining Lemma B with the identity \(x^2-3+2x\cosh t=2x(\cosh t-x)-3(1-x^2)\). For \(x\le0\) the sign is pointwise; for \(x>0\) it follows from \(M_{5/2}/M_{3/2}\ge1/(3d)\).
5. **Global metricity on \(S^2\):** strict monotonicity and strict concavity imply subadditivity on \([0,\pi]\), and the spherical triangle inequality then yields
   \(R_s(X,Y)\le R_s(X,Z)+R_s(Z,Y)\) for all \(X,Y,Z\in S^2\). Together with archived failure for \(s>3/2\) and infinitude for \(s\le1\), this establishes the exact range \(1<s\le3/2\) (The Theorem, equation (0.2)), including the critical endpoint \(s=3/2\).
6. Deterministic numerical/symbolic corroboration in `verify.py` and `verify_output.txt`.

## 4. Scope exclusions

The report does not treat flat tori \(T^2\), general closed Riemannian surfaces or higher-dimensional spheres, non-spectral fractional Laplacians, manifolds with boundary, or possible direct definitions of resistance metrics. It does not assert a global threshold for dimensions \(n\ge3\). No external literature search/priority assertion is made.
