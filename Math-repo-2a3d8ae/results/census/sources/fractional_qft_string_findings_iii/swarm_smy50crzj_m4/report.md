# Fractional Maxwell on a flat two-torus: exact BRST partition, Weyl/modular anomalies, and a local stress-tensor no-go

**Swarm `smy50crzj`, member `m4`, direction `d5` (target N3).**

**Status.** Complete theorem package for the free spectral fractional Maxwell field on a flat two-torus, with proofs, explicit hypotheses and deterministic verification in `verify.py` (saved output `verify_output.txt`, ending in `ALL CHECKS PASSED`). Imported classical facts are listed in §2 and in `sources.md`.

---

## 0. Summary of results

Let \(T^2=\mathbb R^2/(2\pi\mathbb Z)^2\), let \(\tau=x+iy\in\mathbb H\), and let
\[
g_{\tau,A}=\frac{A}{4\pi^2 y}\,\bigl|d\sigma^1+\tau\,d\sigma^2\bigr|^2
\]
be the flat metric of area \(A>0\) and modulus \(\tau\). Let \(L_g=-\Delta_g\) be the nonnegative Hodge/scalar Laplacian and let, for \(0<\sigma<1\),
\[
S_\sigma[A;g]
 =\frac{1}{4}\int_{T^2} F_{\mu\nu}\,(L_g)^{\sigma-1}F^{\mu\nu}\,\mathrm{dvol}_g ,
 \qquad F=dA,
\tag{0.1}
\]
with gauge coupling normalized to \(e=1\), trivial flux sector, and the harmonic \(2\)-form mode omitted (equivalently \(F\) mean-zero). This is the free fractional Maxwell action studied in the archived report `swarm_smy45encj_m7`; its flat-space action and transverse propagator are imported, not reproved as new.

Fix the standard \(L^2\) Faddeev–Popov/BRST measure and integrate out the two harmonic holonomies (a constant factor independent of \(\tau,A\)). Then:

1. **Exact gauge partition and effective determinant.**  For every \(0<\sigma<1\) and every \(\tau\in\mathbb H\), \(A>0\),
   \[
   \boxed{\ Z^{\rm osc}_{\sigma}(\tau,A)
     =\left(\det{}'_\zeta L_{g_{\tau,A}}\right)^{(1-\sigma)/2}
     =\left(A\,y\,|\eta(\tau)|^4\right)^{(1-\sigma)/2}\ }\ ,
   \tag{0.2}
   \]
   where \(\det'\) omits the constant mode and \(\eta\) is the Dedekind eta function. Equivalently, the BRST effective determinant is
   \[
   \mathcal D_\sigma(\tau,A)
   :=\frac{\det{}'(L_g^\sigma)}{\det{}'(L_g)}
   =\left(A\,y\,|\eta(\tau)|^4\right)^{\sigma-1},
   \qquad
   Z^{\rm osc}_\sigma=\mathcal D_\sigma^{-1/2}.
   \tag{0.3}
   \]
   At \(\sigma=1\) one has \(Z^{\rm osc}_1=1\): the nonzero-mode partition of two-dimensional Maxwell theory cancels completely, as required by its local topological nature in \(D=2\).

2. **Fixed-area modular invariance.**  For fixed \(A>0\), every \(\sigma\in(0,1)\) and every \(\gamma=\begin{pmatrix}a&b\\ c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z)\),
   \[
   Z^{\rm osc}_{\sigma}(\gamma\tau,A)=Z^{\rm osc}_{\sigma}(\tau,A).
   \tag{0.4}
   \]
   Thus the fixed-area partition is exactly modular invariant for every fractional order.

3. **Raw-metric modular anomaly.**  For the unnormalized metric \(g_\tau:=g_{\tau,4\pi^2 y}\) of area \(4\pi^2y\),
   \[
   Z^{\rm raw}_\sigma(\tau)
     :=\left(4\pi^2 y^2|\eta(\tau)|^4\right)^{(1-\sigma)/2},
   \tag{0.5}
   \]
   and
   \[
   \boxed{\ Z^{\rm raw}_\sigma(\gamma\tau)
     =|c\tau+d|^{\,\sigma-1}\,Z^{\rm raw}_\sigma(\tau)\ }.
   \tag{0.6}
   \]
   In particular \(T:\tau\mapsto\tau+1\) has no anomaly, while \(S:\tau\mapsto-1/\tau\) gives the factor \(|\tau|^{\sigma-1}\). The factor
   \[
   a_\sigma(\gamma,\tau):=|c\tau+d|^{\sigma-1}
   \tag{0.7}
   \]
   is a positive \(1\)-cocycle. It vanishes identically at \(\sigma=1\).

4. **Constant-Weyl anomaly and its equivalence to the modular anomaly.**  Under a constant Weyl rescaling \(g\mapsto c\,g\) (\(c>0\)),
   \[
   \boxed{\ Z^{\rm osc}_\sigma(cg)=c^{\,(1-\sigma)/2}\,Z^{\rm osc}_\sigma(g)\ }.
   \tag{0.8}
   \]
   The modular anomaly (0.6) is exactly this Weyl weight evaluated at \(c=|c\tau+d|^{-2}\):
   \[
   \bigl(|c\tau+d|^{-2}\bigr)^{(1-\sigma)/2}
     =|c\tau+d|^{\sigma-1}.
   \tag{0.9}
   \]
   Hence in this gauge sector the modular factor is a conformal (area) normalization factor, and both anomalies disappear only at \(\sigma=1\).

5. **Transverse two-point function.**  On nonzero torus momenta (and on \(\mathbb R^2\setminus\{0\}\)),
   \[
   \widehat C^{\mu\nu}_{\sigma}(k)
     =P_T^{\mu\nu}(k)\,|k|^{-2\sigma},
   \qquad
   P_T^{\mu\nu}(k)=\delta^{\mu\nu}-\frac{k^\mu k^\nu}{|k|^2}.
   \tag{0.10}
   \]
   This recovers the exact transverse propagator of the archived fractional Maxwell report and is the inverse of the coexact kernel \(K_\sigma=P_T L^\sigma\) used below.

6. **Nonlocal canonical stress tensor and sharp local no-go.**
   The metric variation of (0.1) defines a symmetric, gauge-invariant, conserved (on-shell) nonlocal stress tensor \(T^{(\sigma)}_{\mu\nu}\). Under a constant Weyl scaling \(g\mapsto c\,g\),
   \[
   S_\sigma[A;c\,g]=c^{-\sigma}S_\sigma[A;g],
   \tag{0.11}
   \]
   and therefore
   \[
   \int_{T^2} T^{(\sigma)\mu}{}_{\mu}\,\mathrm{dvol}_g
     =2\sigma\,S_\sigma[A;g].
   \tag{0.12}
   \]
   **No-go theorem (Theorem 5.3 below).** For every noninteger \(\sigma\in(0,1)\) (and in fact for every noninteger \(\sigma>0\)), there is no symmetric, gauge-invariant local stress tensor of finite differential order in \(F\) whose bilinear part reproduces the canonical fractional trace (0.12), even modulo local identically conserved improvements. The obstruction is the Fourier symbol: the canonical trace acts on a transverse mode with eigenvalue \(\sigma |k|^{2\sigma}\), whereas every local gauge-invariant quadratic trace acts by a finite polynomial in \(k\) (integer even powers, the lowest being \(|k|^2\) from \(F^2\)). The exponents cannot agree on the infinite torus momentum lattice. At \(\sigma=1\) the local Maxwell tensor
   \[
   T^{\rm loc}_{\mu\nu}=F_{\mu\rho}F_\nu{}^\rho-\frac14 g_{\mu\nu}F_{\alpha\beta}F^{\alpha\beta}
   \tag{0.13}
   \]
   has trace \(\frac12F^2=2S_1\) and saturates the obstruction, making \(\sigma=1\) sharp.

---

## 1. Definitions and conventions

Write \(\tau=x+iy\), \(y>0\), and \(\sigma=(\sigma^1,\sigma^2)\in[0,2\pi)^2\). The metric \(g_{\tau,A}\) in (0.1) has
\[
\operatorname{Area}(g_{\tau,A})=A,\qquad
g_\tau:=g_{\tau,\,4\pi^2 y}=|d\sigma^1+\tau\,d\sigma^2|^2,
\qquad \operatorname{Area}(g_\tau)=4\pi^2 y .
\tag{1.1}
\]
The scalar Laplacian \(L_{g_{\tau,A}}\) has eigenvalues
\[
\lambda_{m,n}^{(\tau,A)}
 =\frac{4\pi^2}{A}\,\frac{|m\tau+n|^2}{y},
 \qquad (m,n)\in\mathbb Z^2\setminus\{(0,0)\}.
\tag{1.2}
\]
We use the nonnegative spectral power \(L^\alpha\) for \(\alpha\in\mathbb R\) on the orthogonal complement of the zero mode. The action (0.1) is the spectral fractional Maxwell action of `swarm_smy45encj_m7`; on flat space its equivalence with the La Nave–Phillips fractional \(1\)-form action is imported from that report and is not claimed as new here.

The torus has two harmonic \(1\)-forms. We work in the trivial-flux sector (equivalently take \(F=dA\) with mean-zero \(2\)-form component; for compact \(U(1)\) the nontrivial constant curvature/flux mode is excluded because \(L^{\sigma-1}\) is not defined on its zero eigenvalue). The harmonic holonomy zero modes have zero action; for compact \(U(1)\) their Haar measure is a finite factor independent of \(\tau,A\) and is factored out. For a noncompact gauge field the corresponding infinite volume is divided out. The factor is unchanged by constant Weyl rescaling and is carried to a constant by the affine \(\mathrm{SL}_2(\mathbb Z)\) action on holonomies.

Let
\[
\eta(\tau)=e^{\pi i\tau/12}\prod_{n\ge1}(1-e^{2\pi i n\tau}),
\tag{1.3}
\]
so that
\[
\eta(\tau+1)=e^{\pi i/12}\eta(\tau),\qquad
\eta(-1/\tau)=(-i\tau)^{1/2}\eta(\tau).
\tag{1.4}
\]
For general \(\gamma=\begin{pmatrix}a&b\\ c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z)\), writing \(j(\gamma,\tau)=c\tau+d\),
\[
|\eta(\gamma\tau)|=|c\tau+d|^{1/2}|\eta(\tau)|,
\qquad
\operatorname{Im}(\gamma\tau)=\frac{y}{|c\tau+d|^2}.
\tag{1.5}
\]

The fractional exponent range can be any \(\sigma>0\) for which (0.1) is defined on nonzero modes; the principal range in this report is \(0<\sigma<1\). Statements at integer \(\sigma\) are included only to identify the sharp local point \(\sigma=1\).

---

## 2. Imported classical facts

The proof uses the following standard inputs. Exact statements and references are collected in `sources.md`.

**(I1) Hodge decomposition on a flat two-torus.**  The space of real \(1\)-forms splits orthogonally as
\[
\Omega^1(T^2)
 =\mathcal H^1\oplus dC^\infty_0(T^2)\oplus d^*C^\infty_0(T^2),
\qquad \dim\mathcal H^1=2,
\tag{2.1}
\]
where \(C^\infty_0\) denotes mean-zero functions. On nonzero Fourier modes, \(d^*d\) on scalar functions equals \(L\), and the Hodge Laplacian on the coexact summand has exactly one copy of the nonzero scalar spectrum (1.2). In dimension two, the 2-form \(F=dA_T\) of a coexact 1-form is scalar and \(d^*d\) on coexact 1-forms equals \(L\).

**(I2) Spectral functional calculus and zeta determinants.**  For a positive self-adjoint operator \(L\) with eigenvalues \(\lambda_n>0\),
\[
\zeta_{L^\alpha}(z)=\sum_n\lambda_n^{-\alpha z}=\zeta_L(\alpha z),
\qquad
\det{}_\zeta(L^\alpha)
 =\exp\!\bigl(-\zeta_{L^\alpha}'(0)\bigr)
 =\bigl(\det{}_\zeta L\bigr)^\alpha .
\tag{2.2}
\]
This holds for every real \(\alpha>0\). Primed quantities omit finite-dimensional zero modes.

**(I3) Flat-torus Laplacian determinant (Kronecker second limit formula).**  For every \(\tau\in\mathbb H\) and \(A>0\),
\[
\det{}_\zeta' L_{g_{\tau,A}}=A\,y\,|\eta(\tau)|^4,
\tag{2.3}
\]
with the standard normalization of the Dedekind eta function in (1.3). At fixed \(A=4\pi^2\) this is the classical Ray–Singer determinant \(4\pi^2 y|\eta|^4\); the general-area normalization was proved and numerically checked in the archived report `swarm_smy4zfn80_m5`. We import (2.3) rather than reprove it. It is equivalent to Kronecker's limit formula for the Epstein–Eisenstein series.

**(I4) Abelian Faddeev–Popov/BRST gauge fixing.**  For the free Abelian gauge field with standard \(L^2\) path-integral measure, quotienting by \(A\mapsto A+d\chi\) with the standard scalar \(L^2\) measure on gauge parameters gives
\[
Z_{\rm quotient}
 =\det{}'(L)\int \mathcal D A\,\delta(d^*A)\,e^{-S[A]},
\tag{2.4}
\]
in Lorenz gauge \(d^*A=0\), where \(\det{}'(L)\) is the ghost/FP determinant. Constant gauge transformations and harmonic modes are factored separately. The finite-dimensional justification is reproduced in §3 so the sign and power of every determinant are explicit.

**(I5) Constant conformal scaling of the Hodge Laplacian in dimension two.**  For \(c>0\) and a 2-form \(\alpha\),
\[
L_{c g}=c^{-1}L_g,\qquad
\langle\alpha,\beta\rangle_{L^2(cg)}=c^{-1}\langle\alpha,\beta\rangle_{L^2(g)}.
\tag{2.5}
\]
The first identity follows because the Levi-Civita connection is unchanged by a constant rescaling of the metric and the inverse metric scales by \(c^{-1}\); equivalently \(d^*_{cg}=c^{-1}d^*_g\) on 2-forms in dimension two. Consequently
\[
(L_{cg})^{\sigma-1}=c^{1-\sigma}L_g^{\sigma-1}.
\tag{2.6}
\]

**(I6) Stress tensor as metric variation.**  For a diffeomorphism-invariant action \(S[A;g]\), the symmetric stress tensor is defined distributionally by
\[
\delta S[A;g]
 =\frac12\int_{T^2} T_{\mu\nu}\,\delta g^{\mu\nu}\,\mathrm{dvol}_g ,
\tag{2.7}
\]
and satisfies \(\nabla^\mu T_{\mu\nu}=0\) modulo the field equations. Gauge invariance follows when \(S\) depends on \(A\) only through \(F=dA\). Functional derivatives of spectral functions are understood by the elliptic pseudodifferential calculus on the nonzero 2-form spectrum.

**(I7) Polynomial Fourier symbols of local operators.**  A local differential operator of finite order \(N\) with constant coefficients on a flat torus has a polynomial symbol in \(k\). A local gauge-invariant scalar quadratic in \(F\) and finitely many derivatives has, after integration by parts, a polynomial symbol multiplying \(|\widehat A_T(k)|^2\); total divergences integrate to zero on a closed torus.

---

## 3. Exact Hodge/BRST reduction and the gauge partition

### Lemma 3.1 (Hodge reduction of the fractional Maxwell action)

Let \(A=A_h+d\chi+A_T\), with \(A_h\in\mathcal H^1\), \(\chi\in C^\infty_0\), and \(A_T\in d^*C^\infty_0\). Then \(F=dA=dA_T\), and the action (0.1) is independent of \(A_h\) and \(\chi\). On a nonzero scalar eigenmode with eigenvalue \(\lambda>0\), the coexact component \(A_T\) has one real degree of freedom and
\[
S_\sigma[A_T]
 =\frac12\sum_{(m,n)\ne(0,0)}
   \bigl(\lambda_{m,n}^{(\tau,A)}\bigr)^\sigma
   |\widehat A_T(m,n)|^2 .
\tag{3.1}
\]
Equivalently, on the coexact subspace the associated Euler–Lagrange operator is \(L_g^\sigma\), while the transverse propagator is \(P_TL_g^{-\sigma}\).

**Proof.**  In two dimensions, \(A_T\) is coexact; its exterior derivative \(F=dA_T\) is a mean-zero 2-form. Let \(F=f\,\mathrm{dvol}\). Then
\[
\frac14\int F_{\mu\nu}(L^{\sigma-1}F)^{\mu\nu}\mathrm{dvol}
 =\frac12\int f\,L^{\sigma-1}f\,\mathrm{dvol}.
\tag{3.2}
\]
The map \(d:\{\text{coexact 1-forms}\}\to\{\text{mean-zero 2-forms}\}\) is an isomorphism on every nonzero Fourier mode, and \(d^*d=L\) on coexact 1-forms. Hence, writing \(F=dA_T\),
\[
S_\sigma
 =\frac12\langle F,L^{\sigma-1}F\rangle_{L^2(2\text{-forms})}
 =\frac12\langle A_T,d^*L^{\sigma-1}dA_T\rangle
 =\frac12\langle A_T,L^\sigma A_T\rangle ,
\tag{3.3}
\]
using that \(L\) commutes with \(d\) and \(d^*d=L\) on the coexact summand. Diagonalizing \(L\) gives (3.1). The inverse of (3.3) on the transverse quotient is \(P_TL^{-\sigma}\), giving (0.10). ∎

### Lemma 3.2 (Standard FP/BRST determinant count)

With the standard scalar \(L^2\) measure on gauge parameters and the Lorenz condition \(d^*A=0\), the nonzero-mode gauge quotient is
\[
Z^{\rm osc}_\sigma
 =\det{}'(L^\sigma)^{-1/2}\,\det{}'(L)^{-1/2}\,\det{}'(L)
 =\det{}'(L^\sigma)^{-1/2}\,\det{}'(L)^{+1/2}.
\tag{3.4}
\]
Here the three factors are respectively: coexact vector modes (one component per nonzero scalar mode), the gauge-fixed exact vector modes, and the complex scalar ghost. The result is independent of the choice of BRST-exact Lorenz-type gauge-fixing weight.

**Proof (finite-dimensional per mode and global notation).**  By (I4),
\[
Z^{\rm osc}_\sigma
 =\det{}'(L)\int \mathcal D A\,\delta(d^*A)\,e^{-S_\sigma[A]}.
\tag{3.5}
\]
Decompose \(A=A_T+d\chi\), with \(\chi\in C^\infty_0\); on an orthonormal exact coordinate put \(u=L^{1/2}\chi\), so that \(\|d\chi\|_{L^2}^2=\langle\chi,L\chi\rangle=\|u\|^2\). Then \(d^*(d\chi)=L\chi=L^{1/2}u\), while the integration measure on the orthogonal decomposition is \(\mathcal D A=\mathcal D A_T\,\mathcal D u\) (times the harmonic factor). In each scalar eigenbasis component,
\[
\delta(d^*A)=\delta(\lambda^{1/2}u)
 =\lambda^{-1/2}\delta(u),
\tag{3.6}
\]
so globally \(\delta(d^*A)=\det{}'(L)^{-1/2}\delta(u)\). The Gaussian integral over \(A_T\) with action (3.1) equals \(\det{}'(L^\sigma)^{-1/2}\) up to the standard normalization constant per mode. Multiplying by the ghost factor \(\det{}'(L)\) and (3.6) gives
\[
Z^{\rm osc}_\sigma
 =\det{}'(L)\,\det{}'(L)^{-1/2}\,\det{}'(L^\sigma)^{-1/2}
 =\det{}'(L^\sigma)^{-1/2}\,\det{}'(L)^{1/2}.
\tag{3.7}
\]
For a modified Lorenz operator \(G=L^aL_0d^*\) used with the covariant Gaussian weight \(\frac{1}{2\xi}\|GA\|^2\), the ghost operator is \(L^{a+1}\) and the longitudinal bosonic operator (in the orthonormal coordinate \(u=L^{1/2}\chi\)) is \(L^{2a+1}\); their exponents in \(\det L\) are \(+(a+1)\) and \(-(2a+1)/2\), whose sum is \(+1/2\), independent of \(a\). In the delta-function version (3.5) the same \(+1/2\) arises from ghost exponent \(+(a+1)\) and the delta-coordinate factor \(-(a+1/2)\). Hence (3.7) is unchanged. Equivalently, in covariant Feynman-like gauge the three factors in (3.4) show the cancellation explicitly. ∎

The zeta-regularized Gaussian measures for the vector, longitudinal and ghost sectors fix the normalization used in (3.7); any common finite-dimensional prefactor is independent of \(\tau\) and \(A\) and cancels from all ratios, anomalies and determinants. ∎

### Theorem 3.3 (exact fractional Maxwell torus partition)

For every \(\tau\in\mathbb H\), \(A>0\), and \(0<\sigma<\infty\),
\[
\boxed{\ Z^{\rm osc}_\sigma(\tau,A)
 =\bigl(\det{}'_\zeta L_{g_{\tau,A}}\bigr)^{(1-\sigma)/2}
 =\left(A\,y\,|\eta(\tau)|^4\right)^{(1-\sigma)/2}\ }.
\tag{3.8}
\]
Equivalently,
\[
\mathcal D_\sigma(\tau,A)
 :=\frac{\det{}'(L_{g_{\tau,A}}^\sigma)}
        {\det{}'(L_{g_{\tau,A}})}
 =\left(A\,y\,|\eta(\tau)|^4\right)^{\sigma-1}.
\tag{3.9}
\]

**Proof.**  By (2.2), \(\det{}'(L^\sigma)=(\det{}'L)^\sigma\). Inserting into (3.7) gives
\[
Z^{\rm osc}_\sigma
 =\bigl(\det{}'L\bigr)^{-\sigma/2}\bigl(\det{}'L\bigr)^{1/2}
 =\bigl(\det{}'L\bigr)^{(1-\sigma)/2}.
\tag{3.10}
\]
Now use the imported flat-torus determinant (2.3). ∎

### Remark 3.4 (normalization and comparison with a naive \(Z_1^\sigma\))

In \(D=2\) one has \(Z^{\rm osc}_1=1\), because ordinary Maxwell theory in two dimensions has no propagating nonzero modes after the ghost/gauge-fixing Jacobian is included. The extra factor relative to a \(\sigma\)-scaled normalization \(Z_1^\sigma\) is
\[
Z^{\rm osc}_\sigma=Z^{\rm osc}_1{}^\sigma\,
  \bigl(\det{}'L\bigr)^{(1-\sigma)/2}.
\tag{3.11}
\]
This factor is the scalar gauge-orbit/Jacobian determinant; it is independent of the choice of Lorenz-type gauge parameter but changes the Weyl and modular anomalies. It vanishes at \(\sigma=1\). Thus any statement \(Z_\sigma\propto Z_1^\sigma\) is correct only after a \(\sigma\)-dependent metric/measure normalization that absorbs this factor; with the standard \(L^2\) field and gauge-parameter measures, (3.8) is the exact torus partition. In \(D\) dimensions the same calculation gives the combined exponent \((1-\sigma(D-1))/2\); at \(\sigma=1\) it reduces to \(D/2-(D-1)/2=(2-D)/2\), the familiar \(D-2\) physical polarizations.

### Remark 3.5 (zero modes and holonomies)

The two harmonic 1-forms have \(F=0\), hence zero action. For compact \(U(1)\), the two holonomy angles live in \((S^1)^2\) and contribute a factor \(C_{\rm hol}=(2\pi)^2\), independent of \(\tau,A\). Under \(\gamma\in\mathrm{SL}_2(\mathbb Z)\) the holonomy vector transforms by the integral matrix \(\gamma^{-1}\pmod{\mathbb Z^2}\), which preserves Haar measure; under constant Weyl rescaling the angles are unchanged. For a noncompact gauge field one divides by the infinite harmonic translation volume. Neither choice affects (3.8), (0.6), or (0.8).

---

## 4. Modular and constant-Weyl anomalies

Let \(\gamma=\begin{pmatrix}a&b\\ c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z)\), \(\gamma\tau=(a\tau+b)/(c\tau+d)\), and \(j=c\tau+d\).

### Theorem 4.1 (fixed-area modular invariance)

For every fixed \(A>0\), every \(\tau\in\mathbb H\), and every \(\sigma>0\),
\[
Z^{\rm osc}_\sigma(\gamma\tau,A)=Z^{\rm osc}_\sigma(\tau,A).
\tag{4.1}
\]
In particular, the fixed-area fractional Maxwell partition is a modular-invariant positive function of \(\tau\) for every fractional order \(\sigma\), not only at \(\sigma=1\).

**Proof.**  By (1.5),
\[
\operatorname{Im}(\gamma\tau)\,|\eta(\gamma\tau)|^4
 =\frac{y}{|c\tau+d|^2}\cdot|c\tau+d|^2|\eta(\tau)|^4
 =y|\eta(\tau)|^4.
\tag{4.2}
\]
Insert this into (3.8) with \(A\) fixed. ∎

### Theorem 4.2 (raw-metric modular anomaly)

Let \(g_\tau=g_{\tau,4\pi^2 y}\) as in (1.1), and define
\[
Z^{\rm raw}_\sigma(\tau)
 :=\left(4\pi^2 y^2|\eta(\tau)|^4\right)^{(1-\sigma)/2}.
\tag{4.3}
\]
Then
\[
Z^{\rm raw}_\sigma(\gamma\tau)
 =|c\tau+d|^{\,\sigma-1}\,Z^{\rm raw}_\sigma(\tau).
\tag{4.4}
\]
In particular,
\[
Z^{\rm raw}_\sigma(-1/\tau)=|\tau|^{\sigma-1}Z^{\rm raw}_\sigma(\tau),\qquad
Z^{\rm raw}_\sigma(\tau+1)=Z^{\rm raw}_\sigma(\tau).
\tag{4.5}
\]

**Proof.**  For the raw metric \(A(\tau)=4\pi^2\tau_2\). Under \(\gamma\), \(\tau_2\mapsto\tau_2/|c\tau+d|^2\), so
\[
y(\gamma\tau)^2|\eta(\gamma\tau)|^4
 =\frac{y^2}{|j|^4}\cdot|j|^2|\eta|^4
 =\frac{y^2|\eta|^4}{|j|^2}.
\tag{4.6}
\]
Raising to the power \((1-\sigma)/2\) gives a factor \(|j|^{-(1-\sigma)}=|j|^{\sigma-1}\). ∎

### Theorem 4.3 (constant Weyl scaling and equivalence of anomalies)

Under \(g\mapsto c\,g\) with \(c>0\), keeping \(\tau\) fixed, the area changes \(A\mapsto cA\) and
\[
Z^{\rm osc}_\sigma(cg)=c^{(1-\sigma)/2}Z^{\rm osc}_\sigma(g).
\tag{4.7}
\]
Moreover the raw modular factor (4.4) is exactly this Weyl factor for the conformal scaling relating \(g_{\gamma\tau}\) and \(g_\tau\):
\[
g_{\gamma\tau}\ \text{is isometric to}\ |c\tau+d|^{-2}g_\tau,
\tag{4.8}
\]
so
\[
\bigl(|c\tau+d|^{-2}\bigr)^{(1-\sigma)/2}
 =|c\tau+d|^{\sigma-1}.
\tag{4.9}
\]

**Proof.**  Formula (4.7) follows immediately from (3.8), since \(A\mapsto cA\) while \(y\) and \(|\eta(\tau)|\) are unchanged. For (4.8), the eigenvalues (1.2) transform as in the flat-torus modular covariance calculation: the raw metric at \(\gamma\tau\) has eigenvalues \(|c\tau+d|^2\) times those of the raw metric at \(\tau\) after relabelling lattice indices. Hence the metrics are isometric up to that constant conformal factor, and (4.9) is substitution into (4.7). ∎

### Corollary 4.4 (anomaly cocycle and vanishing criterion)

The factor \(a_\sigma(\gamma,\tau)=|c\tau+d|^{\sigma-1}\) satisfies
\[
a_\sigma(\gamma_1\gamma_2,\tau)
 =a_\sigma(\gamma_1,\gamma_2\tau)\,a_\sigma(\gamma_2,\tau),
\tag{4.10}
\]
and is a coboundary in positive functions:
\[
a_\sigma(\gamma,\tau)
 =\left(\frac{\operatorname{Im}(\gamma\tau)}
              {\operatorname{Im}(\tau)}\right)^{(1-\sigma)/2}.
\tag{4.11}
\]
It is identically \(1\) for every \(\gamma\) if and only if \(\sigma=1\). Thus:
- fixed-area modular invariance holds for all \(\sigma>0\);
- raw-metric modular invariance and constant-Weyl invariance hold only at \(\sigma=1\) (for a nonzero gauge partition);
- at \(\sigma=1\) the two-dimensional free Maxwell nonzero-mode partition is both conformally and modular trivial, \(Z^{\rm osc}_1=1\).

**Proof.**  (4.11) is just \(\operatorname{Im}(\gamma\tau)/\operatorname{Im}\tau=|c\tau+d|^{-2}\). Multiplying factors for \(\gamma_1,\gamma_2\) gives (4.10). If \(|c\tau+d|^{\sigma-1}=1\) for all \(\gamma\) and \(\tau\), choose \(S\) at \(\tau=i\) or \(c\neq0\); since \((c\tau+d)\) is nonconstant, the exponent must vanish, so \(\sigma=1\). ∎

### Remark 4.5 (trace/Weyl normalization)

Equation (4.7) is the exact partition-function transform. If one writes the effective action \(W_\sigma=-\log Z^{\rm osc}_\sigma\), then under \(g\mapsto e^\varepsilon g\),
\[
W_\sigma(e^\varepsilon g)-W_\sigma(g)
 =-\frac{1-\sigma}{2}\,\varepsilon ,
\tag{4.12}
\]
so the integrated trace of the quantum stress tensor is constant (in the flat translation-invariant sector) and proportional to \(1-\sigma\). This agrees with the classical scaling exponent (0.11) but is not identical to it because of the ghost/Jacobian factor in (3.7). The modular anomaly (4.4) is the conformal factor (4.9) of this Weyl law.

---

## 5. Stress tensor: nonlocal construction and sharp local no-go

### 5.1 Canonical nonlocal stress tensor and its trace

Assume \(0<\sigma<\infty\) and restrict to the trivial-flux, mean-zero \(F\) sector. On any smooth metric \(g\) on the torus define \(S_\sigma[A;g]\) by (0.1) using the Hodge Laplacian on 2-forms. Because \(F=dA\) is orthogonal to harmonic 2-forms, \((L_g)^{\sigma-1}\) is well-defined by spectral calculus.

Define the symmetric stress tensor distributionally by (2.7):
\[
T^{(\sigma)}_{\mu\nu}
 :=\frac{2}{\sqrt{|g|}}\frac{\delta S_\sigma[A;g]}{\delta g^{\mu\nu}}.
\tag{5.1}
\]
Then:
- \(T^{(\sigma)}_{\mu\nu}\) is symmetric (variation of a metric-dependent scalar with respect to symmetric \(g^{\mu\nu}\));
- it is gauge invariant, because \(S_\sigma[A;g]\) depends only on \(F=dA\);
- it is conserved, \(\nabla^\mu T^{(\sigma)}_{\mu\nu}=0\), modulo the fractional Maxwell equations, by diffeomorphism invariance;
- it is nonlocal for \(\sigma\ne1\), because the metric variation of \(L_g^{\sigma-1}\) contains the pseudodifferential operator \(L_g^{\sigma-1}\).

### Proposition 5.1 (constant-scaling trace identity)

For every smooth \(A\) in the truncated sector,
\[
S_\sigma[A;c\,g]=c^{-\sigma}S_\sigma[A;g],\qquad c>0,
\tag{5.2}
\]
and consequently
\[
\boxed{\ \int_{T^2} T^{(\sigma)\mu}{}_{\mu}\,\mathrm{dvol}_g
   =2\sigma\,S_\sigma[A;g]\ }.
\tag{5.3}
\]

**Proof.**  Let \(F=dA\). By (I5), under \(g\to cg\),
\[
(L_{cg})^{\sigma-1}=c^{1-\sigma}L_g^{\sigma-1},
\qquad
\langle F,F\rangle_{cg}=c^{-1}\langle F,F\rangle_g .
\]
Since \(S_\sigma=\frac12\langle F,L^{\sigma-1}F\rangle_{L^2}\), these two factors give \(c^{-1}c^{1-\sigma}=c^{-\sigma}\). For the trace, take \(c=e^\varepsilon\), so \(g^{μν}(e^\varepsilon g)=e^{-\varepsilon}g^{μν}\) and \(\delta g^{μν}=-\varepsilon g^{μν}\). From (2.7),
\[
\left.\frac{d}{d\varepsilon}\right|_0 S_\sigma[A;e^\varepsilon g]
 =-\frac{\varepsilon}{2}\int_{T^2} T^{(\sigma)\mu}{}_\mu\,\mathrm{dvol}_g .
\]
On the other hand (5.2) gives \(-\sigma S_\sigma[A;g]\). Equating and taking \(\varepsilon=1\) yields (5.3). ∎

### 5.2 Fourier form on the flat torus

On the flat torus \(g_{\tau,A}\), expand a real transverse configuration in orthonormal Fourier modes. By (3.1), for each nonzero momentum \(k\) the action is
\[
S_\sigma^{(k)}=\frac12\,\lambda_k^\sigma\,|a_k|^2,
\qquad
\lambda_k=\frac{4\pi^2}{A}\frac{|m\tau+n|^2}{y}\quad\text{(in the torus lattice).}
\tag{5.4}
\]
Combining with (5.3), the integrated trace acts diagonally on the transverse one-particle sector as
\[
\left(\int T^{(\sigma)\mu}{}_\mu\right)_k
 =\sigma\,\lambda_k^\sigma\,|a_k|^2.
\tag{5.5}
\]
Equivalently, the local Fourier symbol of the canonical fractional trace on transverse modes (in continuum notation) is
\[
\mathsf t_\sigma(k)=\sigma\,|k|^{2\sigma}.
\tag{5.6}
\]

### Theorem 5.3 (sharp no-go for a local gauge-invariant stress tensor)

Fix \(0<\sigma<\infty\). Suppose \(T^{\rm loc}_{\mu\nu}\) is a symmetric, gauge-invariant local tensor density on the flat two-torus that is a differential polynomial of finite order \(N\) in \(F\) (with constant coefficients), and whose bilinear (two-field) part is required to satisfy the metric Ward identity of the fractional Maxwell action, i.e. to reproduce the canonical trace (5.3) modulo local identically conserved improvements and terms vanishing on the free equations of motion. If \(\sigma\) is not an integer, no such tensor exists. In particular, for every \(0<\sigma<1\) there is no local gauge-invariant stress tensor for this fractional Maxwell theory.

**Proof.**  Restrict to the transverse one-particle sector at momentum \(k=(m,n)\). A local gauge-invariant scalar density quadratic in \(F\) and at most \(N\) derivatives has, after integration by parts on the closed torus (boundary terms vanish and total divergences integrate to zero), a Fourier symbol \(P(k)\) multiplying \(|\widehat A_T(k)|^2\). More precisely, each derivative contributes a factor of \(k\), each \(F=dA_T\) contributes one factor of \(k\), and covariance contracts pairs of indices; hence
\[
\int Q^{\rm loc}(k)
 =P(k)\,|\widehat A_T(k)|^2,
\tag{5.7}
\]
where \(P(k)\) is an even polynomial in \(k_1,k_2\), of degree at most \(2N+2\), whose lowest nonzero gauge-invariant term comes from \(F^2\) and has degree \(2\) (the symbol is proportional to \(|k|^2\)). (If one uses only the Lorentz-invariant scalar contractions, \(P(k)\) is a polynomial in \(|k|^2\) with nonnegative integer powers; allowing a general even polynomial in \(k_1,k_2\) only strengthens the argument.)

A local identically conserved improvement \(\partial^\rho B_{\rho\mu\nu}\) has zero integrated trace on a closed torus, and a local term proportional to the free equations of motion is also a finite-order local symbol; thus neither can change the conclusion below. Equality of the bilinear Ward identity would therefore require, for every nonzero torus momentum \(k\),
\[
P(k)=\sigma\,|k|^{2\sigma}.
\tag{5.8}
\]
Take momenta along a fixed lattice line, for instance \(k=(m,0)\), \(m\in\mathbb Z_{>0}\), for which \(|k|\propto m\). Then the left side of (5.8) is a polynomial in \(m\) with highest nonvanishing term of even integer degree \(2d\), while the right side is \(\mathrm{const}\cdot m^{2\sigma}\). If \(\sigma\notin\mathbb Z_{\ge0}\), then \(2\sigma\) is not an even integer. If the coefficient of \(m^{2d}\) is nonzero,
\[
\frac{P(m)}{m^{2\sigma}}\sim C\,m^{2d-2\sigma},
\]
which tends to \(0\) or \(\infty\) as \(m\to\infty\), contradicting equality. If \(P\equiv0\), the right side is nonzero for \(m\ne0\). Hence no such polynomial exists. ∎

### Remark 5.4 (sharpness and the local \(\sigma=1\) tensor)

At \(\sigma=1\), the canonical trace symbol is \(|k|^2\), which is exactly the local \(F^2\) symbol: \(T^{\rm loc}_{\mu\nu}\) of (0.13) satisfies
\[
g^{\mu\nu}T^{\rm loc}_{\mu\nu}
 =\frac{1}{2}F_{\alpha\beta}F^{\alpha\beta},
 \qquad
\int T^{\rm loc\,\mu}{}_\mu
 =2S_1 ,
\tag{5.9}
\]
in agreement with (5.3) at \(\sigma=1\). Thus the theorem is sharp: \(\sigma=1\) is the only positive integer point where the obstruction disappears and the local Maxwell stress tensor exists. At noninteger \(\sigma\), the canonical stress tensor (5.1) is a perfectly well-defined symmetric conserved nonlocal distribution, but its kernel contains \(L^{\sigma-1}\) and cannot be replaced by any finite-order local gauge-invariant tensor.

### Remark 5.5 (what "no local stress tensor" means)

The theorem does not deny that the metric variation (5.1) defines a nonlocal stress tensor; it denies a local replacement. It also does not rule out nonlocal improvements or changes of the curved-space completion of the fractional action. It is a statement about the natural spectral completion (0.1) on a flat torus, which is the only completion determined by the flat-space fractional Maxwell action without extra local counterterms.

---

## 6. Relation to archived results and novelty statement

**Archived/imported inputs (not re-proved as new):**

- The fractional Maxwell action \(S_\sigma=\frac14\int F(-Δ)^{\sigma-1}F\), its equivalence to the La Nave–Phillips fractional \(1\)-form action, the transverse propagator \(P_T|p|^{-2\sigma}\), the reflection-positivity threshold \(0<\sigma\le1\), and the Källén–Lehmann sign trichotomy are in `results/fractional_qft_string_findings/swarm_smy45encj_m7/`.
- The exact flat-torus determinant \(\det'L_{\tau,A}=A y|\eta(\tau)|^4\), its area normalization and untwisted modular covariance, and the Kronecker-limit derivation are in `results/fractional_qft_string_findings_ii/swarm_smy4zfn80_m5/` and in classical Kronecker limit theory.

**New statements proved here:**

1. Exact BRST/Faddeev–Popov reduction of the fractional Maxwell gauge field on a flat two-torus to the scalar zeta determinant, with the explicit power \((1-\sigma)/2\) and a proof that the gauge-fixing parameter cancels.
2. Exact fractional Maxwell torus partition \(Z^{\rm osc}_\sigma=(Ay|\eta|^4)^{(1-\sigma)/2}\) and the corresponding effective determinant \(\mathcal D_\sigma=(Ay|\eta|^4)^{\sigma-1}\) for all \(\sigma>0\).
3. Exact fixed-area modular invariance, raw-metric modular anomaly \(|c\tau+d|^{\sigma-1}\), constant-Weyl law \(c^{(1-\sigma)/2}\), their equivalence and cocycle identity; the sharp criterion \(\sigma=1\) for both raw modularity and Weyl invariance.
4. The distinction between the exact standard-measure partition and a \(\sigma\)-rescaled normalization \(Z_1^\sigma\): the factor \((\det'L)^{(1-\sigma)/2}\) is the scalar gauge/Jacobian determinant and is essential for the \(D=2\) torus anomaly.
5. The nonlocal canonical stress tensor from metric variation, its exact integrated trace \(2\sigma S_\sigma\), and the sharp finite-order local no-go theorem (Theorem 5.3), including sharpness at \(\sigma=1\).

No claim is made about interacting fractional gauge theory, non-Abelian fields, compact \(U(1)\) nonzero magnetic flux sectors, or alternate curved-space completions.

---

## 7. Deterministic verification

`verify.py` uses only `mpmath` (at fixed `mp.dps=28`) and `sympy`. It performs deterministic checks with fixed grids and quadrature subdivisions and prints one line per check; `verify_output.txt` ends in `ALL CHECKS PASSED`. The checks cover:

1. Dedekind eta \(S\) and \(T\) laws at three moduli.
2. Independent heat-kernel evaluation of the primed Laplacian determinant against \(4\pi^2 y^2|\eta|^4\) for rectangular and nonrectangular moduli, using the Poisson dual heat trace.
3. Area scaling of the determinant and an end-to-end computation of \(Z_{1/2}\) from the heat-kernel determinant.
4. Symbolic sympy verification of the Hodge projector rank \(1\), \(d^*d=\lambda\), and the BRST exponent \((1-\sigma(D-1))/2\); \(D=2\) gives \((1-\sigma)/2\) and at \(\sigma=1\) gives zero.
5. Numerical verification of the transverse projector \(P_T^2=P_T\), \(k\cdot P_T=0\), \(\operatorname{tr}P_T=1\), and \(L^\sigma P_T\cdot L^{-\sigma}P_T=P_T\) for several momenta and \(\sigma\).
6. Product of the three FP/BRST determinants equals \(L^{(1-\sigma)/2}\) for several \(\tau,\sigma\); \(\sigma=1\) yields \(Z=1\).
7. Fixed-area invariance under \(S,T\) and a general modular matrix for three \(\tau\) and four \(\sigma\) values.
8. Raw-metric anomaly ratios against \(|c\tau+d|^{\sigma-1}\) under \(S,T\), general \(\gamma\).
9. Constant-Weyl scaling ratios against \(c^{(1-\sigma)/2}\), and equality of the raw \(S\)-anomaly with the Weyl factor at \(c=|\tau|^{-2}\).
10. Positive \(1\)-cocycle identity for \(|c\tau+d|^{\sigma-1}\).
11. Modal scaling identity \(dS(cg)/d\log c|_1=-\sigma S\) and integrated trace \(=2\sigma S\).
12. Sharp no-go checks: \(\sigma=1/4,1/2,3/4\) are not even integers and the Fourier growth exponent of the canonical trace is \(2\sigma\in(0,2)\), while every local \(F\)-quadratic symbol starts at even integer exponent \(2\); at \(\sigma=1\) the canonical and local \(F^2\) symbols coincide.

---

## 8. Exact hypotheses and limitations

- **Space-time and topology:** flat Euclidean two-torus \(T^2\) with metric \(g_{\tau,A}\) as in (1.1), or its flat-space limit; \(A>0\), \(\tau\in\mathbb H\).
- **Gauge sector:** free Abelian gauge field, coupling normalized to \(1\), trivial flux sector; harmonic 2-form mode omitted (or mean-zero \(F\)); harmonic 1-form holonomies factored out as a constant.
- **Fractional operator:** spectral power of the nonnegative Hodge Laplacian on 2-forms, equivalently scalar Laplacian on nonzero modes; the range of principal application is \(0<\sigma<1\), while formulas are stated where defined for \(\sigma>0\).
- **Measure:** standard \(L^2\) path integral measure on \(A\) and gauge parameter; Lorenz/BRST gauge fixing. Different \(\sigma\)-dependent measure normalizations change the overall scalar determinant factor, as explained in Remark 3.4.
- **Stress no-go:** local tensors that are symmetric, gauge-invariant, finite-order differential polynomials in \(F\), and whose bilinear part reproduces the canonical metric Ward identity modulo local conserved improvements and local on-shell terms. Nonlocal metric variations are allowed and constructed in (5.1).
- **Imported facts:** Hodge decomposition, zeta determinants, Kronecker second limit formula, Abelian FP/BRST, constant conformal scaling of the Hodge Laplacian, and the distributional stress-tensor definition. All are identified in §2 and `sources.md`.

Within these hypotheses, every statement in §§0--5 is proved above and the numerical identities of §7 are reproducible by `verify.py`.
