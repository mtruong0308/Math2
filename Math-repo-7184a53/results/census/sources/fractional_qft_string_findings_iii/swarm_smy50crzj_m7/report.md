# Fractional Dirac operator on the flat torus and plane: exact determinants, nonlocal stress tensor, no-go for locality, and trace anomaly

**Swarm `smy50crzj`, member `m7`, direction `d7` (target N4).**

**Status.** This file contains a complete proof package for one fixed class of fractional Dirac operators. All new theorems below are proved; the classical facts used are explicitly identified in §2 and `sources.md`. Deterministic verification is in `verify.py`; its saved output is `verify_output.txt` and ends in `ALL CHECKS PASSED`.

The operator is the one already introduced in the archived report `results/fractional_qft_string_findings/swarm_smy45encj_m2` (there denoted \(H_s=\operatorname{sgn}(D)|D|^s+\mu\beta\)); we do not re-prove its Fock quantization or its microcausality no-go. Here we prove new results about its **torus determinant, canonical/nonlocal stress tensors, sharp locality no-go, and trace anomaly**, which the archived report explicitly left open.

---

## 0. Summary of new results

Let \(\rho^1,\rho^2,\beta\) be the \(2\times2\) Euclidean Dirac matrices of §1, \(D=-i\rho^j\partial_j\), and for \(0<s\le1\)
\[
A_\mu(p)=|p|^{s-1}\,\rho\!\cdot p+\mu\beta ,\qquad p\in\mathbb R^2\setminus\{0\}.
\]
Then \(A_\mu^2=(|p|^{2s}+\mu^2)\mathbf 1\) and, in position space, \(A_\mu^2=(-\Delta)^s+\mu^2\) (already in the archived m2 model; restated for completeness).

1. **Torus determinants.** On the flat torus \(T_\tau=\mathbb C/(\mathbb Z+\tau\mathbb Z)\) with spin structure \(v=(a,b)\in\{0,\tfrac12\}^2\):
   - for every \(0<s<1\) and \(\mu=0\), the twisted fractional Dirac determinant is
     \[
     |\det_\zeta A_{0,v}|=|\vartheta_{\phi(v)}(0|\tau)/\eta(\tau)|^{2s},
     \]
     while the periodic primed determinant is
     \[
     |\det'_\zeta A_{0,0}|=\bigl(\tau_2^2|\eta(\tau)|^4\bigr)^s,
     \]
     with the explicit characteristics \(\phi(v)\) in (3.7); the corresponding zeta values are \(\zeta_{A_0^2}(0)=0\) (twisted) and \(-2\) (periodic primed). Under \(\gamma\in\mathrm{SL}_2(\mathbb Z)\), twisted determinants are modular invariant up to the permutation of spin structures, while the periodic primed determinant acquires the exact modular factor \(|c\tau+d|^{-2s}\).
   - for the fixed fractional order \(s=\tfrac12\) and \(\mu>0\) (\(q=\mu^2\)), the scalar \(H_{v,q}=|D_v|+q\) has the exact Ewald determinant (3.15) and
     \[
     \zeta_{H_{v,q}}(0)=\frac{\tau_2q^2}{4\pi},\qquad
     \zeta_{A_\mu^2}(0)=\frac{\tau_2q^2}{2\pi},
     \]
     independent of the spin structure \(v\).
2. **Stress tensor and sharp locality no-go.** For the quadratic flat-space action of \(A_\mu\) and \(0<s<1\):
   - the translation Ward identity is written in momentum space with kernel \(B_\nu\) of (4.1);
   - we construct the explicit canonical kernel \(T^{\rm can}_{\mu\nu}\) (4.4) satisfying \(k^\mu T^{\rm can}_{\mu\nu}=B_\nu\); it is nonlocal and its antisymmetric part is (4.5);
   - we construct a symmetric conserved nonlocal solution \(T^{\rm nl}_{\mu\nu}\) (4.6) with trace (4.7);
   - **no local bilinear stress tensor** (finite differential polynomial kernel) satisfies the same Ward identity for any noninteger \(0<s<1\) (Theorem 4.1). The proof reduces at \(Q=(q,0),P=(p,0)\) to the non-polynomial expression \(p q^s-q p^s\). Thus locality is not an improvement ambiguity: no local improvement can remove it.
3. **Constant-Weyl (integrated trace) anomaly.** Let \(g_\omega=e^{2\omega}g\) on the flat torus and
   \[
   \mathcal F(g;\mu)=-\frac12\log\det_\zeta A_g^2 .
   \]
   For \(s=\tfrac12\), \(q=\mu^2\),
   \[
   \left.\frac{d}{d\omega}\mathcal F(g_\omega;\mu)\right|_0
   =\zeta_{H_q}(0)-q\,\operatorname{FP}_{w=1}\zeta_{H_q}(w),
   \]
   with \(\operatorname{FP}_{w=1}\) the finite part of the Laurent expansion at \(w=1\). The finite part is given explicitly by the Ewald integrals (5.11). At \(\mu=0\) this gives \(0\) for all twisted spin structures and \(-2s\) for the periodic primed sector. The same number governs the modular anomaly of the massless determinant: \(\mathcal F(\gamma\tau)=\mathcal F(\tau)+2s\log|c\tau+d|\) in the periodic sector.

All numerical evaluations in `verify.py` pass; see §6.

---

## 1. Definitions, matrices and spectral identity

### 1.1 The flat torus and its spin structures

Let \(\tau=\tau_1+i\tau_2\in\mathbb H\) (\(\tau_2>0\)) and
\[
T_\tau=\mathbb C/(\mathbb Z+\tau\mathbb Z)
\]
with the flat metric \(ds^2=|dz|^2\), of area \(\tau_2\). Writing \(z=u+\tau v\), \(u,v\in\mathbb R\), the metric in \((u,v)\) coordinates is
\[
G=\begin{pmatrix}1&\tau_1\\ \tau_1&|\tau|^2\end{pmatrix},\qquad \det G=\tau_2^2,\qquad
G^{-1}=\frac1{\tau_2^2}\begin{pmatrix}|\tau|^2&-\tau_1\\-\tau_1&1\end{pmatrix}.
\]
For \(v=(a,b)\in\mathbb R^2\), let \(\mathcal H_v\) be the space of smooth functions with
\[
f(z+1)=e^{2\pi i a}f(z),\qquad f(z+\tau)=e^{2\pi i b}f(z).
\]
For \((m,n)\in\mathbb Z^2\), the mode \(e^{2\pi i((m+a)u+(n+b)v)}\) lies in \(\mathcal H_v\) and is an eigenfunction of the nonnegative Laplacian \(-\Delta_v\) with eigenvalue
\[
\lambda_{m,n}^{(v)}=\frac{4\pi^2}{\tau_2^2}\,\bigl|(m+a)\tau+(n+b)\bigr|^2 .
\tag{1.1}
\]
We use the three nontrivial half-characteristics \(v\in\{(\tfrac12,0),(0,\tfrac12),(\tfrac12,\tfrac12)\}\) and the periodic one \(v=(0,0)\). For the periodic case the zero mode \((m,n)=(0,0)\) is removed when writing primed determinants; for every nontrivial half-characteristic all eigenvalues are strictly positive.

### 1.2 Fractional Dirac matrices

Set
\[
\rho^1=\begin{pmatrix}0&1\\1&0\end{pmatrix}=\sigma_1,\qquad
\rho^2=\begin{pmatrix}0&-i\\ i&0\end{pmatrix}=\sigma_2,\qquad
\beta=\begin{pmatrix}1&0\\ 0&-1\end{pmatrix}=\sigma_3 .
\]
They are Hermitian and satisfy
\[
\{\rho^j,\rho^k\}=2\delta^{jk}\mathbf 1,\qquad
\{\rho^j,\beta\}=0,\qquad \beta^2=\mathbf 1 .
\tag{1.2}
\]
Let \(D=-i\rho^j\partial_j\). In momentum space \(\widehat D(p)=\rho\cdot p\), so
\[
\widehat D(p)^2=|p|^2\mathbf 1,\qquad \widehat D(p)\beta=-\beta\widehat D(p).
\tag{1.3}
\]
On the torus \(D_v\) is defined on two-component spinors with the spin structure \(v\); its eigenvalues on mode \((m,n)\) are \(\pm k_{m,n}^{(v)}\) with
\[
k_{m,n}^{(v)}:=\sqrt{\lambda_{m,n}^{(v)}}=2\pi\,\frac{|(m+a)\tau+(n+b)|}{\tau_2}.
\tag{1.4}
\]
For \(p\ne0\) define the scalar \(g(p^2):=(p^2)^{(s-1)/2}=|p|^{s-1}\). The fractional Dirac operator is
\[
A_\mu:=\operatorname{sgn}(D)|D|^s+\mu\beta,\qquad
\widehat A_\mu(p)=g(p^2)\,\rho\!\cdot p+\mu\beta ,
\tag{1.5}
\]
with the convention \(A_\mu(0)=\mu\beta\) at the zero mode. This is exactly the operator of the archived report m2, here in two Euclidean dimensions.

**Lemma 1.1 (spectral identity).** For every \(0<s\le1\), \(\mu\ge0\) and \(p\ne0\),
\[
\widehat A_\mu(p)^2=\bigl(|p|^{2s}+\mu^2\bigr)\mathbf 1 .
\tag{1.6}
\]
Consequently, in position space,
\[
A_\mu^2=(-\Delta)^s+\mu^2\qquad\text{on two-component spinors}.
\tag{1.7}
\]
On the torus with spin structure \(v\), the spectrum of \(A_\mu\) is
\[
\pm\sqrt{\bigl(k_{m,n}^{(v)}\bigr)^{2s}+\mu^2},\qquad (m,n)\in\mathbb Z^2,
\tag{1.8}
\]
each with the corresponding two-component spinor multiplicity one per sign.

**Proof.** Since \(\rho\cdot p\) and \(\beta\) anticommute by (1.2) and \((\rho\cdot p)^2=|p|^2\mathbf 1\), the cross term in the square vanishes:
\[
(g\rho\cdot p+\mu\beta)^2=g^2|p|^2\mathbf1+\mu^2\mathbf1=|p|^{2s}\mathbf1+\mu^2\mathbf1 .
\]
Functional calculus of \(D^2=-\Delta\mathbf1\) gives (1.7). Since \(\rho\cdot p\) is a traceless \(2\times2\) Hermitian matrix with eigenvalues \(\pm|p|\), (1.8) follows. ∎

For \(s=\tfrac12\) we write
\[
H_{v,q}:=(-\Delta_v)^{1/2}+q=|D_v|+q,\qquad q:=\mu^2\ge0.
\tag{1.9}
\]
Then \(A_\mu^2=H_{v,q}\mathbf1\) on spinors. Notice the mass parameter convention: \(A_\mu\) contains \(\mu\beta\), so \(q=\mu^2\) is the spectral mass squared of \(A_\mu^2\).

---

## 2. Imported classical and archived facts

The following facts are classical or are imported from archived reports; they are not re-proved as new results. Exact references are in `sources.md`.

1. **Archived m2 model.** The operator \(D=\rho\cdot p\), \(\operatorname{sgn}(D)|D|^s+\mu\beta\), the identity \(A_\mu^2=(-\Delta)^s+\mu^2\), its CAR quantization and its microcausality failure are in `swarm_smy45encj_m2`. We use only the algebraic identity (1.7) and the explicit definition (1.5); no archived no-go theorem is re-proved.
2. **Zeta determinants.** For a positive elliptic operator with discrete spectrum, \(\zeta_A(z)=\sum\lambda_n^{-z}\), \(\det_\zeta A=\exp(-\zeta_A'(0))\), and \(\zeta_{A^s}(z)=\zeta_A(sz)\).
3. **Flat-torus scalar determinants (archived).** For the periodic scalar Laplacian on \(T_\tau\),
   \[
   \det{}'_\zeta(-\Delta_{0,0})=\tau_2^2|\eta(\tau)|^4,
   \qquad \zeta_{-\Delta_{0,0}}(0)=-1,
   \tag{2.1}
   \]
   and for the raw metric of area \(4\pi^2\tau_2\) used in the second archived report this is equivalent to its formula \(4\pi^2\tau_2^2|\eta|^4\); see `swarm_smy4zfn80_m5` and `swarm_smy45encj_m4`. Also \(E_v(\tau,0)=0\) for \(v\notin\mathbb Z^2\) (twisted sectors), and \(E(\tau,0)=-1\) for \(v=0\).
4. **Dedekind eta and Jacobi theta functions.** We use
   \[
   \eta(\tau)=e^{\pi i\tau/12}\prod_{n\ge1}(1-e^{2\pi i n\tau}),\qquad
   \vartheta\!\begin{bmatrix}a\\b\end{bmatrix}(z|\tau)
   =\sum_{n\in\mathbb Z}e^{\pi i(n+a)^2\tau+2\pi i(n+a)(z+b)}.
   \tag{2.2}
   \]
   The S and T laws are \(\eta(-1/\tau)=(-i\tau)^{1/2}\eta(\tau)\), \(\eta(\tau+1)=e^{\pi i/12}\eta(\tau)\); theta characteristics permute under SL\(_2(\mathbb Z)\) with weight \((c\tau+d)^{1/2}\). The three even theta constants are \(\vartheta[0;0]=\vartheta_3\), \(\vartheta[1/2;0]=\vartheta_2\), \(\vartheta[0;1/2]=\vartheta_4\).
5. **Kronecker limit formula for shifted Epstein zeta.** For the shifted Epstein series
   \[
   E_v(\tau,w)=\sum_{m,n\in\mathbb Z}\frac{\tau_2^w}{|(m+a)\tau+(n+b)|^{2w}},
   \tag{2.3}
   \]
   and the three half-characteristics \(v\), the classical Kronecker limit formula gives
   \[
   E_v(\tau,0)=0,\qquad
   E_v'(\tau,0)=-2\log\left|\frac{\vartheta_{\phi(v)}(0|\tau)}{\eta(\tau)}\right|,
   \tag{2.4}
   \]
   with the explicit map \(\phi\) in (3.7). This is the standard Kronecker limit formula for a rank-2 Epstein zeta with rational shift (see `sources.md`); we also give the Ewald integral representation (3.3), which is checked numerically in §6. Equation (2.4) can be derived from the Kronecker second limit formula and the Jacobi triple product; it is stated as an imported classical formula, not as a new theorem.
6. **Gaussian and Cauchy Poisson summation.** For a positive quadratic form, the Gaussian Poisson formula (used in archived m5) is imported. For an integral in \(\mathbb R^2\),
   \[
   \int_{\mathbb R^2}e^{-A|x|}e^{-2\pi i\,\xi\cdot x}\,d^2x
   =\frac{2\pi A}{(A^2+4\pi^2|\xi|^2)^{3/2}} .
   \tag{2.5}
   \]
   This is a direct calculus/Fourier-transform identity.
7. **Noether variation and zeta regularization.** For a translation-invariant quadratic action, the Ward identity is obtained by varying the field under an \(x\)-dependent translation; the resulting kernel is computed explicitly in §4. Zeta regularized effective actions are varied by differentiating the meromorphic spectral zeta function at \(z=0\); the finite-part calculation in §5 is justified by analytic continuation (via the Ewald representation for \(s=1/2\)).
8. **Fourier transform convention.** In §4 we use
   \(\psi(x)=\int_{\mathbb R^2}\frac{dp}{(2\pi)^2}e^{ip\cdot x}\psi(p)\).

---

## 3. Exact torus determinants

### 3.1 The shifted scalar determinant via Ewald and Kronecker

Let \(v=(a,b)\in\{0,\tfrac12\}^2\), \(v\ne(0,0)\). For \(\operatorname{Re} z>1\) set
\[
K_v(t):=\sum_{m,n\in\mathbb Z}e^{-t|(m+a)\tau+(n+b)|^2}\,\qquad(t>0),
\]
so that the Mellin representation of (2.3) is
\[
E_v(\tau,z)=\frac{\tau_2^z}{\Gamma(z)}\int_0^\infty t^{z-1}K_v(t)\,dt .
\tag{3.1}
\]
Gaussian Poisson summation in the two real lattice directions gives
\[
K_v(t)=\frac{\pi}{t\tau_2}\sum_{k,l\in\mathbb Z}
 e^{2\pi i(ka+lb)}
 \exp\!\left(-\frac{\pi^2}{t\tau_2^2}|k-l\tau|^2\right).
\tag{3.2}
\]
Because \(v\ne(0,0)\), the original sum \(K_v(t)\) decays exponentially as \(t\to\infty\). Splitting the Mellin integral at \(t=1\), subtracting the \((k,l)=(0,0)\) term on \((0,1]\), and using (3.2) gives the analytic continuation
\[
E_v(\tau,z)=\frac{\tau_2^z}{\Gamma(z)}\left[
  \int_0^1 t^{z-1}\left(K_v(t)-\frac{\pi}{t\tau_2}\right)dt
 +\int_1^\infty t^{z-1}K_v(t)\,dt
 +\frac{\pi}{\tau_2(z-1)}
 \right].
\tag{3.3}
\]
Indeed, the bracket is analytic at \(z=0\) (the integral near \(t=0\) is \(O(t)\) after subtraction, and the last term is finite at \(0\)), so \(E_v(\tau,0)=0\) and
\[
E_v'(\tau,0)=\int_0^1 \frac{K_v(t)-\pi/(t\tau_2)}{t}\,dt
 +\int_1^\infty\frac{K_v(t)}{t}\,dt-\frac{\pi}{\tau_2}.
\tag{3.4}
\]
Equation (2.4) identifies this number with \(-2\log|\vartheta_{\phi(v)}(0|\tau)/\eta(\tau)|\).

For the torus Laplacian, (1.1) gives
\[
\zeta_{-\Delta_v}(z)
 =\sum_{m,n}\left(\frac{4\pi^2}{\tau_2^2}|(m+a)\tau+(n+b)|^2\right)^{-z}
 =\left(\frac{\tau_2}{4\pi^2}\right)^z E_v(\tau,z).
\tag{3.5}
\]
Since \(E_v(\tau,0)=0\),
\[
\log\det{}_\zeta(-\Delta_v)=-E_v'(\tau,0)
 =2\log\left|\frac{\vartheta_{\phi(v)}(0|\tau)}{\eta(\tau)}\right|,
\tag{3.6}
\]
i.e.
\[
\boxed{\ \det{}_\zeta(-\Delta_v)=\left|\frac{\vartheta_{\phi(v)}(0|\tau)}{\eta(\tau)}\right|^2\ }
\tag{3.7a}
\]
with
\[
\phi\!\left(\tfrac12,0\right)=\left[0;\tfrac12\right]=\vartheta_4,\qquad
\phi\!\left(0,\tfrac12\right)=\left[\tfrac12;0\right]=\vartheta_2,\qquad
\phi\!\left(\tfrac12,\tfrac12\right)=[0;0]=\vartheta_3 .
\tag{3.7}
\]
The map is a consequence of the theta-product form of the Kronecker limit formula; it is explicitly checked at two generic moduli in `verify.py`.

For the periodic spin structure, the archived formula (2.1) gives, in the metric \(ds^2=|dz|^2\) of area \(\tau_2\),
\[
\det{}'_\zeta(-\Delta_{0,0})=\tau_2^2|\eta(\tau)|^4,\qquad
\zeta_{-\Delta_{0,0}}(0)=-1.
\tag{3.8}
\]
(Equivalently, \(E(\tau,0)=-1\) and \(E'(\tau,0)=-\log(4\pi^2\tau_2|\eta(\tau)|^4)\).)

### 3.2 Massless fractional Dirac determinant and modular covariance

**Theorem 3.1 (massless torus determinant, \(0<s<1\)).** Let \(A_{0,v}=\operatorname{sgn}(D_v)|D_v|^s\). Then:

(i) For every nontrivial half-characteristic \(v\ne(0,0)\),
\[
\zeta_{A_{0,v}^2}(z)=2\,\zeta_{-\Delta_v}(sz),\qquad
\zeta_{A_{0,v}^2}(0)=0,
\tag{3.9}
\]
and
\[
\boxed{\ |\det{}_\zeta A_{0,v}|^2
 =\det{}_\zeta(A_{0,v}^2)
 =\bigl(\det{}_\zeta(-\Delta_v)\bigr)^{2s}
 =\left|\frac{\vartheta_{\phi(v)}(0|\tau)}{\eta(\tau)}\right|^{4s}\ }
\tag{3.10}
\]
so that \(|\det_\zeta A_{0,v}|=|\vartheta_{\phi(v)}/\eta|^{2s}\).

(ii) For the periodic spin structure, after removing the two-dimensional kernel of \(D_0\),
\[
\zeta_{A_{0,0}^2}^{\rm primed}(0)=-2,\qquad
\boxed{\ |\det{}'_\zeta A_{0,0}|
 =\bigl(\det{}'_\zeta(-\Delta_{0,0})\bigr)^s
 =\tau_2^{2s}|\eta(\tau)|^{4s}\ }.
\tag{3.11}
\]

(iii) Under \(\gamma=\begin{pmatrix}a_\gamma&b_\gamma\\ c_\gamma&d_\gamma\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z)\), with the affine permutation of spin structures \(v'=(a,b)\gamma^{-1}\pmod{\mathbb Z^2}\) from archived m5 (§5.2), the twisted determinants are modular invariant:
\[
|\det{}_\zeta A_{0,v'}(\gamma\tau)|=|\det{}_\zeta A_{0,v}(\tau)|,
\tag{3.12}
\]
and the periodic primed determinant transforms with the exact modular factor
\[
\boxed{\ |\det{}'_\zeta A_{0,0}(\gamma\tau)|
 =|c_\gamma\tau+d_\gamma|^{-2s}\,|\det{}'_\zeta A_{0,0}(\tau)|\ }.
\tag{3.13}
\]
Thus the massless modular anomaly in the periodic sector is the factor \(|c\tau+d|^{-2s}\); in the twisted sectors it is absent, in agreement with the archived twisted-sector theorem.

**Proof.** \(A_{0,v}^2=|D_v|^{2s}\mathbf1=(-\Delta_v)^s\mathbf1\) on two spinor components; (3.9) is immediate from the definition of the spectral zeta function, and (3.10)–(3.11) follow from \(\log\det A^2=-\zeta'_{A^2}(0)=-2s\zeta'_{-\Delta}(0)\). Equation (3.8) gives (3.11). For (3.12)–(3.13), use the eta transformation \(|c\tau+d|^{-2}\tau_2'=\tau_2\), \(|c\tau+d|^{1/2}|\eta(\gamma\tau)|=|\eta(\tau)|\) (equivalently \(|c\tau+d|^{-1/2}|\eta(\gamma\tau)|^{-1}=|\eta(\tau)|^{-1}\)) and the theta transformation laws: the ratios \(|\vartheta_{\phi(v)}/\eta|^2\) permute among the three even characteristics, while \(\tau_2^2|\eta|^4\) transforms as given. ∎

Using (2.2) and the standard theta modular laws, one may write the transformations explicitly: under \(S:\tau\mapsto-1/\tau\), \(\alpha' =(-b,a)\), and under \(T:\tau\mapsto\tau+1\), \(\alpha'=(a,b-a)\). The three even theta ratios permute; the multiset is invariant. This is checked numerically in §6.

**Remark 3.1 (massless Weyl anomaly from (3.13)).** Under a constant Weyl scaling \(g\mapsto e^{2\omega}g\), \(\tau_2\mapsto e^{2\omega}\tau_2\) at fixed modulus, so (3.11) scales by \(e^{2s\omega}\) and the periodic primed determinant shifts by \(+2s\omega\) in \(\log\) (i.e. \(|\det'|\) scales by \(e^{2s\omega}\)). The twisted determinants are scale invariant because \(\zeta_{-\Delta_v}(0)=0\). This is the classical/zero-mode part of the anomaly computed in §5.

### 3.3 Massive \(s=\tfrac12\) determinant: exact Ewald formula

**Theorem 3.2 (massive determinant at \(s=\tfrac12\)).** Let \(s=\tfrac12\), \(q=\mu^2>0\), \(v=(a,b)\in\{0,\tfrac12\}^2\) any of the four spin structures, and
\[
H_{v,q}=|D_v|+q .
\]
Let \(k_{m,n}^{(v)}\) be as in (1.4), \(K_v(t)=\sum_{m,n}e^{-t k_{m,n}^{(v)}}\) (so for the periodic case the zero mode contributes the constant term \(1\)), and set
\[
a_0:=\frac{\tau_2}{2\pi},\qquad
I_v(q):=\int_0^1\frac{e^{-qt}}{t}\left(K_v(t)-\frac{a_0}{t^2}\right)dt
 +\int_1^\infty\frac{e^{-qt}}{t}K_v(t)\,dt,
\tag{3.14}
\]
\[
c_0(q):=\sum_{\substack{k=0\\ k\ne2}}^\infty\frac{(-q)^k}{k!\,(k-2)} .
\tag{3.15}
\]
Then the series and integrals converge absolutely (the first integrand is bounded at \(t=0\) since \(K_v(t)-a_0t^{-2}=O(t)\)), and
\[
\zeta_{H_{v,q}}(0)=\frac{\tau_2q^2}{4\pi},
\tag{3.16}
\]
\[
\boxed{\ \log\det{}_\zeta H_{v,q}
 = -I_v(q)-a_0\left(c_0(q)+\frac{\gamma_{\!E}\,q^2}{2}\right)\ },
\tag{3.17}
\]
where \(\gamma_{\!E}\) is Euler's constant. Consequently, since \(A_\mu^2=H_{v,q}\mathbf 1_2\),
\[
\zeta_{A_\mu^2}(0)=\frac{\tau_2q^2}{2\pi},\qquad
\log|\det{}_\zeta A_\mu|=\log\det{}_\zeta H_{v,q}.
\tag{3.18}
\]
For \(q\to0\) in a twisted sector, (3.17) reduces to \(\log\det_\zeta H_{v,0}=\log|\vartheta_{\phi(v)}/\eta|\), i.e. to one half of (3.10) at \(s=\tfrac12\).

**Proof.** We need the Cauchy (order-one) heat kernel of \(|D_v|\). Its Fourier transform (2.5) with \(A=2\pi t/\tau_2\), summed by Poisson over the dual lattice of \(\mathbb Z+\tau\mathbb Z\), gives
\[
K_v(t)=\frac{t\tau_2}{2\pi}\sum_{p,q\in\mathbb Z}
 \frac{e^{2\pi i(pa+qb)}}{\bigl(t^2+|p+q\tau|^2\bigr)^{3/2}} .
\tag{3.19}
\]
(For the half-characteristics \(b\equiv -b\pmod1\), so the sign in the dual phase is immaterial.) The \((p,q)=(0,0)\) term is \(a_0t^{-2}\); all other terms contribute \(O(t)\) as \(t\to0\), uniformly after summation because \(\sum_{(p,q)\ne(0,0)}|p+q\tau|^{-3}<\infty\) in two dimensions. For \(\operatorname{Re}z>2\), the Mellin representation is absolutely convergent:
\[
\zeta_{H_{v,q}}(z)=\frac{1}{\Gamma(z)}\int_0^\infty t^{z-1}e^{-qt}K_v(t)\,dt .
\tag{3.20}
\]
Write \(K_v=a_0t^{-2}+(K_v-a_0t^{-2})\) and split at \(t=1\). With
\[
I(z)=\int_0^1 t^{z-1}e^{-qt}\bigl(K_v(t)-a_0t^{-2}\bigr)dt
 +\int_1^\infty t^{z-1}e^{-qt}K_v(t)\,dt ,
\quad
J(z)=\int_0^1 t^{z-3}e^{-qt}dt,
\]
we have the analytic continuation
\[
\zeta_{H_{v,q}}(z)=\frac{I(z)+a_0J(z)}{\Gamma(z)}.
\tag{3.21}
\]
Expand \(e^{-qt}=\sum_{k\ge0}(-q)^k t^k/k!\) in \(J\):
\[
J(z)=\sum_{k=0}^\infty \frac{(-q)^k}{k!}\frac{1}{z-2+k}
 =\frac{q^2}{2z}+c_0(q)+O(z)\qquad(z\to0),
\tag{3.22}
\]
and \(1/\Gamma(z)=z+\gamma_{\!E}z^2+O(z^3)\). Also \(I(z)\) is analytic at \(z=0\). Therefore
\[
\zeta_{H_{v,q}}(0)=a_0\frac{q^2}{2},\qquad
\zeta_{H_{v,q}}'(0)=I(0)+a_0\left(c_0(q)+\frac{\gamma_{\!E}q^2}{2}\right).
\tag{3.23}
\]
Since \(I(0)=I_v(q)\) and \(\log\det_\zeta H=-\zeta'_{H}(0)\), (3.17) follows. Finally \(A_\mu^2=H_{v,q}\mathbf1_2\) gives (3.18). ∎

**Remark 3.2 (zero mode and primed determinant).** In the periodic spin structure and \(q>0\), the zero mode contributes \(q\) to \(H_{v,q}\), and (3.16)–(3.17) include it (the \(t\to\infty\) region converges because \(e^{-qt}\to0\)). At \(q=0\) the zero mode is removed and the primed determinant is (3.11); the \(q\to0^+\) limit of the unprimed formula is not the primed determinant because of the zero mode, exactly as in the scalar case.

---

## 4. Canonical and nonlocal stress tensors; sharp no-go for locality

We now work on flat \(\mathbb R^2\) with the quadratic action
\[
S[\psi]=\int_{\mathbb R^2} d^2x\;\psi^\dagger(x)A_\mu(-i\partial)\psi(x),\qquad
A_\mu(p)=g(p^2)\rho\!\cdot p+\mu\beta ,
\tag{4.1}
\]
where \(g(p^2)=|p|^{s-1}\), \(0<s<1\). The spinor \(\psi\) is complex (or Grassmann; the bilinear identities are identical).

### 4.1 Translation Ward identity

Vary \(\psi(x)\to\psi(x)+\delta\psi(x)\) with \(\delta\psi(x)=a^\nu(x)\partial_\nu\psi(x)\), and use the Fourier convention of §2. A direct Fourier calculation gives
\[
\delta S=\int\frac{d^2k}{(2\pi)^2}\,a^\nu(-k)
 \int\frac{d^2Q}{(2\pi)^2}\,
 \psi^\dagger(Q)\,B_\nu(Q,Q-k)\,\psi(Q-k),
\tag{4.2}
\]
where, with \(P=Q-k\),
\[
\boxed{\ B_\nu(Q,P)=i\bigl[P_\nu A(Q)-Q_\nu A(P)\bigr]\ }.
\tag{4.3}
\]
Indeed, \(\widehat{\delta\psi}(p)=i\int\frac{dq}{(2\pi)^2}a(p-q)q_\nu\psi(q)\); inserting into \(S\) and collecting the coefficient of \(a^\nu(-k)\) gives (4.3). For a constant translation \(k=0\), \(B_\nu(Q,Q)=0\), as required by translation invariance. The tensor \(T_{\mu\nu}\) is a stress tensor satisfying the translation Ward identity if its bilinear kernel obeys
\[
k^\mu T_{\mu\nu}(Q,P)=B_\nu(Q,P),\qquad k=Q-P,\qquad Q\ne P .
\tag{4.4}
\]

### 4.2 The canonical nonlocal kernel

For \(Q,P\in\mathbb R^2\) with \(Q^2\ne P^2\) define
\[
g_Q:=g(Q^2),\quad g_P:=g(P^2),\quad
\Delta_g(Q,P):=\frac{g_Q-g_P}{Q^2-P^2},\quad
S:=Q+P,\quad k:=Q-P .
\tag{4.5}
\]
Define the matrix vector
\[
D^\mu(Q,P):=\frac12(g_Q+g_P)\rho^\mu+\frac12\Delta_g(Q,P)\,S^\mu\,(\rho\!\cdot S),
\qquad \rho^\mu:=\rho_\mu\ (\mu=1,2).
\tag{4.6}
\]
Using \(\rho\!\cdot S\) and the identity
\(\frac12(g_Q+g_P)k+\frac12(g_Q-g_P)S=g_QQ-g_PP\), together with \(k\!\cdot S=Q^2-P^2\), gives
\[
k_\mu D^\mu(Q,P)=A(Q)-A(P).
\tag{4.7}
\]
The canonical kernel is
\[
\boxed{\ T^{\rm can}_{\mu\nu}(Q,P)
 =i\left[\frac12 S_\nu D_\mu(Q,P)
 -\frac12\delta_{\mu\nu}\bigl(A(Q)+A(P)\bigr)\right]\ }.
\tag{4.8}
\]
Then
\[
k^\mu T^{\rm can}_{\mu\nu}
 =i\left[\frac12(k\!\cdot\!D)S_\nu-\frac12 k_\nu(A(Q)+A(P))\right]
 =i\bigl[P_\nu A(Q)-Q_\nu A(P)\bigr]=B_\nu ,
\tag{4.9}
\]
using \(\frac12S_\nu(A(Q)-A(P))-\frac12k_\nu(A(Q)+A(P))=P_\nu A(Q)-Q_\nu A(P)\). Thus (4.8) satisfies the exact Ward identity (4.4). It is **nonlocal** because \(g_Q= (Q^2)^{(s-1)/2}\) and \(\Delta_g\) are non-polynomial functions of the momenta.

The antisymmetric part is, using the definition of \(D^\mu\),
\[
T^{\rm can}_{\mu\nu}-T^{\rm can}_{\nu\mu}
 =\frac{i}{4}(g_Q+g_P)\bigl[S_\nu\rho_\mu-S_\mu\rho_\nu\bigr],
\tag{4.10}
\]
which is generically nonzero (already at \(\mu=0\), and also for \(s=1\) if \(\mu\ne0\)); the canonical Noether tensor is not symmetric. Its trace (summing \(\mu=\nu\) in two dimensions) is
\[
T^{{\rm can}\,\mu}{}_{\mu}
 =i\left\{\frac14\bigl[(g_Q+g_P)+\Delta_g S^2\bigr]\,\rho\!\cdot S
 -\bigl(g_Q\,\rho\!\cdot Q+g_P\,\rho\!\cdot P+2\mu\beta\bigr)\right\}.
\tag{4.11}
\]

### 4.3 A symmetric conserved nonlocal tensor

For any matrix-valued \(B_\nu(Q,P)\) and \(k^2:=k\cdot k\ne0\), define
\[
\boxed{\ T^{\rm nl}_{\mu\nu}(Q,P)
 :=\frac{k_\mu B_\nu+k_\nu B_\mu}{k^2}
 -\frac{k_\mu k_\nu\,(k\!\cdot\! B)}{(k^2)^2}\ }.
\tag{4.12}
\]
This is manifestly symmetric in \(\mu,\nu\), and
\[
k^\mu T^{\rm nl}_{\mu\nu}
 =\frac{k^2 B_\nu+k_\nu(k\!\cdot\!B)}{k^2}
 -\frac{k^2k_\nu(k\!\cdot\!B)}{(k^2)^2}
 =B_\nu ,
\tag{4.13}
\]
so it satisfies (4.4). Its trace is
\[
T^{{\rm nl}\,\mu}{}_{\mu}
 =\frac{k\!\cdot\!B}{k^2}
 =\frac{i\left[(P\!\cdot\!k)A(Q)-(Q\!\cdot\!k)A(P)\right]}{k^2}.
\tag{4.14}
\]
Because \(B_\nu(Q,P)=O(k)\) as \(k=Q-P\to0\) (expand \(P=Q-k\)), the apparent \(1/k^2\) is cancelled by the numerator; (4.12) extends continuously to \(k=0\) as a pseudodifferential kernel. Thus a symmetric conserved **nonlocal** stress tensor exists for every \(0<s<1\).

### 4.4 Sharp no-go: no local bilinear stress tensor

A local bilinear stress tensor of finite differential order \(N\) has a Fourier kernel \(T^{\rm loc}_{\mu\nu}(Q,P)\) which is a matrix-valued polynomial in \(Q,P\) of total degree at most \(N\) (equivalently, a finite sum of terms \((\text{polynomial in }Q)\cdot(\text{polynomial in }P)\otimes\text{constant matrices}\)).

**Theorem 4.1 (locality no-go).** Let \(0<s<1\) and \(\mu\ge0\). There is no local bilinear tensor \(T^{\rm loc}_{\mu\nu}(Q,P)\) satisfying the translation Ward identity (4.4) for all \(Q,P\) (off-shell) for the fractional Dirac action (4.1).

**Proof.** Suppose such a polynomial kernel exists. Restrict to the configurations
\[
Q=(q,0),\qquad P=(p,0),\qquad q>0,\ p>0,
\]
and use the basis \(\rho^1=\sigma_1\). Then \(|Q|^s=q^s\), \(|P|^s=p^s\), and
\[
A(Q)=\rho^1 q^s+\mu\beta,\qquad A(P)=\rho^1 p^s+\mu\beta .
\]
The \(\rho^1\)-component of the \(\nu=1\) Ward kernel is
\[
B_1(Q,P)=i\bigl[p(q^s\rho^1+\mu\beta)-q(p^s\rho^1+\mu\beta)\bigr]
 =i(pq^s-qp^s)\rho^1+i\mu(p-q)\beta .
\tag{4.15}
\]
The coefficient of \(\rho^1\) is \(i(pq^s-qp^s)\). If \(T^{\rm loc}\) were polynomial in \(Q,P\), then \(k^\mu T^{\rm loc}_{\mu 1}\) would be polynomial in \(p,q\), contradicting (4.15): for \(0<s<1\), \(pq^s-qp^s\) is not a polynomial. Indeed, as \(p\downarrow0\) it has the leading non-integer power \(-q p^s\), and its \(p\)-derivative behaves as \(-s q p^{s-1}\to-\infty\); a polynomial is analytic at \(p=0\) with finite derivatives of every order. (For \(s=1\), \(pq^s-qp^s=pq-qp=0\) and the standard local Dirac stress tensor exists, so the threshold \(s=1\) is sharp.) ∎

**Corollary 4.1 (improvement ambiguity does not help).** Any two bilinear conserved tensors satisfying (4.4) differ by a term with \(k^\mu\Delta_{\mu\nu}=0\), i.e. an improvement of the form \(k^\lambda C_{\lambda\mu\nu}\) with \(C_{\lambda\mu\nu}=-C_{\mu\lambda\nu}\) (plus transverse total derivatives). If both tensors were local, their difference would be polynomial and the Ward kernel \(B_\nu\) would be polynomial, contradicting (4.15). More directly, the canonical tensor (4.8) and the symmetric tensor (4.12) are both nonlocal, and the obstruction in (4.15) is an invariant of the action, not of the chosen improvement.

**Remark 4.1.** This no-go is for the fractional Dirac action (4.1) with \(0<s<1\). It does not contradict the existence of the nonlocal tensors (4.8) or (4.12), and it does not claim that no nonlocal stress tensor can be defined. It also does not address composite operators of the second-quantized Fock theory; it is a sharp statement about the classical quadratic action and its bilinear Ward identity.

---

## 5. Constant-Weyl (integrated trace) anomaly

### 5.1 Definition and finite-part lemma

On the flat torus \(T_\tau\) with a spin structure \(v\), let
\[
L_{g}:=(-\Delta_g)^s,\qquad H_{g,q}:=L_g+q,\qquad q:=\mu^2\ge0,
\]
and define the zeta-regularized functional
\[
\mathcal F(g;q):=-\frac12\log\det{}_\zeta\bigl(A_g^2\bigr)
 =-\log\det{}_\zeta H_{g,q}.
\tag{5.1}
\]
(The last equality uses \(A_g^2=H_{g,q}\mathbf1_2\): \(\det A_g^2=(\det H_{g,q})^2\).) For constant Weyl scaling \(g_\omega:=e^{2\omega}g\), the eigenvalues of \(-\Delta_{g_\omega}\) are \(e^{-2\omega}\) times those of \(-\Delta_g\); hence the eigenvalues of \(L_{g_\omega}\) are \(e^{-2s\omega}\) times those of \(L_g\), and
\[
H_{g_\omega,q}=e^{-2s\omega}L_g+q .
\tag{5.2}
\]

**Lemma 5.1 (Weyl variation).** Suppose \(\zeta_H(w):=\zeta_{H_{g,q}}(w)\) extends meromorphically near \(w=0,1\), is regular at \(w=0\), and has at most a simple pole at \(w=1\):
\[
\zeta_H(w)=\frac{R}{w-1}+C+O(w-1),\qquad C=\operatorname{FP}_{w=1}\zeta_H(w).
\tag{5.3}
\]
Then
\[
\boxed{\
 \left.\frac{d}{d\omega}\mathcal F(g_\omega;q)\right|_0
 =2s\Bigl(\zeta_H(0)-q\,C\Bigr)\ }.
\tag{5.4}
\]
For \(s=\tfrac12\) and \(q>0\) the hypotheses hold by the Ewald representation of Theorem 3.2 (the pole at \(w=1\) comes from the \(e^{-qt}a_0t^{-2}\) term; \(\zeta_H(0)\) is (3.16)).

**Proof.** For \(\operatorname{Re}z\) large,
\[
\zeta_{H_{g_\omega,q}}(z)=\sum_n\bigl(e^{-2s\omega}\lambda_n^s+q\bigr)^{-z},
\]
where \(\lambda_n^s\) are the eigenvalues of \(L_g\). Differentiating at \(\omega=0\),
\[
\left.\partial_\omega\zeta_{H_{g_\omega,q}}(z)\right|_0
 =2s\,z\sum_n\lambda_n^s\bigl(\lambda_n^s+q\bigr)^{-z-1}
 =2sz\,\Xi(z),
\tag{5.5}
\]
where \(\Xi(z):=\sum_n\lambda_n^s(\lambda_n^s+q)^{-z-1}\) is understood by analytic continuation. Now
\[
\Xi(z)=\zeta_H(z)-q\,\zeta_H(z+1),
\]
because \(\sum[(\lambda+q)-q](\lambda+q)^{-z-1}=\sum\lambda(\lambda+q)^{-z-1}\). Near \(z=0\),
\[
\Xi(z)=\zeta_H(0)-\frac{qR}{z}-qC+O(z),
\qquad
z\Xi(z)=-qR+z\bigl(\zeta_H(0)-qC\bigr)+O(z^2).
\tag{5.6}
\]
Since \(\log\det H_{g_\omega,q}=-\zeta_{H_{g_\omega,q}}'(0)\), differentiating in \(\omega\) and using (5.5) gives
\[
\left.\partial_\omega\log\det H_{g_\omega,q}\right|_0
 =-\partial_z\bigl(2sz\Xi(z)\bigr)\big|_{z=0}
 =-2s\bigl(\zeta_H(0)-qC\bigr).
\tag{5.7}
\]
As \(\mathcal F=-\log\det H\), (5.4) follows. ∎

### 5.2 Massless anomaly (\(q=0\), every \(0<s<1\))

For \(q=0\) and a twisted spin structure \(v\ne0\), (3.9) gives \(\zeta_L(0)=0\); (5.4) with \(q=0\) yields
\[
\left.\frac{d}{d\omega}\mathcal F(g_\omega;0)\right|_0=2s\zeta_L(0)=0 .
\tag{5.8}
\]
For the periodic primed sector, \(\zeta_{-\Delta}^{\rm primed}(0)=-1\), so \(\zeta_L^{\rm primed}(0)=-1\) and
\[
\left.\frac{d}{d\omega}\mathcal F(g_\omega;0)\right|_0=-2s.
\tag{5.9}
\]
Equivalently, at the determinant level, \(\mathcal F=-s\log\det'(-\Delta)\) (periodic) and \(\mathcal F=-s\log\det(-\Delta_v)\) (twisted); (3.8) and (3.7a) show directly that the twisted determinant is invariant under constant rescaling while the periodic one scales by \(e^{2s\omega}\). Thus:

**Theorem 5.1 (massless spin-structure anomaly).** At \(\mu=0\) and every \(0<s<1\), the integrated constant-Weyl anomaly of the fractional Dirac torus determinant is
\[
\mathcal A_v:=\left.\frac{d}{d\omega}\mathcal F(e^{2\omega}g;0)\right|_0
 =\begin{cases}
 0,&v\ne(0,0),\\[2mm]
 -2s,&v=(0,0),\ \text{primed}.
 \end{cases}
\tag{5.10}
\]
In particular, the nonzero anomaly in the periodic sector is exactly the zero-mode Euler-characteristic contribution \(\zeta_{-\Delta}(0)=-1\) divided by the two spinor components.

### 5.3 Massive \(s=\tfrac12\): exact finite part and anomaly

Let \(s=\tfrac12\), \(q=\mu^2>0\). We use the notation of Theorem 3.2. The pole at \(w=1\) in \(\zeta_{H_{v,q}}(w)=(I(w)+a_0J(w))/\Gamma(w)\) comes from \(J(w)=\int_0^1 t^{w-3}e^{-qt}dt\). Expanding \(e^{-qt}\) at \(w=1\),
\[
J(w)=\int_0^1 t^{w-3}e^{-qt}dt
 =-\frac{q}{w-1}+c_1(q)+O(w-1),
\tag{5.11}
\]
where
\[
c_1(q):=\sum_{\substack{k=0\\ k\ne1}}^\infty\frac{(-q)^k}{k!\,(k-1)}.
\tag{5.12}
\]
Also \(1/\Gamma(w)=1+\gamma_{\!E}(w-1)+O((w-1)^2)\) near \(w=1\), and
\[
I(1)=I_{v}^{(1)}(q):=\int_0^1 e^{-qt}\left(K_v(t)-\frac{a_0}{t^2}\right)dt
 +\int_1^\infty e^{-qt}K_v(t)\,dt.
\tag{5.13}
\]
Therefore
\[
R_v(q)=\operatorname*{Res}_{w=1}\zeta_{H_{v,q}}=-a_0q=-\frac{\tau_2q}{2\pi},
\tag{5.14}
\]
\[
\boxed{\ C_v(q):=\operatorname{FP}_{w=1}\zeta_{H_{v,q}}
 =I_v^{(1)}(q)+a_0\bigl(c_1(q)-\gamma_{\!E}q\bigr)\ }.
\tag{5.15}
\]
Combining (3.16) and (5.4) gives the exact massive anomaly at \(s=\tfrac12\):
\[
\boxed{\
 \mathcal A_v(q):=\left.\frac{d}{d\omega}\mathcal F(g_\omega;q)\right|_0
 =\frac{\tau_2q^2}{4\pi}-q\,C_v(q)\ }.
\tag{5.16}
\]
All integrals in (5.13) are absolutely convergent and are evaluated deterministically in `verify.py` at \(\tau=i\), \(q=0.3\); the finite-part identity is checked independently by verifying
\[
\partial_q\log\det H_{v,q}=C_v(q)
\tag{5.17}
\]
(which follows from \(\partial_q\zeta_H(z)=-z\zeta_H(z+1)\) and the same Laurent expansion) and by evaluating the \(\omega\)-derivative of the scaled determinant. As \(q\downarrow0\), (5.16) gives \(0\) in the twisted sectors and \(-1\) in the periodic sector, in agreement with (5.10) at \(s=\tfrac12\).

### 5.4 Modular anomaly versus constant-Weyl anomaly

For the periodic sector, (3.13) gives
\[
\log|\det'_\zeta A_{0,0}(\gamma\tau)|
 =\log|\det'_\zeta A_{0,0}(\tau)|-2s\log|c_\gamma\tau+d_\gamma|.
\tag{5.18}
\]
The flat metric of \(T_{\gamma\tau}\) is conformally related to that of \(T_\tau\) by the constant factor \(|c\tau+d|^{-2}\), i.e. \(2\omega=-2\log|c\tau+d|\), \(\omega=-\log|c\tau+d|\). The change in \(\mathcal F=-s\log\det'(-\Delta)\) is \(+2s\log|c\tau+d|=-2s\omega\), exactly (5.9). Thus the modular anomaly and the constant-Weyl anomaly are the same zero-mode effect; the twisted determinants have neither. This is the fractional-Dirac counterpart of the scalar statement in the archived m5 report.

---

## 6. Verification

`verify.py` runs with fixed precision (`mpmath.mp.dps=30`), fixed loops and fixed quadratures (mpmath for theta/Ewald, deterministic `scipy.integrate.quad` fixed tolerances for the auxiliary Cauchy-Ewald integrals, and exact SymPy algebra). It checks:

1. the Pauli–Clifford algebra and the matrix identity \(A_\mu(p)^2=(|p|^{2s}+\mu^2)\mathbf1\);
2. the divided-difference identity, the canonical Ward identity (4.9), the antisymmetric part (4.10), and the symmetric nonlocal tensor identities (4.13)–(4.14) symbolically;
3. the non-polynomial obstruction \(pq^s-qp^s\) (degree-8 interpolation residual \(0.1998>0.1\), and divergence of its derivative as \(p\downarrow0\));
4. the Ewald/Kronecker determinant formula (3.4) against the theta/eta formula (3.7) at two moduli \(\tau=0.7+1.1i\) and \(\tau=i\), with maximal discrepancy \(1.2\times10^{-24}\);
5. the massless fractional determinant power identity at \(s=0.5\) and \(s=0.37\);
6. modular covariance of the twisted determinant ratios and the eta S,T laws, and the periodic modular factor \(|c\tau+d|^{-2}\);
7. the massive Ewald formula (3.17) at \(q=0\) versus the theta formula, the finite-part identity (5.17), and the constant-Weyl anomaly formula (5.16) for twisted and periodic spin structures at \(q=0.3\);
8. the massless anomaly values (5.10) and zeta values.

The saved output `verify_output.txt` has 28 passed checks, 0 failed, and ends with `ALL CHECKS PASSED`.

---

## 7. Scope and limitations

- The operator analyzed is the explicit functional-calculus fractional Dirac operator (1.5), not other equations called "fractional Dirac"; for other definitions the stress tensor and determinant statements do not apply.
- The torus determinant theorem for \(\mu>0\) is proved at the fixed fractional order \(s=\tfrac12\); the massless determinant theorem holds for every \(0<s<1\). General \(s\) massive determinants are not claimed in closed form.
- The stress-tensor no-go is for **flat-space quadratic bilinear local tensors** of finite differential order; it is not a no-go for nonlocal tensors, for composite operators in the second-quantized Fock space, or for interacting theories.
- The trace anomaly computed here is the integrated constant-Weyl anomaly of the zeta determinant on flat tori (equivalently the modular anomaly). We do not construct a local curvature polynomial in a general 2D metric; for general \(s\) the spectral fractional Laplacian is not the conformal fractional Laplacian on curved surfaces (as proved in archived m5), so a separate curved-space analysis would be required.
- No claim about reflection positivity, unitarity or microcausality is made here; the archived m2 results on those questions are imported only as background.

---

### Files

- `report.md` (this file)
- `verify.py` (deterministic verification script)
- `verify_output.txt` (saved output ending in `ALL CHECKS PASSED`)
- `sources.md` (imported facts and references)
