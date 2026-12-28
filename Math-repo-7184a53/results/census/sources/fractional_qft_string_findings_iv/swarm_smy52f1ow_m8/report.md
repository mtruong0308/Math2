# Timelike branches, no-go for real branches, and finite-mode stress positivity of the spectral fractional scalar

**Swarm `smy52f1ow`, member `m8`, direction `d8` (target Q6).**

**Status.** Complete proofs of the results below, with deterministic numerical verification in `verify.py` (saved output in `verify_output.txt`, ending in `ALL CHECKS PASSED`). Archived inputs and standard classical facts are explicitly separated in §5 and `sources.md`.

---

## 0. Summary of results

Let \(0<s<1\), \(s\notin\mathbb Z\), and let \(A=-\Delta_E\) be the Euclidean Laplacian with spectral fractional action
\[
S_s[X]=\frac12\int d^2x\,X\,A^sX .
\tag{0.1}
\]
On \(1+1\)-dimensional Minkowski space with signature \((+,-)\), write \(p=(\omega,k)\), \(p^2=\omega^2-k^2\), and
\[
\lambda(p):=k^2-\omega^2=-p^2=p_E^2 .
\tag{0.2}
\]
Let \(\mathcal S=\{\lambda(p)>0\}=\{p^2<0\}\) be the spacelike cone and \(\mathcal T=\{\lambda(p)<0\}=\{p^2>0\}\) the timelike cone. The Euclidean symbol \(\lambda^s\) has two analytic branches on the complement of the negative real axis; on \(\mathcal T\) their boundary values are
\[
B_\pm^s(-a)=e^{\pm i\pi s}a^s,\qquad a>0 .
\tag{0.3}
\]
The archived results (Volume III, member `m8`) established the null–null stress kernel, the sharp null-energy threshold \(0<s\le 1\) on the spacelike cone, its failure for \(s>1\), and the flat-torus modular Ward identity, and explicitly listed a timelike branch prescription and quantum/state-dependent energy conditions as open.

**Theorem 1 (timelike branch dichotomy and real-symbol no-go).**
1. Neither analytic branch \(B_\pm^s\) is real on \(\mathcal T\) for noninteger \(s\). With the principal branch \(B_+^s\), the continued real quadratic action on a real field whose Fourier support lies in \(\mathcal T\) obeys
   \[
   \operatorname{Im} S_s[X]=\frac{\sin(\pi s)}2\int\frac{d^2p}{(2\pi)^2}\,(p^2)^s\,|\widehat X(p)|^2>0
   \qquad (X\ne0).
   \tag{0.4}
   \]
2. Let \(f:\mathbb R\setminus\{0\}\to\mathbb R\) be any nonzero positive-homogeneous Lorentz-invariant symbol of degree \(2s\) in \(p\), i.e.
   \[
   f(\lambda)=\alpha\,\lambda^s\quad(\lambda>0),\qquad
   f(\lambda)=\gamma\,|\lambda|^s\quad(\lambda<0),
   \qquad \alpha,\gamma\in\mathbb R .
   \tag{0.5}
   \]
   Its Loewner kernel \(L_f(\lambda,\mu)=(f(\lambda)-f(\mu))/(\lambda-\mu)\) (diagonal \(f'(\lambda)\)) is **never** positive semidefinite on \(\mathbb R\setminus\{0\}\). More sharply, for every \(a>0\),
   \[
   \det\begin{pmatrix}
   f'(a) & L_f(a,-a)\\
   L_f(-a,a) & f'(-a)
   \end{pmatrix}
   =a^{2s-2}\Bigl[-\alpha\gamma s^2-\frac{(\alpha-\gamma)^2}{4}\Bigr]<0
   \tag{0.6}
   \]
   unless \(\alpha=\gamma=0\). Consequently no real Lorentz-invariant homogeneous branch has a null–null stress quadratic form nonnegative on all real fields.

3. No real extension \(f\) of \(\lambda^s\) from \((0,\infty)\) to a \(C^1\) function at \(\lambda=0\) exists for \(0<s<1\), since \(f'(\lambda)=s\lambda^{s-1}\to+\infty\) as \(\lambda\downarrow0\).

Thus a real Lorentz-invariant timelike branch can be chosen only at the price of losing analyticity at the light cone, and every such real branch necessarily violates pointwise null-energy positivity on a mixed pair of spacelike and timelike momenta.

**Theorem 2 (principal-branch timelike stress tensor; exact sign identities).**
Let \(X\) be a real Schwartz field whose Fourier transform is supported in a compact subset of \(\mathcal T\), and let \(\kappa\) be a null vector. Define by analytic continuation of the archived null–null kernel
\[
T^{(s)}_{\kappa\kappa}(x)
 =\int\frac{d^2p}{(2\pi)^2}\frac{d^2r}{(2\pi)^2}\,
 D_p(x)\,D_r(x)^*\,L_s^{(+)}(\lambda(p),\lambda(r)),
 \qquad
 D_p(x):=(\kappa\!\cdot p)\widehat X(p)e^{ip\cdot x},
\tag{0.7}
\]
with \(L_s^{(+)}\) the divided difference of \(B_+^s\). Then
\[
\boxed{\ T^{(s)}_{\kappa\kappa}(x)=-e^{i\pi s}\,Q_s(X;x)\ }
\tag{0.8}
\]
where
\[
Q_s(X;x):=\int\frac{d^2p}{(2\pi)^2}\frac{d^2r}{(2\pi)^2}\,
 D_p(x)D_r(x)^*\,L_s(p^2,r^2)
\tag{0.9}
\]
is real and nonnegative for \(0<s<1\). It vanishes at \((X,x)\) if and only if the timelike mass-shell pushforward of \(D_p(x)\,dp\) vanishes for almost every mass squared \(p^2=a>0\); in particular \(Q_s(X;x)>0\) for generic data and at \(x=0\) for every two-mode witness with distinct \(a_i\) used below. Consequently, pointwise in \(x\),
\[
\boxed{\ \operatorname{Im}T^{(s)}_{\kappa\kappa}(x)=-\sin(\pi s)\,Q_s(X;x)\le0,\qquad
\operatorname{Re}T^{(s)}_{\kappa\kappa}(x)=-\cos(\pi s)\,Q_s(X;x),\ }
\tag{0.10}
\]
with strict signs whenever \(Q_s(X;x)>0\). In particular:
- for \(0<s<\tfrac12\): \(\operatorname{Re}T_{\kappa\kappa}\le0\) on every timelike-supported real field, and \(<0\) whenever \(T_{\kappa\kappa}\ne0\);
- for \(s=\tfrac12\): \(T_{\kappa\kappa}\) is purely imaginary;
- for \(\tfrac12<s<1\): \(\operatorname{Re}T_{\kappa\kappa}\ge0\) and \(\operatorname{Im}T_{\kappa\kappa}\le0\), with \(\operatorname{Im}T_{\kappa\kappa}<0\) whenever \(Q_s>0\).
At \(s=1\) the branch is real and \(T^{(1)}_{\kappa\kappa}=(\kappa\!\cdot\partial X)^2\ge0\). For every \(s>1\), the kernel \(L_s\) is indefinite and explicit two-mode fields give violations, e.g. at \(s=\tfrac32\) the value \(-4i/3\) and at \(s=2\) the values \(16\) and \(-80\) in the normalization of §3.3.

**Theorem 3 (finite-mode Fock state space; non-Hermiticity and failure of state-dependent inequalities).**
Let \(\mathcal H=\mathrm{Fock}(\mathbb C^2)\) with bosonic modes \(a_i\), \([a_i,a_j^\dagger]=\delta_{ij}\), corresponding to two future timelike momenta \(p_i\) with \(a_i^{(0)}:=p_i^2>0\) and \(c_i:=\kappa\!\cdot p_i\ne0\). Put \(R_i:=(a_i-a_i^\dagger)/(i\sqrt2)\). The Wick-ordered continuation of the archived stress bilinear is the operator
\[
\widehat T^{(s)}
 =-2e^{i\pi s}\sum_{i,j=1}^2 c_i c_j\,L_s(a_i^{(0)},a_j^{(0)}):R_iR_j: .
\tag{0.11}
\]
Then:
1. \(\widehat T^{(s)}\) is Hermitian if and only if \(s\in\mathbb Z\). For \(0<s<1\) it is not Hermitian, and in the one-particle state \(|1_k\rangle\)
   \[
   \langle1_k|\widehat T^{(s)}|1_k\rangle
   =-2s\,e^{i\pi s}c_k^2(a_k^{(0)})^{s-1},
   \qquad
   \operatorname{Im}\langle\widehat T^{(s)}\rangle
   =-2s\sin(\pi s)c_k^2(a_k^{(0)})^{s-1}<0 .
   \tag{0.12}
   \]
   The unnormalized raw quadratic form has vacuum expectation
   \(-\!e^{i\pi s}s\sum_i c_i^2(a_i^{(0)})^{s-1}\), of the same negative imaginary sign.
2. The Hermitian part \(\operatorname{Re}\widehat T^{(s)}:=\tfrac12(\widehat T^{(s)}+\widehat T^{(s)\dagger})\) obeys, in a coherent state \(|z_1,z_2\rangle\),
   \[
   \langle \operatorname{Re}\widehat T^{(s)}\rangle
   =-4\cos(\pi s)\sum_{i,j=1}^2 d_i d_j\,L_s(a_i^{(0)},a_j^{(0)}),
   \qquad d_i:=c_i\,\operatorname{Im}z_i .
   \tag{0.13}
   \]
   Since the matrix \(L_s(a_i,a_j)\) is positive semidefinite for \(0<s<1\), one has
   \(\langle\operatorname{Re}\widehat T^{(s)}\rangle\ge0\) for all coherent states if and only if \(\tfrac12\le s<1\); at \(s=\tfrac12\) it is identically zero, and for \(0<s<\tfrac12\) there are coherent states with negative expectation.
3. In the single-mode squeezed vacuum \(S(r)|0\rangle\), \(S(r)=\exp[\tfrac r2(a_k^2-a_k^{\dagger\,2})]\), with only mode \(k\) squeezed and \(r\in\mathbb R\),
   \[
   \langle :R_k^2:\rangle=\frac{e^{2r}-1}{2},
   \qquad
   \langle\operatorname{Re}\widehat T^{(s)}\rangle
   =-\cos(\pi s)\,c_k^2L_s(a_k^{(0)},a_k^{(0)})\,(e^{2r}-1).
   \tag{0.14}
   \]
   Thus for \(\tfrac12<s<1\) (and also for \(s=1\)) choosing \(r<0\) gives a state with strictly negative expectation.

Therefore the principal-branch timelike stress bilinear is non-Hermitian for every noninteger \(s\), and its Hermitian part satisfies no pointwise state-dependent null-energy inequality on this concrete Fock state space: coherent states violate it for \(s<\tfrac12\), squeezed states violate it for \(s\ge\tfrac12\), and at \(s=\tfrac12\) the Hermitian part vanishes identically while the full operator is purely anti-Hermitian.

**Scope.** The no-go theorem concerns homogeneous Lorentz-invariant symbols/branches on \(1+1\)-dimensional Minkowski space and the stress bilinear defined by the archived metric-variation divided differences. It does not rule out non-homogeneous, non-Lorentz-invariant, Krein-space, or auxiliary-field constructions, nor a different nonlocal stress tensor for the OS-reconstructed generalized free field; see §5.

---

## 1. Setting, conventions, and the imported kernel

### 1.1 Fourier conventions and the two cones

We work on \(1+1\)-dimensional Minkowski space with metric \(\eta=\operatorname{diag}(+1,-1)\), coordinates \(x=(x^0,x^1)\), momenta \(p=(p^0,p^1)=(\omega,k)\), and scalar product \(p\cdot x=\omega x^0-kx^1\), \(p^2=\omega^2-k^2\). The Fourier transform is
\[
X(x)=\int\frac{d^2p}{(2\pi)^2}\,e^{ip\cdot x}\widehat X(p),
\qquad
\widehat X(-p)=\overline{\widehat X(p)}\quad (X\ \text{real}).
\tag{1.1}
\]
Euclidean continuation \(p_E^0=i\omega,\ p_E^1=k\) gives
\[
p_E^2=-\omega^2+k^2=\lambda(p)=-p^2 .
\tag{1.2}
\]
Thus the Euclidean positive symbol is \(\lambda(p)^s\), with
\[
\mathcal S=\{\lambda(p)>0\}=\{p^2<0\},\qquad
\mathcal T=\{\lambda(p)<0\}=\{p^2>0\}.
\tag{1.3}
\]
Notice that the archived report used exactly this \(\lambda(p)\) and the real spacelike cone \(\mathcal S\); the present report treats the timelike cone \(\mathcal T\).

### 1.2 Archived input: the null–null stress kernel

From the archived report (Volume III, member `m8`; see `sources.md`) we import, without re-proving:

- the spectral fractional action (0.1) and its metric-variation stress tensor;
- the divided-difference formula: for a spectral function \(f(A)\) and a variation \(\delta A\),
  \[
  \langle p|\,\delta(f(A))\,|q\rangle
  =L_f(p^2,q^2)\,\langle p|\delta A|q\rangle,\qquad
  L_f(a,b):=\frac{f(a)-f(b)}{a-b},\quad L_f(a,a)=f'(a);
  \tag{1.4}
  \]
- the null–null Fourier kernel on flat Euclidean space,
  \[
  \widehat T^{(s)}_{\kappa\kappa}(p,q)
  =-(\kappa\!\cdot p)(\kappa\!\cdot q)\,L_s(p^2,q^2),
  \qquad L_s(a,b)=\frac{a^s-b^s}{a-b};
  \tag{1.5}
  \]
- the definitions of \(T^{(s)}_{\kappa\kappa}\) and of \(D_p\) after \(q\mapsto-r\):
  \[
  T^{(s)}_{\kappa\kappa}(x)
  =\int\frac{d^2p}{(2\pi)^2}\frac{d^2r}{(2\pi)^2}\,
  D_p(x)D_r(x)^*\,L_s(\lambda(p),\lambda(r)),
  \qquad D_p(x)=(\kappa\!\cdot p)\widehat X(p)e^{ip\cdot x};
  \tag{1.6}
  \]
- the positive-measure representation, for \(0<s<1\) and \(a,b>0\),
  \[
  L_s(a,b)=\frac{\sin(\pi s)}{\pi}\int_0^\infty\frac{t^s}{(a+t)(b+t)}\,dt,
  \tag{1.7}
  \]
  which exhibits \(L_s\) as a positive-semidefinite Loewner kernel on \((0,\infty)\);
- the archived threshold theorem: on \(\mathcal S\), \(T^{(s)}_{\kappa\kappa}\ge0\) for \(0<s\le1\), with equality only for \(X=0\); and the determinant inequality
  \[
  L_s(a,a)L_s(b,b)-L_s(a,b)^2<0\qquad(a\ne b,\ s>1),
  \tag{1.8}
  \]
  with explicit witnesses at \(s=\tfrac32\) and \(s=2\).

We now continue (1.5)–(1.6) to \(\mathcal T\) by choosing a branch of \(\lambda^s\).

---

## 2. Timelike branches and the no-go theorem for real symbols

### 2.1 The two analytic branches

Let \(\operatorname{Log}\) be the principal logarithm with \(\arg z\in(-\pi,\pi)\). Define \(B_+^s(z)=e^{s\operatorname{Log}z}\) for \(z\in\mathbb C\setminus(-\infty,0]\), and \(B_-^s(z)=\overline{B_+^s(\bar z)}\). Both equal \(\lambda^s\) for \(\lambda>0\), and on the upper/lower lips of the negative axis,
\[
B_\pm^s(-a)=e^{\pm i\pi s}a^s\qquad(a>0).
\tag{2.1}
\]
Their divided differences \(L_s^{(\pm)}(\lambda,\mu)\) are defined by (1.4) with \(f=B_\pm^s\).

**Lemma 2.1 (timelike divided differences).** For \(a,b>0\), \(a\ne b\),
\[
L_s^{(\pm)}(-a,-b)=-e^{\pm i\pi s}L_s(a,b),
\qquad
L_s^{(\pm)}(-a,-a)=-e^{\pm i\pi s}s\,a^{s-1}.
\tag{2.2}
\]
For mixed signs,
\[
L_s^{(\pm)}(a,-b)=\frac{a^s-e^{\pm i\pi s}b^s}{a+b}.
\tag{2.3}
\]

**Proof.** For \(a\ne b\),
\[
L_s^{(\pm)}(-a,-b)
=\frac{e^{\pm i\pi s}a^s-e^{\pm i\pi s}b^s}{-a+b}
=-e^{\pm i\pi s}\frac{a^s-b^s}{a-b}
=-e^{\pm i\pi s}L_s(a,b).
\]
For \(a=b\), take the limit \(b\to a\), or differentiate \(B_\pm^s\) at \(-a\):
\(B_\pm^s{}'(-a)=s(-a)^{s-1}_{\pm}=s e^{\pm i\pi(s-1)}a^{s-1}=-e^{\pm i\pi s}s a^{s-1}\). The mixed formula is immediate. \(\square\)

### 2.2 The continued quadratic action on timelike fields

Let \(X\) be real with Fourier transform supported in \(\mathcal T\). Using the main branch \(B_+^s\), define the continued quadratic action by
\[
S_s^+[X]=\frac12\int\frac{d^2p}{(2\pi)^2}\,
B_+^s(-p^2)\,\widehat X(p)\widehat X(-p)
=\frac12\int\frac{d^2p}{(2\pi)^2}\,
B_+^s(-p^2)\,|\widehat X(p)|^2 .
\tag{2.4}
\]
The last equality uses (1.1). On \(\mathcal T\), \(-p^2=p^2>0\), so \(B_+^s(-p^2)=e^{i\pi s}(p^2)^s\). Therefore (0.4) holds:
\[
\operatorname{Im}S_s^+[X]
=\frac{\sin(\pi s)}2\int\frac{d^2p}{(2\pi)^2}\,(p^2)^s|\widehat X(p)|^2>0.
\tag{2.5}
\]
The real part is \(\frac{\cos(\pi s)}2\int(p^2)^s|\widehat X|^2\), which is positive for \(0<s<\tfrac12\), zero at \(s=\tfrac12\), and negative for \(\tfrac12<s<1\). For \(B_-^s\) all imaginary signs are reversed. In particular, no choice of analytic branch makes the action real on real timelike fields. \(\square\)

### 2.3 No real homogeneous branch has a nonnegative null–null kernel

We now prove Theorem 1(2). Let \(f\) be as in (0.5). For \(\lambda,\mu\in\mathbb R\setminus\{0\}\), \(\lambda\ne\mu\), put \(L_f(\lambda,\mu)=(f(\lambda)-f(\mu))/(\lambda-\mu)\), and \(L_f(\lambda,\lambda)=f'(\lambda)\). This is the unique continuation of the divided-difference kernel to a real homogeneous symbol with the same homogeneity: \(f(t\lambda)=t^s f(\lambda)\), so \(L_f(t\lambda,t\mu)=t^{s-1}L_f(\lambda,\mu)\).

Fix \(a>0\) and evaluate at \(\lambda_1=a\), \(\lambda_2=-a\):
\[
L_f(a,a)=f'(a)=\alpha s a^{s-1},\qquad
L_f(-a,-a)=f'(-a)=-\gamma s a^{s-1},
\]
and
\[
L_f(a,-a)=L_f(-a,a)
=\frac{\alpha a^s-\gamma a^s}{a-(-a)}
=\frac{\alpha-\gamma}{2}a^{s-1}.
\]
The determinant of the \(2\times2\) symmetric matrix \(K_a\) is
\[
\det K_a
=\bigl(\alpha s a^{s-1}\bigr)\bigl(-\gamma s a^{s-1}\bigr)
-\Bigl(\frac{\alpha-\gamma}{2}a^{s-1}\Bigr)^2
=a^{2s-2}\Bigl[-\alpha\gamma s^2-\frac{(\alpha-\gamma)^2}{4}\Bigr].
\tag{2.6}
\]
We claim the bracket is strictly negative unless \(\alpha=\gamma=0\).

- If \(\alpha\gamma\ge0\), then \(-\alpha\gamma s^2\le0\) and \(-(\alpha-\gamma)^2/4\le0\), with equality only if \(\alpha\gamma=0\) and \(\alpha=\gamma\), hence only \(\alpha=\gamma=0\).
- If \(\alpha\gamma<0\), write \(A=|\alpha|>0\), \(B=|\gamma|>0\); then
  \[
  -\alpha\gamma s^2-\frac{(\alpha-\gamma)^2}{4}
  =ABs^2-\frac{(A+B)^2}{4}
  \le ABs^2-AB=-AB(1-s^2)<0
  \]
  because \((A+B)^2\ge4AB\) and \(0<s<1\).

Hence \(\det K_a<0\), so \(K_a\) has one strictly negative eigenvalue. Now choose two real momenta \(p_1,p_2\) with \(\lambda(p_1)=a>0\) (spacelike), \(\lambda(p_2)=-a<0\) (timelike), and \(c_i=\kappa\!\cdot p_i\ne0\). (For instance, with \(\kappa=(1,1)\), take \(p_1=(0,\sqrt a)\) and \(p_2=(\sqrt a,0)\); then \(\lambda(p_1)=a\), \(\lambda(p_2)=-a\), and \(\kappa\!\cdot p_i\ne0\).) Let \(X(x)=\sum_{i=1}^2(A_i e^{ip_i\cdot x}+A_i^*e^{-ip_i\cdot x})\) be a real two-mode field. The finite-mode reduction of the kernel (1.5) with \(L_s\) replaced by \(L_f\) (derived in §3.3 below; the normalization is fixed by the \(s=1\) local limit) gives
\[
T_{\kappa\kappa}(0)=4\sum_{i,j=1}^2 c_i c_j\,(\operatorname{Im}A_i)(\operatorname{Im}A_j)\,L_f(\lambda_i,\lambda_j).
\tag{2.7}
\]
Choose \(d=(d_1,d_2)\in\mathbb R^2\) with \(d^T K_a d<0\) (a negative eigenvector), and choose \(A_i\) with \(c_i\operatorname{Im}A_i=d_i\). Then \(T_{\kappa\kappa}(0)=4d^TK_ad<0\). Thus no nonzero real homogeneous Lorentz-invariant branch satisfies \(T_{\kappa\kappa}\ge0\) for all real fields. \(\square\)

**Remark 2.2 (special real branches).** Two natural real choices illustrate (2.6):
- the modulus branch \(f(\lambda)=|\lambda|^s\) has \(\alpha=1,\gamma=1\); its pure timelike diagonal kernel is \(-s a^{s-1}<0\), so it violates null energy already on pure timelike fields;
- the odd branch \(f(\lambda)=\operatorname{sgn}(\lambda)|\lambda|^s\) has \(\alpha=1,\gamma=-1\); it is positive on each pure cone separately but (2.6) gives
  \(a^{2s-2}[s^2-1]<0\), so it fails on a mixed pair.
Thus neither real branch repairs the obstruction.

### 2.4 No smooth real extension across the light cone

Any real function \(f\) on \((0,\infty)\) with \(f(\lambda)=\lambda^s\) has \(f'(\lambda)=s\lambda^{s-1}\to+\infty\) as \(\lambda\downarrow0\) for \(0<s<1\). Hence no real \(C^1\) extension to \(\lambda=0\) (i.e. across the light cone) exists. This is independent of the values on \(\lambda<0\). It also shows that the absolute-value and sign branches, while everywhere smooth away from the light cone, are not analytic continuations of the Euclidean spectral symbol. \(\square\)

### 2.5 Relation to the OS-reconstructed generalized free field

The archived Volume I results (member `m1`) reconstruct, for \(0<s\le1\), a reflection-positive Euclidean Gaussian measure with covariance \(((- \Delta)^s+\mu^{2s})^{-1}\) (and, in the massless case, \((-\Delta)^{-s}\)), and an associated Poincaré-covariant generalized free Wightman field with positive Källén–Lehmann density. That construction is **not** in conflict with Theorem 1: a Wightman two-point function is a boundary value with a Källén–Lehmann cut, whereas (0.4)–(0.7) concern the symbol of a would-be real quadratic action and its metric-variation stress bilinear. For \(0<s<1\) the archived worldsheet report also proves that the reconstructed generalized field has no local weight-\((2,0)\) stress tensor. Theorem 1 says, in addition, that the naive continuation of the Euclidean metric-variation stress kernel is complex and non-Hermitian on physical timelike momenta; see Theorem 3 for the finite-mode form of this statement.

---

## 3. The principal-branch timelike stress tensor

### 3.1 Definition and sign theorem

Let \(V_{\mathcal T}\) be the real vector space of real Schwartz fields \(X\) whose Fourier transform is supported in a compact subset of \(\mathcal T\). For \(X\in V_{\mathcal T}\), define \(T^{(s)}_{\kappa\kappa}(x)\) by (0.7) with \(L_s^{(+)}\), the divided difference of the principal branch \(B_+^s\). Since \(X\in V_{\mathcal T}\), all integrals converge absolutely. For \(p\in\mathcal T\), put
\[
a_p:=p^2=-\lambda(p)>0,\qquad
\lambda(p)^s_{\pm}=e^{\pm i\pi s}a_p^s.
\]
By Lemma 2.1,
\[
L_s^{(+)}(\lambda(p),\lambda(r))=-e^{i\pi s}L_s(a_p,a_r),
\]
and hence
\[
T^{(s)}_{\kappa\kappa}(x)=-e^{i\pi s}\,Q_s(X;x),
\tag{3.1}
\]
where \(Q_s\) is given by (0.9).

**Proposition 3.1.** For every \(X\in V_{\mathcal T}\), every null \(\kappa\), and every \(x\in\mathbb R^{1,1}\), \(Q_s(X;x)\) is real. For \(0<s<1\) it is nonnegative. Moreover \(Q_s(X;x)=0\) if and only if for almost every \(a>0\),
\[
\int_{\{p\in\mathcal T:\,p^2=a\}} D_p(x)\,d\mu_a(p)=0,
\tag{3.1a}
\]
where \(d\mu_a\) is the induced measure on the one-dimensional mass shell in \(\mathcal T\). In particular, \(Q_s(X;x)>0\) at every \(x\) for a generic compactly supported \(\widehat X\), and \(Q_s(X;0)>0\) for the two-mode fields with distinct masses used in §3.3; zeros can occur for special fields or special \(x\) (for example at \(s=1\), where \(T_{\kappa\kappa}=( \kappa\!\cdot\partial X)^2\) vanishes at points where \(\kappa\!\cdot\partial X=0\)).

**Proof.** Put \(D_p=D_p(x)\). Since \(X\) is real, \(\widehat X(-p)=\overline{\widehat X(p)}\); since \(\kappa\cdot(-p)=-\kappa\cdot p\) and \(\lambda(-p)=\lambda(p)\), we have
\[
D_{-p}=-D_p^*,\qquad a_{-p}=a_p.
\tag{3.2}
\]
The kernel \(L_s(a,b)\) is real and symmetric for \(a,b>0\). Therefore
\[
\overline{Q_s}
=\int dp\,dr\,D_p^*D_r\,L_s(a_p,a_r)
=\int dp\,dr\,D_r^*D_p\,L_s(a_r,a_p)
=Q_s,
\]
using the change of variables \(p\leftrightarrow r\). (Here and below \(dp\) abbreviates \(d^2p/(2\pi)^2\).)

For nonnegativity, insert (1.7):
\[
L_s(a_p,a_r)=\frac{\sin(\pi s)}{\pi}\int_0^\infty
\frac{t^s}{(a_p+t)(a_r+t)}\,dt .
\]
Fubini is justified because \(X\) has compact Fourier support in \(\mathcal T\), so \(a_p=p^2\) is bounded above and below by positive constants on the support and \(t^s/((a_p+t)(a_r+t))\in L^1((0,\infty)\times\text{supp}\times\text{supp})\). Thus
\[
Q_s(X;x)
=\frac{\sin(\pi s)}{\pi}\int_0^\infty t^s
\left|\int_{\mathcal T}\frac{D_p(x)}{a_p+t}\,dp\right|^2dt\ge0,
\tag{3.3}
\]
since \(\sin(\pi s)>0\) for \(0<s<1\).

If \(Q_s=0\), then
\[
F(t):=\int_{\mathcal T}\frac{D_p(x)}{a_p+t}\,dp=0
\qquad\text{for all }t>0,
\]
because \(t^s|F(t)|^2\) is continuous and nonnegative. Push the compactly supported density \(D_p(x)\) forward along \(p\mapsto a_p=p^2\): set
\[
d\nu(a):=\left(\int_{\{p^2=a\}}D_p(x)\,d\mu_a(p)\right)da .
\]
Then \(F(t)=\int_{[a_-,a_+]}\frac{d\nu(a)}{a+t}\) is the Stieltjes transform of a finite signed measure compactly supported in \(a>0\). For large \(|t|\),
\[
F(t)=\sum_{n=0}^\infty \frac{(-1)^n}{t^{n+1}}\int a^n\,d\nu(a)
\tag{3.4}
\]
and \(F\equiv0\) forces all moments of \(\nu\) to vanish; by the Weierstrass approximation theorem \(\nu=0\). This is (3.1a). Conversely, (3.1a) implies \(F\equiv0\), hence \(Q_s=0\). Positivity for two modes with distinct \(a_i\) also follows directly from (4.16). \(\square\)

**Theorem 3.2.** For \(X\in V_{\mathcal T}\), \(\kappa\) null, \(x\in\mathbb R^{1,1}\), and \(0<s<1\),
\[
T^{(s)}_{\kappa\kappa}(x)=-e^{i\pi s}Q_s(X;x),
\qquad Q_s(X;x)\ge0.
\tag{3.5}
\]
Consequently (0.10) holds:
\[
\operatorname{Im}T^{(s)}_{\kappa\kappa}(x)=-\sin(\pi s)Q_s(X;x)\le0,
\qquad
\operatorname{Re}T^{(s)}_{\kappa\kappa}(x)=-\cos(\pi s)Q_s(X;x),
\tag{3.6}
\]
with both signs strict whenever \(Q_s(X;x)>0\). In particular, at \(s=\tfrac12\), \(T^{(1/2)}_{\kappa\kappa}(x)=-iQ_{1/2}(X;x)\) is purely imaginary, and strictly negative imaginary for \(Q_{1/2}>0\) (including all two-mode witnesses with distinct masses). The conjugate branch \(B_-^s\) gives the complex conjugate with all imaginary signs reversed.

At \(s=1\), \(L_1\equiv1\), and (0.7) gives
\[
T^{(1)}_{\kappa\kappa}(x)
=\int dp\,dr\,D_p(x)D_r(x)^*
=\left|\int D_p(x)\,dp\right|^2
=(\kappa\!\cdot\partial X(x))^2\ge0,
\tag{3.7}
\]
recovering the local null-energy formula. \(\square\)

**Remark 3.3 (relation to the archived spacelike theorem).** On \(\mathcal S\), \(L_s^{(+)}(\lambda,\lambda')=L_s(|\lambda|,|\lambda'|)>0\), so (3.3) proves the archived positivity on the spacelike cone as well. The timelike cone is qualitatively different: the factor \(-e^{i\pi s}\) is a pure phase with a nonzero imaginary part for every noninteger \(s\).

### 3.2 Failure for \(s>1\)

For integer \(s=1\) the branch is real. For \(s>1\), the archived determinant inequality (1.8) shows \(L_s\) is indefinite on \((0,\infty)\). For timelike fields, (3.1) gives \(T=-e^{i\pi s}Q_s\) with \(Q_s\) real but not sign-definite. Choose two timelike momenta with \(a_1=4,a_2=1\), \(\kappa=(1,1)\), and amplitudes such that \(d_i:=c_i\operatorname{Im}A_i=(1,-2)\). Then (3.10) below gives the exact values in Table 1. In particular at \(s=\tfrac32\) one has \(T_{\kappa\kappa}(0)=-4i/3\), and at \(s=2\) one has \(T_{\kappa\kappa}(0)=16\); choosing \(d=(1,1)\) at \(s=2\) gives \(T_{\kappa\kappa}(0)=-80\). Thus real-part NEC also fails for \(s>1\) (and for noninteger \(s>1\) the tensor is again complex).

### 3.3 Exact two-mode reduction and explicit witnesses

Let \(p_1,p_2\) be two future timelike momenta, \(c_i=\kappa\!\cdot p_i\ne0\), \(a_i=p_i^2>0\), and let
\[
X(x)=A_1e^{ip_1\cdot x}+A_1^*e^{-ip_1\cdot x}+A_2e^{ip_2\cdot x}+A_2^*e^{-ip_2\cdot x}
\tag{3.8}
\]
be a real two-mode field. Restricting (1.5)–(1.6) to this field (with the finite-mode normalization in which the Fourier integral of a single mode is unity; at \(s=1\) this gives exactly \(T_{\kappa\kappa}=(\kappa\!\cdot\partial X)^2\), which fixes the normalization) gives, for any real Loewner kernel \(L\) (in particular \(L=L_s\) or \(L=L_s^{(\pm)}\)),
\[
T_{\kappa\kappa}(0)
=4\sum_{i,j=1}^2 c_i c_j\,(\operatorname{Im}A_i)(\operatorname{Im}A_j)\,L(\lambda_i,\lambda_j).
\tag{3.9}
\]
Let us verify (3.9) explicitly. With \(\widehat X(p)=\sum_i[A_i\delta(p-p_i)+A_i^*\delta(p+p_i)]\) and \(\kappa\cdot(-p_i)=-c_i\), the kernel (1.5) summed over the four sign combinations gives, with \(L_{ij}:=L(\lambda_i,\lambda_j)\),
\[
T_{\kappa\kappa}(0)
=\sum_{i,j}c_ic_j\Bigl[
A_i A_j^*+A_i^* A_j-A_i A_j-A_i^* A_j^*\Bigr]L_{ij}
=4\sum_{i,j}c_ic_j(\operatorname{Im}A_i)(\operatorname{Im}A_j)L_{ij},
\]
because \(A_iA_j^*+A_i^*A_j-A_iA_j-A_i^*A_j^*
=4(\operatorname{Im}A_i)(\operatorname{Im}A_j)\). \(\square\)

For timelike momenta, \(L_s^{(+)}(\lambda_i,\lambda_j)=-e^{i\pi s}L_s(a_i,a_j)\), so
\[
T^{(s),+}_{\kappa\kappa}(0)
=-4e^{i\pi s}\sum_{i,j}d_i d_j\,L_s(a_i,a_j),
\qquad d_i:=c_i\operatorname{Im}A_i.
\tag{3.10}
\]
Set \(a_1=4,a_2=1\) and \(d=(1,-2)\), and put
\(\mathcal Q:=\sum_{i,j}d_i d_j L_s(a_i,a_j)\) (note that the continuum quantity (0.9) equals \(4\mathcal Q\) on this two-mode field). The exact values are (Table 1):

\[
\begin{array}{c|c|c}
s & \mathcal Q=\sum_{i,j}d_i d_j L_s(a_i,a_j) & T^{(s),+}_{\kappa\kappa}(0)=-4e^{i\pi s}\mathcal Q\\
\hline
\tfrac13 & \displaystyle \frac83-\frac54\,2^{2/3}\approx0.682415 &
\displaystyle -\frac{16}{3}+\frac52\,2^{2/3}
+i\,\frac{\sqrt3}{6}(-32+15\cdot2^{2/3})\\
 & & \approx -1.364831-2.363956\,i \\[1ex]
\tfrac12 & \displaystyle \frac{11}{12} &
\displaystyle -\frac{11}{3}i \\[1ex]
\tfrac23 & \displaystyle 4-\frac73\,2^{1/3}\approx1.060184 &
\displaystyle 8-\frac{14}{3}2^{1/3}
+i\,\sqrt3\Bigl(-8+\frac{14}{3}2^{1/3}\Bigr)\\
 & & \approx 2.120368-3.672586\,i \\[1ex]
\tfrac32 & \displaystyle -\frac13 & \displaystyle -\frac{4}{3}i\\[1ex]
2 & \displaystyle -4 & 16\\[1ex]
1 & 1 & 4
\end{array}
\]
For \(s=2\), \(d=(1,1)\) gives \(\mathcal Q=20\) and \(T=-80\). These exact values are checked in `verify.py`.

Note that at \(s=\tfrac13\), \(\operatorname{Re}T<0\) and \(\operatorname{Im}T<0\); at \(s=\tfrac23\), \(\operatorname{Re}T>0\) and \(\operatorname{Im}T<0\); at \(s=\tfrac12\), \(\operatorname{Re}T=0\) and \(\operatorname{Im}T=-\frac{11}{3}<0\); at \(s=\tfrac32\), \(T=-\frac43 i\); at \(s=2\), \(T=16>0\) for \(d=(1,-2)\) and \(T=-80<0\) for \(d=(1,1)\). This realizes the sign theorem and the failure for \(s>1\).

---

## 4. Finite-mode Fock state space

### 4.1 The operator and its derivation

Let \(\mathcal H=\mathrm{Fock}(\mathbb C^2)\) with bosonic annihilation operators \(a_1,a_2\),
\[
[a_i,a_j]=0,\qquad [a_i,a_j^\dagger]=\delta_{ij},\qquad a_i|0\rangle=0 .
\tag{4.1}
\]
Choose two future timelike momenta \(p_i\) with \(a_i^{(0)}=p_i^2>0\) and \(c_i=\kappa\!\cdot p_i\ne0\). We model the two-mode sector of a real scalar field by
\[
\widehat X(p_i)=a_i,\qquad \widehat X(-p_i)=a_i^\dagger ,
\tag{4.2}
\]
so that \(D_{p_i}=c_i a_i\), \(D_{-p_i}=-c_i a_i^\dagger=-(D_{p_i})^\dagger\), which is the operator analogue of (3.2). Define the Hermitian quadratures
\[
R_i:=\frac{a_i-a_i^\dagger}{i\sqrt2},\qquad
\langle0|R_i^2|0\rangle=\frac12,\qquad [R_i,R_j]=0 .
\tag{4.3}
\]
The raw continuation of (0.7) (without normal ordering) is
\[
\widehat T^{(s)}_{\rm raw}
=\sum_{i,j}c_ic_j\,\mathcal L_{ij}\,
\Bigl[a_i a_j^\dagger+a_i^\dagger a_j-a_i a_j-a_i^\dagger a_j^\dagger\Bigr],
\qquad
\mathcal L_{ij}:=L_s^{(+)}(\lambda_i,\lambda_j),
\tag{4.4}
\]
where \(\lambda_i=-a_i^{(0)}\). Using
\[
a_i a_j^\dagger+a_i^\dagger a_j-a_i a_j-a_i^\dagger a_j^\dagger
=2R_iR_j
\tag{4.5}
\]
(check: \(R_iR_j=-\tfrac12(a_i-a_i^\dagger)(a_j-a_j^\dagger)=\tfrac12[a_ia_j^\dagger+a_i^\dagger a_j-a_ia_j-a_i^\dagger a_j^\dagger]\)), we get
\[
\widehat T^{(s)}_{\rm raw}
=2\sum_{i,j}c_ic_j\,\mathcal L_{ij}R_iR_j .
\tag{4.6}
\]
Subtracting the vacuum contraction \(\langle0|R_iR_j|0\rangle=\tfrac12\delta_{ij}\) gives the Wick-ordered operator
\[
\widehat T^{(s)}
:=2\sum_{i,j}c_ic_j\,\mathcal L_{ij}:R_iR_j:
=-2e^{i\pi s}\sum_{i,j}c_ic_j\,L_s(a_i^{(0)},a_j^{(0)}):R_iR_j:,
\tag{4.7}
\]
which is (0.11). This is precisely the operator quantization of the two-mode functional (3.9); at \(s=1\), \(\mathcal L_{ij}=1\), and classically \(\widehat T^{(1)}=2(\sum_i c_iR_i)^2=(\kappa\!\cdot\partial X)^2\). \(\square\)

### 4.2 Non-Hermiticity and exact expectations

**Theorem 4.1.** For \(s\notin\mathbb Z\), \(\widehat T^{(s)}\) is not Hermitian. In the one-particle state \(|1_k\rangle\) (mode \(k\) occupied, all others in the vacuum),
\[
\langle1_k|\widehat T^{(s)}|1_k\rangle
=-2s\,e^{i\pi s}c_k^2\,(a_k^{(0)})^{s-1}.
\tag{4.8}
\]
For \(0<s<1\),
\[
\operatorname{Im}\langle1_k|\widehat T^{(s)}|1_k\rangle
=-2s\sin(\pi s)c_k^2(a_k^{(0)})^{s-1}<0 .
\tag{4.9}
\]
Moreover, the raw operator (4.6) has vacuum expectation
\[
\langle0|\widehat T^{(s)}_{\rm raw}|0\rangle
=\sum_i c_i^2\,\mathcal L_{ii}
=-e^{i\pi s}s\sum_i c_i^2(a_i^{(0)})^{s-1},
\tag{4.10}
\]
whose imaginary part is \(-s\sin(\pi s)\sum_i c_i^2(a_i^{(0)})^{s-1}<0\).

**Proof.** Since \(R_i\) is Hermitian, \(:R_iR_j:^\dagger=:R_jR_i:=:R_iR_j:\). Hence
\[
\widehat T^{(s)\dagger}
=-2e^{-i\pi s}\sum_{i,j}c_ic_jL_s(a_i^{(0)},a_j^{(0)}):R_iR_j: .
\]
If \(s\notin\mathbb Z\), \(e^{i\pi s}\ne e^{-i\pi s}\) and the coefficients are nonzero, so \(\widehat T^{(s)}\ne\widehat T^{(s)\dagger}\) (for example, the diagonal coefficient of \(:R_i^2:\) changes). This proves non-Hermiticity.

For the one-particle expectation, use \(R_i^2=(2a_i^\dagger a_i+1-a_i^2-a_i^{\dagger2})/2\). Thus
\[
:R_i^2:=a_i^\dagger a_i-\frac{a_i^2+a_i^{\dagger2}}2,\qquad
\langle1_k|:R_i^2:|1_k\rangle=\delta_{ik}.
\tag{4.11}
\]
For \(i\ne j\), \(:R_iR_j:\) contains only operators changing the occupation numbers of modes \(i,j\), so its diagonal matrix element in \(|1_k\rangle\) vanishes. Hence only \(i=j=k\) contributes in (4.7):
\[
\langle1_k|\widehat T^{(s)}|1_k\rangle
=-2e^{i\pi s}c_k^2L_s(a_k^{(0)},a_k^{(0)})
=-2s e^{i\pi s}c_k^2(a_k^{(0)})^{s-1},
\]
using \(L_s(a,a)=sa^{s-1}\). Formula (4.10) follows directly from \(\langle0|R_iR_j|0\rangle=\tfrac12\delta_{ij}\). \(\square\)

### 4.3 Hermitian part, coherent states, and squeezed states

Write
\[
\operatorname{Re}\widehat T^{(s)}
:=\frac12\bigl(\widehat T^{(s)}+\widehat T^{(s)\dagger}\bigr)
=-2\cos(\pi s)\sum_{i,j}c_ic_jL_s(a_i^{(0)},a_j^{(0)}):R_iR_j: .
\tag{4.12}
\]

**Proposition 4.2 (coherent states).** Let \(|z_1,z_2\rangle\) be the normalized coherent state with \(a_i|z\rangle=z_i|z\rangle\). Then
\[
\langle z|\operatorname{Re}\widehat T^{(s)}|z\rangle
=-4\cos(\pi s)\sum_{i,j}d_i d_j\,L_s(a_i^{(0)},a_j^{(0)}),
\qquad d_i:=c_i\,\operatorname{Im}z_i.
\tag{4.13}
\]
For \(0<s<1\), the matrix \(L_s(a_i^{(0)},a_j^{(0)})\) is positive definite. Hence, for every coherent state,
\[
\langle\operatorname{Re}\widehat T^{(s)}\rangle\ge0\quad\Longleftrightarrow\quad \cos(\pi s)\le0\quad\Longleftrightarrow\quad \tfrac12\le s<1,
\tag{4.14}
\]
with equality for all coherent states at \(s=\tfrac12\). For \(0<s<\tfrac12\) and \(a_1^{(0)}=4,a_2^{(0)}=1\), choosing \(d=(1,-2)\) gives negative expectation.

**Proof.** For any quadratic normal-ordered expression, \(\langle z|:R_iR_j:|z\rangle=\langle z|R_i|z\rangle\langle z|R_j|z\rangle\). Moreover
\[
\langle z|R_i|z\rangle
=\frac{z_i-\bar z_i}{i\sqrt2}=\sqrt2\,\operatorname{Im}z_i .
\tag{4.15}
\]
Inserting into (4.12) gives (4.13). Positive definiteness of \(L_s(a_i,a_j)\) for \(s\in(0,1)\) and distinct \(a_i\) follows from the integral representation:
\[
\sum_{i,j}v_iv_jL_s(a_i,a_j)
=\frac{\sin(\pi s)}{\pi}\int_0^\infty t^s
\left|\sum_i\frac{v_i}{a_i+t}\right|^2dt>0
\quad(v\ne0),
\tag{4.16}
\]
since \(1/(a_i+t)\) are linearly independent on \(t>0\). The sign statement is then immediate; at \(s=\tfrac12\), \(\cos(\pi/2)=0\), so \(\operatorname{Re}\widehat T^{(1/2)}\) vanishes identically on this pure-timelike two-mode space. \(\square\)

**Proposition 4.3 (squeezed states).** Let \(r\in\mathbb R\) and \(S(r)=\exp[\tfrac r2(a_k^2-a_k^{\dagger2})]\) acting on mode \(k\), with all other modes in the vacuum. Then
\[
\langle r|:R_k^2:|r\rangle=\frac{e^{2r}-1}{2},
\tag{4.17}
\]
and
\[
\langle r|\operatorname{Re}\widehat T^{(s)}|r\rangle
=-\cos(\pi s)\,c_k^2\,L_s(a_k^{(0)},a_k^{(0)})\,(e^{2r}-1).
\tag{4.18}
\]
In particular, if \(\tfrac12<s<1\), take \(r<0\); then \(e^{2r}-1<0\), \(-\cos(\pi s)>0\), and the expectation is strictly negative. The same holds at \(s=1\) (the standard free-field squeezed-state violation of pointwise null energy).

**Proof.** Standard Gaussian averages for the squeezed vacuum give
\[
\langle r|a_k^2|r\rangle=-\sinh r\cosh r,\qquad
\langle r|a_k^\dagger a_k|r\rangle=\sinh^2 r .
\tag{4.19}
\]
Using \(:R_k^2:=a_k^\dagger a_k-\tfrac12(a_k^2+a_k^{\dagger2})\),
\[
\langle r|:R_k^2:|r\rangle
=\sinh^2r+\sinh r\cosh r
=\frac{\cosh(2r)-1+\sinh(2r)}2
=\frac{e^{2r}-1}{2}.
\]
Only the diagonal \(i=j=k\) term in (4.12) contributes in the state with modes \(i\ne k\) in the vacuum and mode \(k\) squeezed, giving (4.18). \(\square\)

**Corollary 4.4 (failure of state-dependent NEC on the Fock state space).** For every \(0<s<1\):
- if \(0<s<\tfrac12\), there are coherent states with \(\langle\operatorname{Re}\widehat T^{(s)}\rangle<0\) (Proposition 4.2);
- if \(s=\tfrac12\), \(\operatorname{Re}\widehat T^{(1/2)}=0\) identically on the two-timelike-mode space and \(\widehat T^{(1/2)}\) is purely anti-Hermitian;
- if \(\tfrac12<s<1\), there are squeezed states with \(\langle\operatorname{Re}\widehat T^{(s)}\rangle<0\) (Proposition 4.3).

Thus the Hermitian part of the principal-branch stress bilinear satisfies no pointwise nonnegative energy inequality in any state of this concrete Fock state space, and the full bilinear is not Hermitian for every noninteger \(s\). \(\square\)

**Remark 4.5 (what this does and does not say about the OS generalized free field).** The OS reconstruction of Volume I produces a positive Wightman generalized free field for \(0<s\le1\) with two-point function having a positive Källén–Lehmann density. That field is a nonlocal object with no local stress tensor for \(0<s<1\) (archived worldsheet result). The present theorem shows that the metric-variation stress kernel of the spectral fractional action cannot serve as a Hermitian stress tensor on the timelike Fock modes: its analytic continuation is complex and its Wick-ordered finite-mode form is non-Hermitian. It leaves open the construction of some other nonlocal stress tensor for the OS generalized free field (if one exists) that is not the analytic continuation of the spectral-action kernel.

---

## 5. What is proved, imported, and open

**New in this report.**
1. The timelike branch formula \(B_\pm^s(-a)=e^{\pm i\pi s}a^s\), the divided-difference identities (2.2)–(2.3), and the strict absorptive sign of the continued principal-branch action (0.4).
2. The no-go theorem for every real homogeneous Lorentz-invariant branch: the exact determinant identity (2.6) proving indefiniteness on a mixed spacelike–timelike pair, the failure of both modulus and odd branches, and the non-existence of a \(C^1\) real extension across the light cone.
3. The timelike stress theorem (0.8)–(0.10): the exact decomposition \(T^{(s)}_{\kappa\kappa}=-e^{i\pi s}Q_s\) with \(Q_s\ge0\) for \(0<s<1\) and the mass-shell criterion for \(Q_s=0\), the sign split at \(s=\tfrac12\), the \(s=1\) local limit, and the exact two-mode witnesses of Table 1.
4. The finite-mode Fock-space analysis: the Wick-ordered operator (0.11), its non-Hermiticity for noninteger \(s\), the exact one-particle and raw-vacuum imaginary parts, the coherent-state threshold at \(s=\tfrac12\), and the squeezed-state counterexamples for \(s\ge\tfrac12\), proving the failure of pointwise state-dependent null-energy inequalities for the Hermitian part in all \(0<s<1\).

**Imported and not re-proved.**
- The spectral fractional action, the divided-difference formula, the null–null kernel (1.5)–(1.6), the positive-measure representation (1.7), the spacelike null-energy threshold \(0<s\le1\), the \(s>1\) determinant inequality (1.8), and the flat-torus modular Ward identity: archived Volume III, member `m8` (`results/fractional_qft_string_findings_iii/swarm_smy50crzj_m8/report.md`).
- The reflection-positive massive spectral covariance and OS reconstruction of a generalized free field for \(0<s\le1\): archived Volume I, member `m1` (`results/fractional_qft_string_findings/swarm_smy45encj_m1/report.tex`).
- The absence of a local weight-\((2,0)\) stress tensor/Virasoro field for the fractional worldsheet sector \(0<s<1\): archived Volume I, member `m4` (`results/fractional_qft_string_findings/swarm_smy45encj_m4/REPORT.md`).

**Standard classical facts used.**
- Analytic branches of \(z^s\), monodromy, and the principal logarithm.
- Fourier transform and Parseval identity in the conventions (1.1).
- Beta integral and the representation (1.7) (proved from the beta integral in `sources.md`/§2 of the archived report; we also verify it numerically in `verify.py`).
- Elementary algebra of symmetric \(2\times2\) matrices and the Cauchy–Schwarz/AM–GM inequality.
- Holomorphic functions vanishing on a set with accumulation point, and moments of compactly supported continuous functions.
- Bosonic Fock space canonical commutation relations, coherent states, and the standard squeezed-vacuum averages (4.19).

**Open / not claimed.**
- We do not classify all non-homogeneous, preferred-frame, Krein-space, or auxiliary-field Lorentzian completions of the spectral fractional operator; our no-go applies only to homogeneous Lorentz-invariant real symbols \(f(\lambda)\) and to the analytic branches \(B_\pm^s\).
- We do not construct a Hermitian nonlocal stress tensor for the OS-reconstructed generalized free field by another route; we only show the naive metric-variation continuation is not one.
- Interacting fractional worldsheets, quantum energy inequalities integrated along null lines, and higher-dimensional analogues are not treated.
- No literature-priority claim is made. The results are self-contained consequences of the archived inputs and classical facts listed above.

---

## 6. Deterministic verification

`verify.py` is deterministic, uses `mpmath` at fixed 50-digit precision and `sympy` for exact symbolic identities, with fixed finite truncations. It checks:

1. The branch identities (2.1)–(2.3) symbolically and numerically for several rational \(s\in(0,1)\) and \(s>1\).
2. The action imaginary-part formula (2.5) and its strict positivity for fixed nonzero finite-mode real fields.
3. The beta integral representation (1.7) numerically at several \((a,b,s)\).
4. Positive definiteness of \(L_s\) matrices at positive \(a_i\) for \(s=\tfrac13,\tfrac12,\tfrac23,\tfrac34\), and the exact determinant identity (2.6) for a grid of \(\alpha,\gamma,s\) (including the modulus and odd branches).
5. The two-mode exact witnesses of Table 1 via `sympy` simplification and high-precision evaluation, including the signs of real and imaginary parts.
6. The sign theorem (3.6) for a finite collection of timelike two-mode fields with distinct masses and fixed amplitudes at several \(s\in(0,1)\), together with the mass-shell criterion for \(Q_s=0\) (a two-mode field with equal \(a_1=a_2\) realizes \(Q_s=0\)).
7. A compactly-supported smooth-wavepacket check of the continuum identity (3.3) and nonnegativity/positivity of \(Q_s\) using fixed quadrature.
8. The Fock-space operator identities: \([a,a^\dagger]\), Hermiticity of \(R_i\), derivation of (4.7), non-Hermiticity of \(\widehat T^{(s)}\) for \(s=\tfrac12,\tfrac23\), Hermiticity at \(s=1\), one-particle expectation (4.8) and its negative imaginary part, raw-vacuum expectation (4.10), coherent-state formula (4.13) with explicit negative witness for \(s=\tfrac13\) and positive/zero cases, and squeezed-state formula (4.18) with explicit negative witness for \(s=\tfrac23\) and \(s=1\).

The saved output is in `verify_output.txt`; its final line is `ALL CHECKS PASSED`.
