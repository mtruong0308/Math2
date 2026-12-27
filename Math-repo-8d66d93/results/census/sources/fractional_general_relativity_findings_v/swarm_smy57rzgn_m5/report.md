# Self-adjoint extensions and coupled spectra of the Wheeler–DeWitt operator on the two-sheeted scale-factor domain

**Member:** `m5`  
**Swarm:** `smy57rzgn`  
**Direction:** `d5` (extension beyond the archived half-line Wheeler–DeWitt classification)  
**Status:** one self-contained theorem package extending the archived half-line classification of `smy55p1ko/m6` to the two-sheeted (signed) scale-factor domain \(q\in\mathbb R\setminus\{0\}\). No literature-priority claim is made.

---

## 0. Result in one paragraph

The archived report `smy55p1ko/m6` solved the operator-order and self-adjoint-extension problem for the local Wheeler–DeWitt kinetic operator on the half-line \(q=a^{3/2}>0\), obtaining a \(U(1)\) extension family for \(g<3/4\) and essential self-adjointness for \(g\ge 3/4\). We extend that analysis to the two-sheeted signed variable \(q\in\mathbb R\setminus\{0\}\), where the point \(q=0\) separates two copies of the half-line. The deficiency indices double from \((1,1)\) to \((2,2)\) for \(g<3/4\) (and remain \((0,0)\) for \(g\ge3/4\)). Every self-adjoint extension is classified by a two-by-two Hermitian boundary matrix (four real parameters), equivalently by an unordered pair of scalar boundary parameters \(\{\lambda_1,\lambda_2\}\in(\mathbb R\cup\{\infty\})^2\) after a boundary-basis unitary mixing of the two sheets. For the confining positive comparison operator \(\mathcal E_g\), the spectrum of every extension is the union (with multiplicity) of two scalar secular branches. We give the exact confluent-hypergeometric coefficients and secular equation, the exact Friedrichs and singular sequences, the critical \(g=-1/4\) logarithmic equation, the unique double spectrum for \(g\ge3/4\), the parity-isospectrality theorem, and the explicit example at the archived DeWitt ordering \(\beta=\tfrac12\): the usual smooth full-line oscillator extension has the simple spectrum \(\eta\omega(1,3,5,\ldots)\), whereas the double half-line-Friedrichs extension has the double spectrum \(\eta\omega(3,3,7,7,\ldots)\). For the Lorentzian constraint operator \(\mathcal W_g=- \mathcal E_g+2V\), every self-adjoint realization has no point spectrum and, for \(\rho_\Lambda>0\), purely continuous spectrum \(\mathbb R\); in particular no normalizable zero mode exists. All formulas are checked by 164 deterministic symbolic and high-precision numerical checks.

---

## 1. Archived input and the two-sheeted operator

We use verbatim the archived reduction of Part IV of `results/fractional_general_relativity_findings.tex` and `smy55p1ko/m6/report.md`. With \(q=a^{3/2}>0\), \(B=V_0/(6\pi G)\), and
\[
\eta:=\frac{\hbar^2}{4B}=\frac{3\pi G\hbar^2}{2V_0}>0,\qquad
V(q):=V_0\bigl(\rho_\Lambda q^2+\rho_{m0}\bigr),
\tag{1.1}
\]
every symmetric divergence-form ordering in the archived measure class \(a^\beta da\), \(\beta>-1\), is unitarily equivalent on the half-line to
\[
\eta\Bigl(\frac{d^2}{dq^2}-\frac{g_\beta}{q^2}\Bigr)+V(q),
\qquad
g_\beta=\frac{(2\beta-1)(2\beta-7)}{36}\ge-\frac14,
\qquad
\nu_\beta:=\sqrt{g_\beta+\frac14}=\frac{|\beta-2|}{3}.
\tag{1.2}
\]
Here
\[
g_\beta+\frac14=\frac{(\beta-2)^2}{9},
\tag{1.3}
\]
so all archived orderings lie at or above the critical Hardy value \(g=-\tfrac14\). The archived half-line classification proved:

* \(q=0\) limit-circle for \(g<3/4\) (equivalently \(-1<\beta<5\)), deficiency indices \((1,1)\), a one-real-parameter \(U(1)\) extension family;
* limit-point for \(g\ge3/4\) (equivalently \(\beta\ge5\)), deficiency indices \((0,0)\), unique self-adjoint realization;
* at \(g=-1/4\), the double indicial root \(r=\tfrac12\) produces a logarithmic second solution.

We now take the **two-sheeted signed scale-factor domain**
\[
q\in\mathbb R\setminus\{0\},
\tag{1.4}
\]
with two copies of the archived expression glued at the singular point \(q=0\) and even potential. On \(q>0\) this is literally the archived half-line operator; the sheet \(q<0\), written \(t=-q>0\), is a second copy. This is a formal double cover/double-sheeted minisuperspace, not a claim that negative \(a^{3/2}\) is a classically allowed FLRW sector.

For \(g\in\mathbb R\), define the positive spectral comparison differential expression
\[
\mathcal E_g f(q)
:=-\eta f''(q)+\eta\frac{g}{q^2}f(q)+V(q)f(q),
\qquad q\ne0,
\tag{1.5}
\]
and let \(T_{g,0}\) be its minimal operator on \(C_c^\infty(\mathbb R\setminus\{0\})\subset L^2(\mathbb R)\). We also define the Lorentzian constraint expression
\[
\mathcal W_g:=-\mathcal E_g+2V
=\eta\frac{d^2}{dq^2}-\eta\frac{g}{q^2}+V(q).
\tag{1.6}
\]
The positive operator \(\mathcal E_g\) is the direct analogue of the archived spectral comparison operator; the sign-reversed \(\mathcal W_g\) is the Wheeler–DeWitt constraint itself.

Throughout we assume \(\eta>0\), \(V_0>0\), \(\rho_{m0}\ge0\), and, where exact Laguerre spectra are stated, \(\rho_\Lambda>0\). Put
\[
\omega:=\sqrt{\frac{V_0\rho_\Lambda}{\eta}}>0,
\qquad
2\eta\omega=\hbar\sqrt{6\pi G\rho_\Lambda}=\frac{\sqrt3}{2}\hbar\sqrt\Lambda.
\tag{1.7}
\]

---

## 2. Deficiency indices on the two-sheeted domain

### Theorem 1 (sharp doubling of deficiency indices)

Let \(g\in\mathbb R\) and let \(T_{g,0}\) be the minimal operator generated by (1.5) on \(C_c^\infty(\mathbb R\setminus\{0\})\), with \(\rho_\Lambda\ge0\), \(\rho_{m0}\ge0\). Then both endpoints \(\pm\infty\) are limit-point, and at the interior puncture \(q=0\), on each side separately,

\[
q=0\text{ is limit-circle}\iff g<\frac34,
\qquad
q=0\text{ is limit-point}\iff g\ge\frac34.
\tag{2.1}
\]

Consequently the deficiency indices of \(T_{g,0}\) are
\[
(n_+,n_-)=
\begin{cases}
(2,2), & g<\frac34,\\[1mm]
(0,0), & g\ge\frac34.
\end{cases}
\tag{2.2}
\]

Thus for \(g\ge\tfrac34\) the two-sheeted operator is essentially self-adjoint and has a unique self-adjoint realization. For \(g<\tfrac34\) every self-adjoint realization is determined by a Lagrangian boundary condition in a four-real-dimensional boundary space at \(q=0\).

**Proof.** Near \(q=0\), \(V(q)/\eta\) is bounded, so the indicial equation of \(\mathcal E_gu=0\) is
\[
r(r-1)=g.
\tag{2.3}
\]
Write \(g=\nu^2-\tfrac14\), \(\nu=\sqrt{g+\tfrac14}\) when \(g\ge-\tfrac14\); for \(g<-\tfrac14\) write \(\nu=i\tau\), \(\tau>0\). The two roots are
\[
r_\pm=\frac12\pm\nu.
\tag{2.4}
\]
A local solution \(q^r\) is in \(L^2(0,1)\) iff \(2\operatorname{Re}r>-1\).

* If \(g>\tfrac34\), then \(\nu>1\) and \(r_-=\tfrac12-\nu<-\tfrac12\), while \(r_+>\tfrac12\); only the regular branch is square-integrable.
* At \(g=\tfrac34\), \(\nu=1\), \(r_-=-\tfrac12\), and its associated logarithmic solution has squared modulus \(\asymp q^{-1}\), whose integral diverges logarithmically.
* If \(-\tfrac14<g<\tfrac34\), then \(0<\nu<1\), and both \(r_\pm=\tfrac12\pm\nu>-\tfrac12\); both branches are square-integrable.
* If \(g=-\tfrac14\), the double root \(r=\tfrac12\) has local basis \(q^{1/2},q^{1/2}\log q\); \(\int_0^1 q(\log q)^2dq=\tfrac14<\infty\), so both solutions are square-integrable.
* If \(g<-\tfrac14\), the roots have real part \(\tfrac12\), so both have squared modulus \(q\), and both are square-integrable.

This proves (2.1) on each side of \(q=0\).

At \(q\to+\infty\) for \(\mathcal E_g\), if \(\rho_\Lambda>0\) then \(V(q)/\eta=\omega^2q^2+V_0\rho_{m0}/\eta\), and for any nonreal spectral parameter the WKB equation has potential term \(\omega^2q^2\); its two solutions behave as
\[
u_\pm(q)\sim q^{-1/2}\exp\bigl(\pm\tfrac12\omega q^2\bigr),
\tag{2.5}
\]
up to lower-order factors. Exactly one is square-integrable at \(+\infty\), so \(+\infty\) is limit-point. If \(\rho_\Lambda=0\), then \(V(q)=V_0\rho_{m0}\) is constant and the asymptotic equation is \(u''=(\omega_0^2-z)u\) with \(\omega_0^2=V_0\rho_{m0}/\eta\ge0\); for nonreal \(z\) there is one decaying and one growing exponential, so again \(+\infty\) is limit-point. The same holds at \(-\infty\).

Finally, \(C_c^\infty(\mathbb R\setminus\{0\})=\bigl(C_c^\infty(0,\infty)\bigr)\oplus\bigl(C_c^\infty(-\infty,0)\bigr)\), and the differential expression respects this direct sum. Hence \(T_{g,0}\) is the direct sum of two half-line minimal operators. Each half-line has one limit-point endpoint at \(\pm\infty\) and a limit-circle or limit-point endpoint at \(0\). Weyl's limit-point/limit-circle theorem gives deficiency \((1,1)\) per half-line when \(q=0\) is limit-circle and \((0,0)\) when it is limit-point. Adding the two summands gives (2.2). \(\square\)

**Remark 2.1.** For \(g<-\tfrac14\), both roots have real part \(1/2\), so the same count \((2,2)\) holds. The explicit spectra below are stated for the archived parameter range \(g\ge-\tfrac14\); this covers every divergence-form ordering \(g_\beta\).

---

## 3. Boundary symplectic form and the complete extension family

### 3.1 The range \(-1/4<g<3/4\)

Assume \(0<\nu<1\). A function in the maximal domain of \(\mathcal E_g\) has one-sided expansions at \(q=0\):
\[
u(q)=a_R q^{1/2+\nu}+b_R q^{1/2-\nu}+o(q^{1/2-\nu})
\qquad(q\downarrow0),
\tag{3.1R}
\]
\[
u(q)=a_L |q|^{1/2+\nu}+b_L |q|^{1/2-\nu}+o(|q|^{1/2-\nu})
\qquad(q\uparrow0).
\tag{3.1L}
\]
For two such functions \(u\) with coefficients \((a_R,b_R;a_L,b_L)\) and \(v\) with coefficients \((c_R,d_R;c_L,d_L)\), the Green identity gives
\[
\langle\mathcal E_g u,v\rangle-\langle u,\mathcal E_g v\rangle
=2\nu\eta\sum_{\sigma\in\{R,L\}}\bigl(a_\sigma\overline{d_\sigma}
-b_\sigma\overline{c_\sigma}\bigr).
\tag{3.2}
\]
This is proved by integrating by parts on \((-\infty,-\varepsilon)\cup(\varepsilon,\infty)\), where the single-side Wronskian equals
\[
u\bar v'-u'\bar v
=2\nu(b\bar c-a\bar d)
\tag{3.3}
\]
for a right-side pair. On the left the derivative with respect to \(q\) carries a minus sign, and the orientation of \((-\infty,-\varepsilon)\) another minus sign; the two signs cancel, yielding the plus sign on both sides in (3.2).

Therefore a self-adjoint domain corresponds to a maximal isotropic (Lagrangian) subspace \(\Lambda\) of
\[
\mathbb C^2_{A}\oplus\mathbb C^2_{B}\cong\mathbb C^4
\tag{3.4}
\]
under the Hermitian symplectic form \(\Omega((A,B),(A',B'))=\sum A_j\bar B'_j-B_j\bar A'_j. If the projection of \(\Lambda\) onto the \(A\)-coordinates is injective, \(\Lambda\) is the graph of a complex \(2\times2\) matrix \(\mathsf C\):
\[
\binom{b_R}{b_L}=\mathsf C\binom{a_R}{a_L},
\qquad \mathsf C=\mathsf C^\dagger.
\tag{3.5}
\]
Indeed, substituting \(B=\mathsf C A\) and \(B'=\mathsf C A'\) in \(\Omega\) gives
\[
\Omega=A^T(\overline{\mathsf C}-\mathsf C^T)\bar A',
\tag{3.6}
\]
which vanishes for all \(A,A'\) exactly when \(\overline{\mathsf C}=\mathsf C^T\), i.e. when \(\mathsf C\) is Hermitian.

The graph form (3.5) covers all extensions transverse to \(B\); general Lagrangians with non-injective projection are included by allowing eigenvalues \(\infty\).

### Proposition 3.1 (boundary diagonalization)

Every Lagrangian subspace \(\Lambda\subset\mathbb C^4\) can be brought by a common unitary change of the \(A\)- and \(B\)-coordinates to a direct sum of two scalar relations
\[
b_j=\lambda_j a_j,\qquad \lambda_j\in\mathbb R\cup\{\infty\},
\qquad j=1,2,
\tag{3.7}
\]
where \(a_j,b_j\) are the transformed coordinates and \(\lambda_j=\infty\) means \(a_j=0\). Equivalently:

1. if \(\mathsf C\) is finite Hermitian, its unordered pair of real eigenvalues \(\{\lambda_1,\lambda_2\}\) determines the extension;
2. for a general Lagrangian, either projection to \(A\) is injective (finite \(\mathsf C\)), has one-dimensional kernel (one eigenvalue finite and one \(\infty\)), or is zero (\(\lambda_1=\lambda_2=\infty\)).

**Proof.** Let \(K\subseteq\mathbb C^2\) be the kernel of the projection \(\Lambda\to\mathbb C^2_A\). If \(K=0\), \(\Lambda\) is the graph of a Hermitian \(\mathsf C\) as above. If \(K\) has dimension two, \(\Lambda=0\oplus\mathbb C^2_B\), giving \(\lambda_1=\lambda_2=\infty\). If \(K\) has dimension one, choose a vector \((0,b_0)\in\Lambda\). Isotropy with every \((A,B)\in\Lambda\) gives \(b_0^\dagger A=0\). Thus the projection \(P_A(\Lambda)\) is a one-dimensional subspace orthogonal to \(b_0\). Choose an orthonormal basis with \(b_0\parallel e_2\) and \(P_A(\Lambda)\subset\operatorname{span}\{e_1\}\). Then \(\Lambda\) is spanned by \((0,e_2)\) and \((e_1,\lambda_1 e_1)\). Isotropy of the second vector with itself gives \(\lambda_1\in\mathbb R\). This is the pair \((\lambda_1,\infty)\). \(\square\)

For a finite \(\mathsf C\), there are four real parameters. Complex off-diagonal entries are allowed and still yield self-adjoint extensions; they correspond to mixing the two sheets with a phase.

### 3.2 The critical value \(g=-1/4\)

At \(\nu=0\), use the local basis \(t^{1/2}\) and \(t^{1/2}\log(\sqrt\omega\,t)\) on each side \(t=|q|\):
\[
u(q)=t^{1/2}\bigl(a_\sigma+b_\sigma\log(\sqrt\omega t)\bigr)+o(t^{1/2})
\qquad(q\to0\text{ on side }\sigma).
\tag{3.8}
\]
The Wronskian of \(t^{1/2}(a+b\log(\sqrt\omega t))\) and \(t^{1/2}(c+d\log(\sqrt\omega t))\) equals \(a\bar d-b\bar c\), so the same boundary form (3.2) holds with the factor \(2\nu\) replaced by \(1\), i.e.
\[
\langle\mathcal E_{-1/4}u,v\rangle-\langle u,\mathcal E_{-1/4}v\rangle
=\eta\sum_{\sigma\in\{R,L\}}\bigl(a_\sigma\bar d_\sigma-b_\sigma\bar c_\sigma\bigr).
\tag{3.9}
\]
Consequently the same Hermitian-matrix classification and the same diagonalization (3.7) hold, with \(b_\sigma\) now denoting the coefficient of \(t^{1/2}\log(\sqrt\omega t)\).

---

## 4. Exact spectra of the confining positive operator \(\mathcal E_g\)

Assume \(\rho_\Lambda>0\), \(\rho_{m0}\ge0\), and let
\[
\omega=\sqrt{\frac{V_0\rho_\Lambda}{\eta}}>0.
\tag{4.1}
\]

### 4.1 The decaying solution and its secular coefficients

For \(E\in\mathbb R\), set
\[
\mathsf a(E):=\frac{1+\nu}{2}-\frac{E-V_0\rho_{m0}}{4\eta\omega},
\qquad
x:=\sqrt{\omega}|q|.
\tag{4.2}
\]
The equation \(\mathcal E_gu=Eu\) on either side reduces to
\[
-u_{xx}+\Bigl(\frac{\nu^2-\tfrac14}{x^2}+x^2\Bigr)u
=\frac{E-V_0\rho_{m0}}{\eta\omega}u,
\tag{4.3}
\]
whose unique solution decaying as \(x\to+\infty\) is
\[
u_E(q)=x^{\nu+1/2}e^{-x^2/2}
U\!\left(\mathsf a(E),1+\nu,x^2\right),
\tag{4.4}
\]
where \(U(a,b,z)\) is the Kummer confluent hypergeometric function of the second kind. As \(x\downarrow0\),
\[
U(\mathsf a,1+\nu,z)
=\frac{\Gamma(-\nu)}{\Gamma(\mathsf a-\nu)}
+\frac{\Gamma(\nu)}{\Gamma(\mathsf a)}z^{-\nu}
+O(z^{1-\nu}),
\tag{4.5}
\]
and hence, in terms of \(|q|\),
\[
u_E(q)=\alpha(E)|q|^{1/2+\nu}+\beta(E)|q|^{1/2-\nu}
+o(|q|^{1/2-\nu}),
\tag{4.6}
\]
with the exact coefficients
\[
\boxed{\;
\alpha(E)=\omega^{\nu/2+1/4}\frac{\Gamma(-\nu)}
{\Gamma(\mathsf a(E)-\nu)},\qquad
\beta(E)=\omega^{1/4-\nu/2}\frac{\Gamma(\nu)}
{\Gamma(\mathsf a(E))}.
\;}
\tag{4.7}
\]
When \(0<\nu<1\), \(\Gamma(-\nu)\) and \(\Gamma(\nu)\) are finite and nonzero.

A global \(L^2\) eigenfunction decaying at both \(\pm\infty\) must be of the form
\[
u(q)=c_Ru_E(q)\quad(q>0),\qquad
u(q)=c_Lu_E(-q)\quad(q<0),
\tag{4.8}
\]
because the potential is even and the decaying solution on each side is unique up to scalar. Its boundary vector is
\[
A=(c_R\alpha(E),c_L\alpha(E))^T,\qquad
B=(c_R\beta(E),c_L\beta(E))^T.
\tag{4.9}
\]

### Theorem 2 (secular spectrum for every finite Hermitian boundary matrix)

Let \(0<\nu<1\), and let an extension be specified by a finite Hermitian matrix \(\mathsf C\) as in (3.5). Then \(E\in\mathbb R\) is an eigenvalue if and only if
\[
\det\bigl(\beta(E)I_2-\alpha(E)\mathsf C\bigr)=0.
\tag{4.10}
\]
If \(\lambda_1,\lambda_2\in\mathbb R\) are the eigenvalues of \(\mathsf C\), (4.10) factors as
\[
\boxed{\;
\bigl(\beta(E)-\lambda_1\alpha(E)\bigr)
\bigl(\beta(E)-\lambda_2\alpha(E)\bigr)=0.
\;}
\tag{4.11}
\]
The same factorization holds when one or both \(\lambda_j=\infty\), with the factor for \(\lambda=\infty\) interpreted as \(\alpha(E)=0\).

Equivalently, writing \(\mu_j:=\lambda_j\omega^\nu\in\mathbb R\cup\{\infty\}\), the scalar secular branch for a finite parameter \(\mu\in\mathbb R\) is
\[
\boxed{\;
\frac{\Gamma(\nu)}{\Gamma(\mathsf a(E))}
-\mu\,\frac{\Gamma(-\nu)}{\Gamma(\mathsf a(E)-\nu)}=0,
\qquad
\mathsf a(E)=\frac{1+\nu}{2}
-\frac{E-V_0\rho_{m0}}{4\eta\omega}.
\;}
\tag{4.12}
\]
For every \(\lambda\in\mathbb R\cup\{\infty\}\), the scalar extension has discrete spectrum with compact resolvent. If \(\lambda_1=\lambda_2\), every eigenvalue in (4.11) is double; if \(\lambda_1\ne\lambda_2\), all eigenvalues are simple and the two branches are disjoint.

**Proof.** Inserting (4.9) into (3.5) gives
\[
\begin{pmatrix}\beta(E)-\alpha(E)\mathsf C\end{pmatrix}
\binom{c_R}{c_L}=0,
\tag{4.13}
\]
so nonzero \((c_R,c_L)\) exists exactly when (4.10) holds. For Hermitian \(\mathsf C\), unitary diagonalization gives the product formula (4.11). Substituting (4.7) in \(\beta-\lambda\alpha=0\) and dividing by \(\omega^{1/4-\nu/2}\) gives (4.12), with \(\mu=\lambda\omega^\nu\). If \(\lambda=\infty\), the condition is \(\alpha(E)=0\).

The decaying solution \(u_E\) cannot have both \(\alpha(E)=\beta(E)=0\): by the local uniqueness theorem for the regular singular equation (4.3), a solution whose two leading indicial coefficients vanish is identically zero. Hence two distinct finite scalar branches cannot share an eigenvalue; if \(\lambda_1\ne\lambda_2\) and both factors vanished, subtracting gives \((\lambda_2-\lambda_1)\alpha(E)=0\), then \(\alpha=\beta=0\), contradiction. When \(\lambda_1=\lambda_2=\lambda\), (4.11) is a square and the boundary condition (3.5) leaves both independent side amplitudes \(c_R,c_L\) free at an eigenvalue, so the multiplicity is two.

Discreteness and compact resolvent follow from standard Sturm–Liouville theory for a second-order expression with confining potential \(x^2\), with the limit-circle endpoint encoded by one scalar boundary condition. More explicitly, each scalar branch is a self-adjoint half-line realization with potential \(x^2\to+\infty\); its resolvent is Hilbert–Schmidt for large negative spectral parameter. \(\square\)

---

### Theorem 3 (explicit Friedrichs and singular branches)

Let \(0<\nu<1\). The two distinguished scalar boundary conditions are:

1. **Regular branch / scalar Friedrichs condition \(\lambda=0\)** (coefficient of the singular local solution vanishes): \(\beta(E)=0\), hence \(1/\Gamma(\mathsf a(E))=0\), i.e. \(\mathsf a(E)=-n\), \(n=0,1,2,\ldots\). Thus
\[
\boxed{\;
E_n^{\mathrm F}
=V_0\rho_{m0}+2\eta\omega(2n+1+\nu),
\qquad n=0,1,2,\ldots.
\;}
\tag{4.14}
\]
The corresponding eigenfunctions on a side are
\[
\psi_n^{\mathrm F}(t)
=t^{\nu+1/2}e^{-\omega t^2/2}L_n^{(\nu)}(\omega t^2),
\tag{4.15}
\]
where \(L_n^{(\nu)}\) is the associated Laguerre polynomial.

2. **Singular branch \(\lambda=\infty\)** (\(a\)-coefficient zero): \(\alpha(E)=0\), hence \(1/\Gamma(\mathsf a(E)-\nu)=0\), i.e. \(\mathsf a(E)=\nu-n\), \(n=0,1,2,\ldots\). Thus
\[
\boxed{\;
E_n^{\mathrm S}
=V_0\rho_{m0}+2\eta\omega(2n+1-\nu),
\qquad n=0,1,2,\ldots.
\;}
\tag{4.16}
\]
The eigenfunctions are
\[
\psi_n^{\mathrm S}(t)
=t^{1/2-\nu}e^{-\omega t^2/2}L_n^{(-\nu)}(\omega t^2).
\tag{4.17}
\]
All these values lie strictly above \(V_0\rho_{m0}\) because \(1-\nu>0\).

For a scalar boundary condition \(\lambda\), the full two-sheeted extension with matrix \(\mathsf C=\lambda I_2\) has every eigenvalue in the corresponding sequence with multiplicity two. For a general extension with eigenvalues \(\{\lambda_1,\lambda_2\}\), the spectrum is the union of the two scalar sequences attached to \(\lambda_1\) and \(\lambda_2\), with multiplicity two if \(\lambda_1=\lambda_2\) and simple multiplicity otherwise.

**Proof.** The conditions \(\beta(E)=0\) and \(\alpha(E)=0\) follow directly from (4.7); the zeros of \(1/\Gamma(z)\) are exactly \(z=0,-1,-2,\ldots\). Solving (4.2) for \(E\) gives (4.14) and (4.16). The Laguerre eigenfunction formula follows by the standard substitution \(z=\omega t^2\): direct differentiation yields
\[
-\psi_n''+\Bigl(\frac{\nu^2-\tfrac14}{t^2}+\omega^2t^2\Bigr)\psi_n
=2\omega(2n+1+\nu)\psi_n,
\tag{4.18}
\]
and replacing \(\nu\) by \(-\nu\) gives the singular branch. The multiplicity statements follow from Theorem 2. \(\square\)

**Remark 4.1.** The choice \(\lambda=0\) is the Friedrichs extension **of the half-line problem on each sheet**, not necessarily the Friedrichs extension of the full punctured line. This distinction is important at \(g=0\); see §6.

---

### Theorem 4 (critical \(g=-1/4\))

Let \(g=-\tfrac14\), \(\nu=0\), \(t=|q|\), \(x=\sqrt\omega\,t\), and
\[
\mathsf a(E)=\frac12-\frac{E-V_0\rho_{m0}}{4\eta\omega}.
\tag{4.19}
\]
Near \(t=0\), the decaying solution (4.4) has the logarithmic expansion
\[
u_E(t)=t^{1/2}\Bigl(C_0(E)+D_0(E)\log(\sqrt\omega\,t)+o(1)\Bigr),
\tag{4.20}
\]
where, using
\[
U(a,1,z)=-\frac{1}{\Gamma(a)}
\bigl(\log z+\psi(a)+2\gamma\bigr)+O(z\log z)
\tag{4.21}
\]
(\(\psi\) is the digamma function and \(\gamma\) Euler's constant),
\[
\boxed{\;
D_0(E)=-\frac{2\omega^{1/4}}{\Gamma(\mathsf a(E))},
\qquad
C_0(E)=-\frac{\omega^{1/4}}{\Gamma(\mathsf a(E))}
\bigl(\psi(\mathsf a(E))+2\gamma\bigr).
\;}
\tag{4.22}
\]
Both expressions are understood by analytic continuation at poles of \(\Gamma\); at \(\mathsf a(E)=-n\), one has \(D_0(E)=0\) and \(C_0(E)\ne0\).

For a scalar boundary condition \(b=\lambda a\) in the basis (3.8), i.e.
\[
D_0(E)-\lambda C_0(E)=0,
\tag{4.23}
\]
the spectrum is:

* \(\lambda=0\): \(D_0(E)=0\), equivalently \(\mathsf a(E)=-n\), giving
\[
E_n^{\mathrm F}=V_0\rho_{m0}+2\eta\omega(2n+1),\qquad n\ge0;
\tag{4.24}
\]
* \(\lambda=\infty\): \(C_0(E)=0\), equivalently
\[
\psi(\mathsf a(E))+2\gamma=0;
\tag{4.25}
\]
* \(\lambda\in\mathbb R\setminus\{0\}\):
\[
\boxed{\;
\psi(\mathsf a(E))+2\gamma=\frac{2}{\lambda}.
\;}
\tag{4.26}
\]
For a two-by-two Hermitian boundary matrix \(\mathsf C\), the same determinant factorization as in Theorem 2 holds with \(\alpha,\beta\) replaced by \(C_0,D_0\). In particular, \(\mathsf C=0\) gives every eigenvalue \(E_n^{\mathrm F}\) with multiplicity two.

**Proof.** This is the \(\nu\to0\) limit of (4.5), rewritten in the basis \(t^{1/2},t^{1/2}\log(\sqrt\omega t)\). The equation (4.23) follows from inserting (4.20) into the scalar boundary relation. At \(\lambda\ne0,\infty\), multiply by \(-\Gamma(\mathsf a)/\omega^{1/4}\) to obtain \(2-\lambda(\psi(\mathsf a)+2\gamma)=0\), i.e. (4.26). The boundary symplectic form (3.9) and Proposition 3.1 give the two-sheeted determinant and multiplicities. \(\square\)

---

### Theorem 5 (unique regime \(g\ge3/4\))

Let \(g\ge\tfrac34\) and \(\nu=\sqrt{g+\tfrac14}\ge1\), with \(\rho_\Lambda>0\). The minimal operator \(T_{g,0}\) on the two-sheeted domain is essentially self-adjoint. Its unique self-adjoint extension has spectrum
\[
\boxed{\;
E_{n,R}=E_{n,L}
=V_0\rho_{m0}+2\eta\omega(2n+1+\nu),
\qquad n=0,1,2,\ldots,
\;}
\tag{4.27}
\]
and every eigenvalue has multiplicity two. A complete orthogonal eigenbasis is
\[
\Psi_{n,R}(q)=\mathbf 1_{q>0}\,
q^{\nu+1/2}e^{-\omega q^2/2}L_n^{(\nu)}(\omega q^2),
\tag{4.28R}
\]
\[
\Psi_{n,L}(q)=\Psi_{n,R}(-q).
\tag{4.28L}
\]
The Friedrichs gap above \(V_0\rho_{m0}\) is \(2\eta\omega(1+\nu)\).

**Proof.** By Theorem 1 the operator is essentially self-adjoint. Because the differential expression and potential respect the decomposition into two half-lines, its unique self-adjoint extension is the direct sum of the two identical half-line Friedrichs extensions. On each half-line, the unique square-integrable branch at \(q=0\) is \(t^{1/2+\nu}\); the Laguerre functions (4.15) are the complete orthogonal eigenbasis with eigenvalues (4.27). The direct sum doubles every multiplicity. \(\square\)

---

## 5. Parity, isospectrality, and multiplicity

Let the reflection (sheet exchange) operator be \((Pf)(q)=f(-q)\). In the boundary coordinates (3.1), reflection acts by
\[
P:(a_R,b_R;a_L,b_L)\longmapsto(a_L,b_L;a_R,b_R),
\tag{5.1}
\]
i.e. by the swap matrix
\[
S=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
\tag{5.2}
\]
For a finite boundary matrix \(\mathsf C\), the reflected extension is described by \(S\mathsf C S\). Hence reflection symmetry is preserved iff
\[
\mathsf C=S\mathsf C S.
\tag{5.3}
\]
Writing the Hermitian matrix as
\[
\mathsf C=\begin{pmatrix}
a & x+iy\\
x-iy & d
\end{pmatrix},
\qquad a,d,x,y\in\mathbb R,
\tag{5.4}
\]
condition (5.3) is equivalent to
\[
a=d,\qquad y=0,
\qquad\text{i.e.}\qquad
\mathsf C=\begin{pmatrix}a&b\\b&a\end{pmatrix},
\quad a,b\in\mathbb R.
\tag{5.5}
\]
For such a parity-invariant extension, the symmetric combination \((1,1)\) is even under reflection and has boundary eigenvalue
\[
\lambda_{\mathrm{even}}=a+b,
\tag{5.6}
\]
while the antisymmetric combination \((1,-1)\) is odd and has boundary eigenvalue
\[
\lambda_{\mathrm{odd}}=a-b.
\tag{5.7}
\]
Thus the two parity sectors can be assigned two independent scalar boundary parameters, which is impossible on the single half-line.

### Proposition 5.1 (isospectrality and parity breaking)

Every self-adjoint extension of the two-sheeted operator is isospectral to an extension preserving reflection. More precisely, its spectrum depends only on the unordered multiset of eigenvalues \(\{\lambda_1,\lambda_2\}\) (with \(\infty\) allowed) of the boundary relation, not on the complex phase or the orientation of the eigenvectors. In particular:

* if \(\lambda_1=\lambda_2\), every eigenvalue is double;
* if \(\lambda_1\ne\lambda_2\), every eigenvalue is simple;
* a complex Hermitian boundary matrix can break reflection symmetry without changing the spectrum.

**Example 5.1.** The Hermitian matrix
\[
\mathsf C_{\mathrm{break}}
=\begin{pmatrix}0&i\\-i&0\end{pmatrix}
\tag{5.8}
\]
satisfies \(S\mathsf C_{\mathrm{break}}S=-\mathsf C_{\mathrm{break}}\), so its extension is not reflection invariant. Nevertheless \(\mathsf C_{\mathrm{break}}\) has the same characteristic polynomial as
\[
\mathsf C_{\mathrm{par}}=\begin{pmatrix}0&1\\1&0\end{pmatrix},
\tag{5.9}
\]
namely \(\lambda^2-1\), so the two extensions are isospectral (the boundary parameters are \(\lambda=\pm1\) in both cases).

**Proof.** Proposition 3.1 shows that the spectrum depends only on the unordered pair \(\{\lambda_1,\lambda_2\}\) through the product formula (4.11). Any real pair \(\{\lambda_1,\lambda_2\}\) can be realized in the even/odd basis by setting \(\lambda_{\mathrm{even}}=\lambda_1,\lambda_{\mathrm{odd}}=\lambda_2\), which gives a reflection-invariant extension. The multiplicity statements follow from Theorem 2. Example 5.1 follows by direct computation of traces and determinants. \(\square\)

### Proposition 5.2 (the archived DeWitt ordering \(\beta=\tfrac12\) at \(g=0\) exhibits both simple and double spectra)

At \(\beta=\tfrac12\), one has \(g=0\), \(\nu=\tfrac12\). In this case the local branches are simply \(q^1\) and \(q^0\):
\[
a_\sigma \leftrightarrow \text{coefficient of }q^1,\qquad
b_\sigma \leftrightarrow \text{value at }q=0.
\tag{5.10}
\]
Thus for a scalar boundary parameter \(\lambda\), \(b=\lambda a\) is the Robin condition \(u(0)=\lambda u'(0+)\) on a side.

The usual smooth full-line harmonic-oscillator realization \(H^2(\mathbb R)\) corresponds to:

* even functions: derivative at \(0\) zero, i.e. coefficient \(a=0\), so \(\lambda_{\mathrm{even}}=\infty\);
* odd functions: value at \(0\) zero, i.e. coefficient \(b=0\), so \(\lambda_{\mathrm{odd}}=0\).

Its spectrum is therefore the disjoint union of the singular sequence (4.16) and the regular sequence (4.14):
\[
\{E_n^{\mathrm S}\}\cup\{E_n^{\mathrm F}\}
=
\{V_0\rho_{m0}+\eta\omega(4n+1)\}_{n\ge0}
\cup
\{V_0\rho_{m0}+\eta\omega(4n+3)\}_{n\ge0}
=
\{V_0\rho_{m0}+\eta\omega(2k+1)\}_{k\ge0}.
\tag{5.11}
\]
Every level is simple, and (5.11) is exactly the ordinary full-line harmonic-oscillator spectrum.

By contrast, \(\mathsf C=0\) gives the double half-line Friedrichs spectrum
\[
V_0\rho_{m0}+\eta\omega(4n+3)
\quad\text{with multiplicity }2,
\tag{5.12}
\]
and \(\mathsf C=\infty\cdot I\) gives the double singular spectrum
\[
V_0\rho_{m0}+\eta\omega(4n+1)
\quad\text{with multiplicity }2.
\tag{5.13}
\]
Thus the two-sheeted problem contains both a simple ordinary-oscillator extension and genuine double extensions; the half-line classification contains neither distinction.

**Proof.** Insert \(\nu=\tfrac12\), \(\omega\) scaling, and \(E_n^{\mathrm F}=V_0\rho_{m0}+2\eta\omega(2n+\tfrac32)=V_0\rho_{m0}+\eta\omega(4n+3)\), \(E_n^{\mathrm S}=V_0\rho_{m0}+2\eta\omega(2n+\tfrac12)=V_0\rho_{m0}+\eta\omega(4n+1)\) into (4.14), (4.16). The sets \(\{4n+1\}\) and \(\{4n+3\}\) are disjoint and together exhaust all positive odd integers, so (5.11) holds. The identification of the smooth full-line domain with \((\lambda_{\mathrm{even}},\lambda_{\mathrm{odd}})=(\infty,0)\) follows from (5.10). \(\square\)

---

## 6. The Lorentzian Wheeler–DeWitt constraint

Recall \(\mathcal W_g=-\mathcal E_g+2V\) from (1.6).

### Theorem 6 (absence of point spectrum and zero modes)

Let \(g\in\mathbb R\), \(\rho_\Lambda>0\), \(\rho_{m0}\ge0\), and let \(W\) be any self-adjoint realization of \(\mathcal W_g\) on the two-sheeted domain (using the same Lagrangian boundary classification as in §3). Then
\[
\sigma_{\mathrm{point}}(W)=\varnothing,
\qquad
\ker W=\{0\}.
\tag{6.1}
\]
Moreover,
\[
\sigma(W)=\sigma_{\mathrm{ess}}(W)=\mathbb R.
\tag{6.2}
\]
In particular the Lorentzian Wheeler–DeWitt constraint has no normalizable zero-energy state, independently of the extension choice.

**Proof.** The endpoint classification at \(q=0\) is the same as for \(\mathcal E_g\), since changing the sign of the differential expression multiplies the indicial equation by \(-1\), leaving \(r(r-1)=g\). At \(\pm\infty\), the equation \(\mathcal W_gu=Eu\) reads
\[
u''+\left(\frac{V(q)-E}{\eta}-\frac{g}{q^2}\right)u=0.
\tag{6.3}
\]
For real \(E\) and \(\rho_\Lambda>0\), the leading coefficient at infinity is \(\omega^2q^2>0\). WKB theory gives two oscillatory solutions with amplitude
\[
Q(q)^{-1/4}\sim q^{-1/2},
\tag{6.4}
\]
so their squared moduli behave as \(q^{-1}\) and \(\int_1^R q^{-1}dq=\log R\to\infty\). Neither solution is square-integrable at \(+\infty\) or \(-\infty\), hence no nonzero \(L^2\) solution of (6.3) exists for any real \(E\). Therefore \(\sigma_{\mathrm{point}}(W)=\varnothing\), and in particular every real \(E\), including \(E=0\), has no normalizable eigenfunction.

The essential spectrum is unchanged by boundary conditions at a single finite point: the difference of resolvents of two self-adjoint extensions of the same second-order expression differs by a finite-rank operator (equivalently, the boundary condition acts in a two-dimensional boundary space). Thus it suffices to note that the confining inverted oscillator has
\[
\sigma_{\mathrm{ess}}(\mathcal W_g)=\mathbb R.
\tag{6.5}
\]
This is the standard Weyl theorem for the half-line operator \(-\eta d^2/dq^2\) perturbed by a potential tending to \(+\infty\): for every real \(E\), choose a cutoff packet localized at large \(q_j\to\infty\) in a WKB oscillatory region; the residual in the graph norm tends to zero while the norm remains one, giving \(E\in\sigma_{\mathrm{ess}}\). Since there are no eigenvalues, (6.2) follows. \(\square\)

**Remark 6.1.** For \(\mathcal E_g\), the exact confining spectra of Theorems 2–5 are discrete and depend on the extension. For \(\mathcal W_g\), the sign reversal makes the operator an inverted oscillator at infinity, so every self-adjoint extension has the same purely continuous spectrum \(\mathbb R\) and no normalizable zero mode. The extension ambiguity is nevertheless visible in the domain and in the boundary behavior of generalized eigenfunctions.

---

## 7. Return to the archived divergence-form orderings

Combining (1.2)–(1.3) with Theorems 1–5 yields the full-line analogue of the archived table. Recall
\[
g_\beta=\frac{(2\beta-1)(2\beta-7)}{36},\qquad
\nu_\beta=\frac{|\beta-2|}{3},\qquad \beta>-1.
\]

| ordering \(L^2(a^\beta da)\) | \(\beta\) | \(g_\beta\) | \(\nu_\beta\) | two-sheeted deficiency indices | extension structure | double half-line-Friedrichs ground gap above \(V_0\rho_{m0}\) |
|---|---:|---:|---:|---|---|---:|
| flat \(a\)-measure | \(0\) | \(7/36\) | \(2/3\) | \((2,2)\) | 2×2 Hermitian boundary matrix | \(2\eta\omega(1+\nu)=\frac{10}{3}\eta\omega\) |
| DeWitt \(a^{1/2}da\propto dq\) | \(1/2\) | \(0\) | \(1/2\) | \((2,2)\) | 2×2 Hermitian boundary matrix | \(2\eta\omega(1+\nu)=3\eta\omega\) |
| critical Hardy | \(2\) | \(-1/4\) | \(0\) | \((2,2)\) | logarithmic Hermitian boundary matrix | \(2\eta\omega(1)=2\eta\omega\) |
| limit-point threshold | \(5\) | \(3/4\) | \(1\) | \((0,0)\) | unique, double spectrum | \(2\eta\omega(2)=4\eta\omega\) |
| \(\beta>5\) | \(\beta\) | \(>3/4\) | \((\beta-2)/3>1\) | \((0,0)\) | unique, double spectrum | \(2\eta\omega\bigl(1+\frac{\beta-2}{3}\bigr)\) |

Here \(2\eta\omega=\hbar\sqrt{6\pi G\rho_\Lambda}=\frac{\sqrt3}{2}\hbar\sqrt\Lambda\), so, for example, at \(\beta=\tfrac12\) the double Friedrichs ground gap is \(3\eta\omega=\frac{3\sqrt3}{4}\hbar\sqrt\Lambda\), while the ordinary smooth full-line oscillator lowest level above \(V_0\rho_{m0}\) is \(\eta\omega=\frac{\sqrt3}{4}\hbar\sqrt\Lambda\).

The precise differences from the archived half-line classification are:

1. **Deficiency indices:** \((1,1)\to(2,2)\) for all \(-1<\beta<5\); unchanged \((0,0)\) for \(\beta\ge5\).
2. **Extension parameter space:** one real parameter (a point of \(\mathbb{RP}^1\)) on the half-line versus a two-by-two Hermitian matrix (four real parameters) on the two-sheeted domain, equivalently an unordered pair of real/\(\infty\) scalar boundary parameters plus unitary mixing.
3. **Multiplicity:** every eigenvalue can be simple or double depending on whether the two scalar boundary parameters coincide; at \(\beta\ge5\) the unique extension always has double eigenvalues.
4. **Parity splitting:** in the parity-invariant class \(\mathsf C=\begin{pmatrix}a&b\\b&a\end{pmatrix}\), the even and odd sectors carry independent boundary parameters \(a+b\) and \(a-b\), producing spectral splitting impossible on one half-line.

---

## 8. Deterministic verification

The script `verify.py` (Python 3 with SymPy, mpmath, NumPy/SciPy) performs **164 independent checks** and writes `verify_output.txt` ending in `ALL CHECKS PASSED`.

The checks cover:

1. The archived operator-order map \(g_\beta+1/4=(\beta-2)^2/9\), its minimum \(-1/4\) at \(\beta=2\), and the sharp values at \(\beta=0,\tfrac12,2,5\).
2. The indicial roots \(r_\pm=\frac12\pm\nu\), the exact square-integrability condition \(2r+1>0\), the logarithmic divergence at \(\nu=1\), and the finite integral \(\int_0^1 q(\log q)^2dq=1/4\).
3. Symbolic Wronskian identities on one and two sides, including the logarithmic \(\nu=0\) basis (equations (3.2), (3.3), (3.9)).
4. Isotropy of the boundary form for every Hermitian \(2\times2\) matrix, failure for a non-Hermitian matrix, reality of the eigenvalues, and factorization of the scalar secular determinant.
5. High-precision (80-digit) numerical verification of the confluent-hypergeometric small-\(q\) expansion (4.5)–(4.7) for several real/complex \(a\) and \(\nu\in\{0.25,0.3,0.5,0.75,0.8\}\).
6. Exact verification that the special energies (4.14) and (4.16) give \(\mathsf a(E)=-n\) and \(\mathsf a(E)=\nu-n\), respectively, and that \(\beta(E)=0\) or \(\alpha(E)=0\).
7. Root finding for the generic secular equation (4.12) at \(\nu=0.4,\ \mu=0.7\), with four distinct roots avoiding the special lattices.
8. The critical \(\nu=0\) logarithmic expansion (4.21)–(4.22), including the limiting coefficient at \(\mathsf a=0\), and roots of \(\psi(\mathsf a)+2\gamma=0\) and \(\psi(\mathsf a)+2\gamma=2/\lambda\).
9. Symbolic verification that the Laguerre eigenfunctions \(t^{\nu+1/2}e^{-\omega t^2/2}L_n^{(\nu)}(\omega t^2)\) solve the radial oscillator equation for \(n=0,1,2\) and arbitrary \(\nu\).
10. Parity condition (5.3), the isospectral parity-breaking example (5.8)–(5.9), and the identity \(\{4n+1\}\cup\{4n+3\}=\{2k+1\}\).
11. The finite-difference spectrum of \(-d^2/dx^2+x^2\) on a large interval for two mesh sizes, converging to \(1,3,5,7\) at rate \(O(h^2)\), independently confirming the simple full-line oscillator prediction (5.11).
12. The Lorentzian WKB amplitude \(q^{-1/2}\), the divergent integral \(\int_1^Rq^{-1}dq=\log R\), and the resulting absence of square-integrable real-energy solutions.

---

## 9. Scope, limitations, and relation to archived work

* **Archived inputs.** The classical minisuperspace reduction, the operator-order parameter \(\beta\), the map \(g_\beta=(2\beta-1)(2\beta-7)/36\), the half-line threshold \(g=3/4\), the Laguerre and confluent-hypergeometric formulas on the half-line, and the Lorentzian no-zero-mode conclusion are taken from `results/fractional_general_relativity_findings.tex` and `smy55p1ko/m6/report.md`; they are not claimed as new.
* **New content.** The two-sheeted deficiency-index doubling \((2,2)\), the Hermitian-Lagrangian classification and its diagonalization, the spectral union theorem for coupled extensions, the critical logarithmic secular equation on the two-sheeted domain, the parity/isospectrality results, the simple versus double spectrum at \(g=0\), and the full-line archived-ordering table are the new results proved here.
* **Local \(\alpha=1\) operator only.** This report treats the archived local Wheeler–DeWitt differential expression and its divergence-form orderings. It does not construct a nonlocal Caputo or spectral-fractional quantisation from the archived fractional action \(J_\alpha[q]\); that remains a separate problem. The word “fractional” in the parent programme refers to the surrounding fractional-GR volume, not to a fractional order used in the proofs here.
* **Signed double cover.** The negative \(q\) sheet is a formal two-sheeted extension of the half-line minisuperspace, not a claim that negative \(q=a^{3/2}\) is a classically allowed Lorentzian FLRW region. The result is a rigorous operator-theoretic statement about the two-copy boundary problem; the positive sheet reproduces the archived operator exactly.
* **No physical choice of extension.** We classify all self-adjoint extensions and their spectra. We do not claim that one boundary matrix \(\mathsf C\), one parity breaking, or one extension is physically preferred.
* **Parameter ranges.** Exact Laguerre and confluent-hypergeometric spectra are stated for \(\rho_\Lambda>0\); the deficiency-index theorem holds for \(\rho_\Lambda\ge0\). For \(g<-\tfrac14\) we state the deficiency count but not explicit real-weight Laguerre spectra, since all archived orderings satisfy \(g_\beta\ge-\tfrac14\).
* **Positive versus Lorentzian operator.** The discrete spectra in Theorems 2–5 belong to the positive comparison operator \(\mathcal E_g\). The Lorentzian constraint \(\mathcal W_g\) itself has no point spectrum and spectrum \(\mathbb R\) when \(\rho_\Lambda>0\). We do not claim that a positive-spectrum eigenfunction solves the Lorentzian Wheeler–DeWitt constraint.
* **Classical tools.** Weyl limit-point/limit-circle theory, Friedrichs extension theory, standard Sturm–Liouville compactness, the Kummer connection formula, the digamma expansion, and Laguerre polynomials are classical inputs. No literature-priority claim is made.

---

## 10. Summary formulas

For the two-sheeted signed scale-factor operator
\[
\mathcal E_g=-\eta\frac{d^2}{dq^2}+\eta\frac{g}{q^2}
+V_0(\rho_\Lambda q^2+\rho_{m0})
\quad\text{on }L^2(\mathbb R),\quad C_c^\infty(\mathbb R\setminus\{0\}),
\]
with \(\nu=\sqrt{g+\tfrac14}\) when \(g\ge-\tfrac14\) and \(\omega=\sqrt{V_0\rho_\Lambda/\eta}\):

\[
\boxed{\;
(n_+,n_-)=
\begin{cases}
(2,2),&g<\frac34,\\
(0,0),&g\ge\frac34.
\end{cases}
\;}
\]

For \(0<\nu<1\), with \(\alpha(E),\beta(E)\) as in (4.7) and Hermitian boundary matrix \(\mathsf C\),
\[
\boxed{\;
\det\bigl(\beta(E)I_2-\alpha(E)\mathsf C\bigr)=0,
\qquad
\mu=\lambda\omega^\nu,\quad
\frac{\Gamma(\nu)}{\Gamma(\mathsf a(E))}
-\mu\frac{\Gamma(-\nu)}{\Gamma(\mathsf a(E)-\nu)}=0,
\;}
\]
and the two distinguished scalar sequences are
\[
\boxed{\;
E_n^{\mathrm F}=V_0\rho_{m0}+2\eta\omega(2n+1+\nu),
\qquad
E_n^{\mathrm S}=V_0\rho_{m0}+2\eta\omega(2n+1-\nu).
\;}
\]
At \(g=0\), \(\nu=\tfrac12\), the smooth full-line oscillator has the simple spectrum
\[
\boxed{\;V_0\rho_{m0}+\eta\omega(2k+1),\quad k=0,1,2,\ldots\;}
\]
whereas the double half-line-Friedrichs extension has
\[
\boxed{\;V_0\rho_{m0}+\eta\omega(4n+3)\quad\text{with multiplicity }2.\;}
\]
For the Lorentzian constraint \(\mathcal W_g=-\mathcal E_g+2V\) and \(\rho_\Lambda>0\),
\[
\boxed{\;\sigma(\mathcal W_g)=\sigma_{\mathrm{ess}}(\mathcal W_g)=\mathbb R,
\qquad \sigma_{\mathrm{point}}(\mathcal W_g)=\varnothing,
\qquad \ker\mathcal W_g=\{0\}.\;}
\]
