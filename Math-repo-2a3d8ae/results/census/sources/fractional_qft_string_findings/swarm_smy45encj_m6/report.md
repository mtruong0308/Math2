# Fractional supercharges on the circle: exact N=2 model, index rigidity, and no-go for fractional spin/statistics

**Scope.** This note studies a completely explicit worldline (0+1-dimensional) model: the spectral fractional Dirac operator on a spatial circle with a reflection grading, together with its odd multiplication deformations. Everything below is a theorem or an explicit finite-dimensional/lattice computation for the stated operators; no claim is made that this is a replacement for local quantum field theory or string theory. The only QFT/string-theory content is structural: the model is the worldline supersymmetric quantum mechanics of a fractional Dirac operator, and the last sections state precisely which local-superalgebra and spin/statistics interpretations are obstructed.

**Output files.** `verify.py`, `verification_output.txt` (143 numerical/symbolic checks, all passed).

---

## 1. Definitions and conventions

Let \(\mathbb T=\mathbb R/(2\pi\mathbb Z)\) and
\[
H=L^2\!\left(\mathbb T,\frac{dx}{2\pi}\right),\qquad e_n(x)=e^{inx}\quad(n\in\mathbb Z),
\]
so \((e_n)\) is an orthonormal basis. Let \(D=-i\partial_x\), so \(De_n=ne_n\). Let \(P_0\) be the orthogonal projection onto \(e_0\) and define the sign (Hilbert-transform) operator
\[
J e_0=0,\qquad J e_n=\operatorname{sgn}(n)e_n\quad(n\ne0).
\]
Then \(J\) is bounded self-adjoint, \(J^2=1-P_0\). For \(s>0\) define the **fractional Dirac operator**
\[
D_s:=J|D|^s,\qquad D_se_n=\operatorname{sgn}(n)|n|^s e_n\quad(n\ne0),\qquad D_se_0=0,
\]
with domain \(H^s(\mathbb T)=\{u=\sum \hat u(n)e_n:\sum |n|^{2s}|\hat u(n)|^2<\infty\}\). Let
\[
H_s:=D_s^2=|D|^{2s}=(-\Delta)^s|_{\text{zero mode removed}},\qquad -\Delta=-\partial_x^2,
\]
where on constants \(H_s=0\). Thus \(H_se_n=|n|^{2s}e_n\), and \(H_s\) is the standard spectral fractional Laplacian on the circle (the bosonic operator already used in `results/fractional_operator_spectral_theory_findings.tex`, Part VIII; its Fourier definition is recalled here to fix normalization). Let \(R\) be reflection:
\[
(Re_n)=e_{-n}\qquad(n\in\mathbb Z).
\]
Then \(R^2=1\), \(R=R^*\), \(RJ=-JR\), and hence, for all \(s>0\),
\[
R D_s R=-D_s,\qquad R H_s=H_sR.
\]
For \(s=1\), \(D_1=D\); for odd positive integer \(s\), \(D_s=D^s\); for even positive integer \(s\), \(D_s=J|D|^s=JD^s\) is nonlocal, while \(H_s=D^{2s}\) is local.

**Relation to the repository's fractional Hodge–de Rham complex (non-duplication statement).** In `results/fractional_differential_geometry_findings.tex`, Part I, eq. (4.1), the fractional exterior derivative on \(S^1\) is \(d^{(s)}e^{imx}=im|m|^{s-1}e^{imx}\,dx\). Under the identification of 1-forms \(\alpha(x)\,dx\) with functions \(\alpha(x)\) (the Hodge-star identification on \(S^1\)); write \(\iota(\alpha(x)\,dx)=\alpha(x)\). Then \(\iota\,d^{(s)}f=iD_s f\). Thus our scalar \(D_s\) is, up to the factor \(i\), the scalar block of that fractional de Rham complex, and its bosonic square \(H_s\) and the fractional Laplacian spectrum are the same as in Part I of that volume and Part VIII of `results/fractional_operator_spectral_theory_findings.tex`. The difference is the **grading**: Part I grades \(\Omega^\bullet(S^1)\) by form degree, for which the total fractional de Rham operator \(D_s^{\rm dR}=d^{(s)}+\delta^{(s)}\) has a two-dimensional kernel \(\mathcal H^0\oplus\mathcal H^1\) and supertrace \(\chi(S^1)=0\) (Part I, Theorem 3.4); here we grade scalar functions by reflection \(R\), for which \(D_s\) is odd, its kernel is one-dimensional (the constants, even) and the supertrace is \(1\) (Theorem 2 below). Part I already proves a general graded-Leibniz no-go (Theorem 2.1 and Corollary 2.2); our Proposition 11 is the scalar Fourier-multiplier special case and is included only for self-containedness. The reflection-graded model, its odd deformation rigidity, the second-order shift, the finite odd-cycle/even-cycle results, the local-square-root classification and the spin/statistics statements are not in Part I.

All operator domains below are \(H^s(\mathbb T)\) unless explicitly stated. Because \(H_s\) has compact resolvent and multiplication by a smooth function is \(D_s\)-relatively compact in one space dimension, all perturbations \(D_s+M_f\) below are self-adjoint with compact resolvent.

---

## 2. The exact N=2 fractional supersymmetric model

At \(s=1\), \(D_1=D=-i\partial_x\) and \(H_1=-\Delta\), so the model reduces to the standard free N=2 superparticle on \(S^1\) with reflection grading; this \(s=1\) endpoint is classical background. The fractional family \(s\ne1\) and its index/deformation structure are what is new here.

### Theorem 1 (fractional superalgebra)

For every \(s>0\) put
\[
Q_1:=D_s,\qquad Q_2:=iRD_s.
\]
Then \(Q_1,Q_2\) are self-adjoint, and on \(H\):
\[
\{Q_a,Q_b\}=2\delta_{ab}H_s\quad(a,b\in\{1,2\}),\qquad
\{Q_a,R\}=0,\qquad [Q_a,H_s]=0.
\]
Moreover the complex supercharge
\[
\mathcal Q:=\frac{Q_1+iQ_2}{\sqrt2}=\frac{(1-R)D_s}{\sqrt2}
\]
satisfies
\[
\mathcal Q^2=0,\qquad \{\mathcal Q,\mathcal Q^*\}=2H_s,\qquad [\mathcal Q,H_s]=0.
\]

**Proof.** Self-adjointness of \(Q_1\) is immediate from the real multiplier \(\operatorname{sgn}(n)|n|^s\). Since \(R=R^*\) and \(RD_s=-D_sR\),
\[
Q_2^*=(iRD_s)^*=-iD_sR=iRD_s=Q_2.
\]
Also \(Q_2^2=(iRD_s)^2=-RD_sRD_s=D_s^2=H_s\), and
\[
Q_1Q_2+Q_2Q_1=iD_sRD_s+iRD_s^2
 =i(-RD_s)D_s+iRD_s^2=0.
\]
Next, \(RQ_1R=-Q_1\) and \(RQ_2R=iR(RD_s)R=iD_sR=-iRD_s=-Q_2\). Finally,
since \(D_sR=-RD_s\), \(D_s(1-R)=(1+R)D_s\), so
\[
\mathcal Q^2=\frac12(1-R)D_s(1-R)D_s
 =\frac12(1-R)(1+R)D_s^2=0,
\]
and the anticommutator identity is the standard consequence of the two real supercharges. \(\square\)

**Remark (ordinary N=2, not fractional-order SUSY).** The algebra is the ordinary N=2 worldline supersymmetry algebra; the parameter \(s\) changes the *differential order* of the supercharge, not the order of the grading. This is unrelated to paragrassmann “fractional supersymmetry of order \(F\)” (Section 6).

### Theorem 2 (spectrum, parity pairing, Witten index)

Put
\[
e_n^\pm:=\frac{e_n\pm e_{-n}}{\sqrt2}\quad(n\ge1),\qquad e_0^+:=e_0.
\]
Then \(Re_n^\pm=\pm e_n^\pm\), \(Re_0^+=e_0^+\), and for \(n\ge1\)
\[
Q_1e_n^+=n^s e_n^-,\quad Q_1e_n^-=n^s e_n^+,
\]
\[
Q_2e_n^+=-i\,n^s e_n^-,\quad Q_2e_n^-=i\,n^s e_n^+.
\]
The spectrum of \(H_s\) is
\[
\sigma(H_s)=\{0\}\cup\{n^{2s}:n=1,2,\dots\},
\]
with \(\ker H_s=\mathbb C e_0^+\) one-dimensional (even) and each \(n^{2s}\) (\(n\ge1\)) of multiplicity two, with one even and one odd eigenvector. The Witten supertrace is independent of \(\beta>0\) and \(s>0\):
\[
\operatorname{Tr}\!\left(R\,e^{-\beta H_s}\right)=1.
\]
Consequently the graded index is
\[
\operatorname{ind}(Q_1):=\dim\ker(Q_1|_{H_{\rm even}})-\dim\ker(Q_1|_{H_{\rm odd}})=1,
\]
supersymmetry is unbroken, and \(H_s\) has the unique ground state \(e_0\) with energy \(0\).

**Proof.** The formulas for \(Q_ae_n^\pm\) follow by applying \(D_s\) to \(e_n\) and \(e_{-n}\), using \(\operatorname{sgn}(-n)|-n|^s=-\operatorname{sgn}(n)|n|^s\). The eigenvalues of \(H_s\) and their multiplicities follow immediately. For the supertrace, \(H_s\) has discrete spectrum with eigenvalues \(n^{2s}\) and \(e^{-\beta H_s}\) is trace class. On each two-dimensional span \(\{e_n^+,e_n^-\}\) (\(n\ge1\)), \(R\) exchanges the two basis vectors and has zero diagonal, so
\[
\operatorname{Tr}\!\left(R\,e^{-\beta H_s}\big|_{\operatorname{span}\{e_n^+,e_n^-\}}\right)=0.
\]
The zero mode \(e_0^+\) contributes \(e^{0}\cdot(+1)=1\). Hence the total trace is \(1\). The graded kernel dimension equals the \(\beta\to\infty\) limit of the supertrace because zero modes contribute with weight \(1\) and all nonzero energy pairs contribute zero for every \(\beta\); hence it is \(1\). \(\square\)

**Corollary 3 (equivariant index).** Let \(U_\theta e_n=e^{in\theta}e_n\) be rotation by \(\theta\in\mathbb R/2\pi\mathbb Z\). Then
\[
\operatorname{Tr}\!\left(R\,U_\theta\,e^{-\beta H_s}\right)=1
\]
for every \(\beta>0\), \(s>0\), and \(\theta\in\mathbb R/2\pi\mathbb Z\).

**Proof.** On \(\operatorname{span}\{e_n,e_{-n}\}\), \(n\ge1\), the operator \(RU_\theta\) maps \(e_n\mapsto e^{in\theta}e_{-n}\) and \(e_{-n}\mapsto e^{-in\theta}e_n\), so its \(2\times2\) matrix has zero diagonal; all nonzero pairs cancel. The zero mode contributes \(1\). \(\square\)

### Theorem 4 (partition function and its high-temperature asymptotic)

For \(\beta>0\) and \(s>0\),
\[
Z_s(\beta):=\operatorname{Tr}e^{-\beta H_s}
 =1+2\sum_{n=1}^{\infty}e^{-\beta n^{2s}}.
\]
As \(\beta\downarrow0\),
\[
Z_s(\beta)
 =2\Gamma\!\left(1+\frac{1}{2s}\right)\beta^{-1/(2s)}
  +2\sum_{k=1}^{K}\frac{(-1)^k}{k!}\,\zeta_R(-2sk)\,\beta^k
  +O(\beta^{K+1}),
\]
where \(\zeta_R\) is the Riemann zeta function (analytically continued). In particular,
\[
Z_s(\beta)\sim 2\Gamma\!\left(1+\frac{1}{2s}\right)\beta^{-1/(2s)}
\qquad(\beta\downarrow0).
\]
At \(s=1/2\), \(Z_{1/2}(\beta)=1+2/(e^\beta-1)=\coth(\beta/2)\). At \(s=1\),
\(Z_1(\beta)=\sqrt{\pi/\beta}\sum_{m\in\mathbb Z}e^{-\pi^2m^2/\beta}\) (Poisson summation), so all power corrections with integer powers vanish. The leading asymptotic term is the \(n=1\) scalar case of `results/fractional_differential_geometry_findings.tex`, Part I, Theorem 3.1(3.10); the exact Mellin expansion with Riemann-zeta coefficients is a short refinement included here for completeness, not a new spectral theorem.

**Proof.** The Mellin representation for \(\Re z>1/(2s)\) is
\[
\sum_{n\ge1}e^{-\beta n^{2s}}
 =\frac{1}{2\pi i}\int_{\Re z=c}\Gamma(z)\beta^{-z}\zeta_R(2sz)\,dz .
\]
The poles to the right of the shifted contour are at \(z=1/(2s)\), \(z=0\), and \(z=-1,-2,\dots\). At \(z=1/(2s)\), \(\zeta_R(2sz)\) has residue \(1/(2s)\), so the residue of the integrand is
\[
\Gamma\!\left(\frac{1}{2s}\right)\beta^{-1/(2s)}\frac{1}{2s}
 =\Gamma\!\left(1+\frac{1}{2s}\right)\beta^{-1/(2s)}.
\]
At \(z=0\), the residue is \(\zeta_R(0)=-1/2\); multiplying by \(2\) and adding the \(1\) in \(Z_s\) cancels the constant term. At \(z=-k\) (\(k\ge1\)), the residue of \(\Gamma\) is \((-1)^k/k!\), and the value is \(\zeta_R(-2sk)\), giving the displayed coefficients. \(\square\)

**Spectral dimension (a spectral exponent, not a geometric dimension).** The leading heat-trace law is
\[
\operatorname{Tr}e^{-\beta H_s}\sim 2\Gamma\!\left(1+\frac1{2s}\right)\beta^{-1/(2s)}.
\]
Thus the spectral dimension is \(d_s=1/s\). Equivalently, the counting function is exactly
\[
N_s(\Lambda):=\#\{\text{eigenvalues of }H_s\le\Lambda\}
 =1+2\left\lfloor \Lambda^{1/(2s)}\right\rfloor
 \sim 2\Lambda^{1/(2s)}\qquad(\Lambda\to\infty).
\]
For \(s=1/2\), for instance, \(d_s=2\) although the underlying space is one-dimensional; this is a density-of-states exponent, not a change of spacetime dimension and not a “fractional dimension” in the sense of fractal geometry.

### Theorem 5 (spectral zeta function and determinant)

Let \(\zeta_{H_s}(z):=\operatorname{Tr}'H_s^{-z}=\sum_{n\ne0}|n|^{-2sz}\) for \(\Re z>1/(2s)\). Then
\[
\zeta_{H_s}(z)=2\zeta_R(2sz),
\]
and by analytic continuation
\[
\zeta_{H_s}(0)=-1,\qquad
\zeta_{H_s}'(0)=-2s\log(2\pi),\qquad
\det\nolimits_{\zeta}H_s:=e^{-\zeta_{H_s}'(0)}=(2\pi)^{2s}.
\]
On a circle of circumference \(L\), with eigenvalues \((2\pi n/L)^{2s}\), the corresponding formula is
\[
\det\nolimits_{\zeta}H_s^{(L)}=L^{2s}.
\]
In particular, in this spectral-zeta sense \(\det_{\zeta}(H_1^s)=(\det_{\zeta}H_1)^s\): there is no multiplicative anomaly for a pure power on the circle.

**Proof.** The equality \(\zeta_{H_s}(z)=2\zeta_R(2sz)\) is immediate from \(H_se_n=|n|^{2s}e_n\). Using \(\zeta_R(0)=-1/2\) and \(\zeta_R'(0)=-\frac12\log(2\pi)\) gives the values at \(0\). For circumference \(L\), \(\zeta_s(z)=2(L/2\pi)^{2sz}\zeta_R(2sz)\), hence \(\zeta_s(0)=-1\) and \(\zeta_s'(0)=-2s\log L\). \(\square\)

---

## 3. Odd deformations: index rigidity versus gauge equivalence

Let \(f\in C^\infty(\mathbb T,\mathbb R)\) be **odd**:
\[
f(-x)=-f(x).
\]
Let \(M_f\) denote multiplication by \(f\). Then \(RM_fR=M_{f(-\,\cdot)}=-M_f\). Define
\[
Q_{1,s,f}:=D_s+M_f,\qquad Q_{2,s,f}:=iR\,Q_{1,s,f},\qquad H_{s,f}:=Q_{1,s,f}^2.
\]
(Because \(f\) is smooth and real, \(Q_{1,s,f}\) is self-adjoint on \(H^s(\mathbb T)\) with compact resolvent, and \(R Q_{1,s,f}R=-Q_{1,s,f}\).)

### Theorem 6 (index rigidity under odd deformations)

For every \(s>0\) and every real smooth odd \(f\),
\[
\{Q_{a,s,f},Q_{b,s,f}\}=2\delta_{ab}H_{s,f},\qquad
\{Q_{a,s,f},R\}=0,\qquad [Q_{a,s,f},H_{s,f}]=0,
\]
and
\[
\operatorname{Tr}\!\left(R\,e^{-\beta H_{s,f}}\right)=1
\quad\text{for all }\beta>0.
\]
Thus
\[
\dim\ker(Q_{1,s,f}|_{H_{\rm even}})
-\dim\ker(Q_{1,s,f}|_{H_{\rm odd}})=1.
\]
In particular, for every odd smooth \(f\) there is at least one even zero mode, and supersymmetry is unbroken for every \(s>0\).

**Proof.** The algebra identities are the same as in Theorem 1, using \(RD_sR=-D_s\) and \(RM_fR=-M_f\). To prove the index statement, consider the continuous family
\[
Q(t):=D_s+tM_f,\qquad 0\le t\le1.
\]
Each \(Q(t)\) is self-adjoint, odd under \(R\), and has compact resolvent. Its nonzero eigenvalues are paired: if \(Q(t)u=\lambda u\) with \(\lambda\ne0\), then \(Q(t)(Ru)=-\lambda(Ru)\), and \(Ru\) is orthogonal to \(u\) because \(Q(t)\) is self-adjoint with distinct eigenvalues. Therefore only zero modes contribute to \(\operatorname{Tr}(R e^{-\beta Q(t)^2})\), and
\[
\operatorname{Tr}\!\left(R\,e^{-\beta Q(t)^2}\right)
 =\dim\ker(Q(t)|_{H_{\rm even}})
 -\dim\ker(Q(t)|_{H_{\rm odd}})\in\mathbb Z .
\]
For fixed \(\beta>0\) this trace is continuous in \(t\) (Duhamel/heat-kernel estimate; equivalently, local constancy of the graded index of an odd self-adjoint Fredholm family with compact resolvent). An integer-valued continuous function is constant. At \(t=0\), Theorem 2 gives value \(1\). Hence the value is \(1\) for all \(t\in[0,1]\), in particular at \(t=1\). \(\square\)

### Theorem 7 (the \(s=1\) case is pure gauge; \(s\ne1\) is not)

(i) For \(s=1\) and every real smooth odd \(f\), there is a periodic smooth function \(\phi\) with \(\phi'=-f\), and
\[
Q_{1,1,f}=e^{i\phi}D\,e^{-i\phi},\qquad
\sigma(Q_{1,1,f})=\mathbb Z,\qquad
\sigma(H_{1,f})=\{n^2:n=0,1,2,\dots\},
\]
with zero mode \(\psi_0=e^{i\phi}\) (and \(e^{i\phi}\) is even because \(\phi\) may be chosen even). Thus the odd deformation at \(s=1\) is a unitary gauge transformation.

(ii) For \(f=a\sin x\) and any \(s>0\), let \(E_1(a)\) be either eigenvalue of \(H_{s,f}\) bifurcating from the double eigenvalue \(1\) of \(H_s\) at \(a=0\). Then
\[
E_1(a)=1+a^2\,\frac{2^s-2}{2(2^s-1)}+O(a^4)
\qquad(a\to0).
\]
(There is no \(a\)-linear term because \(P H_1P=0\) on \(\operatorname{span}\{e_1,e_{-1}\}\), and no odd term because translation by \(\pi\) maps \(a\) to \(-a\).) The coefficient \(c_2(s):=(2^s-2)/(2(2^s-1))\) vanishes if and only if \(s=1\). Hence for every \(s\ne1\), \(H_{s,a\sin x}\) is not isospectral to \(H_s\), and \(Q_{1,s,a\sin x}\) is not unitarily equivalent to \(D_s\), although by Theorem 6 the zero mode and index \(1\) persist.

**Proof.** (i) Since \(f\) is odd, \(\int_{-\pi}^{\pi}f=0\); define \(\phi(x)=-\int_0^x f(t)\,dt\). Then \(\phi\) is \(2\pi\)-periodic and even (up to an additive constant), and
\[
e^{i\phi}De^{-i\phi}=D-\phi'=D+f.
\]
Thus \(Q_{1,1,f}\) is unitarily equivalent to \(D\). Its zero mode is \(e^{i\phi}\).

(ii) Put \(H_0=D_s^2\), \(H_1=\{D_s,M_{\sin x}\}\), \(H_2=M_{\sin x}^2\). On the degenerate pair \(P=\operatorname{span}\{e_1,e_{-1}\}\), \(P H_0P=I_2\), and \(P H_1P=0\). The second-order Kato effective operator is
\[
H_{\rm eff}^{(2)}=P H_2P-P H_1 Q(H_0-I)^{-1}Q H_1P,
\]
where \(Q=I-P\). Only the intermediate modes \(e_0,e_{\pm2}\) contribute; a direct computation gives
\[
H_{\rm eff}^{(2)}=\frac{2^s-2}{2(2^s-1)}\,I_2.
\]
This yields the formula for \(E_1(a)\). The coefficient vanishes iff \(2^s=2\), i.e. \(s=1\). \(\square\)

**Remark (what index rigidity does and does not say).** Theorem 6 says the *graded* index and existence of an even zero mode survive every odd deformation, including nonlocal fractional \(D_s\). Theorem 7 shows that for \(s\ne1\) the *excited spectrum* still moves: the zero-mode protection is topological/graded, not a gauge symmetry. For \(s=1\) the entire Hamiltonian is gauge equivalent to the free one; for \(s\ne1\) this fails at order \(a^2\).

---

## 4. Finite odd-cycle lattice model and an even-cycle obstruction

For \(N=2M+1\) odd, let \(V_N=\mathbb C^N\) with sites \(j\in\mathbb Z/N\mathbb Z\), and let \(L_N\) be the nearest-neighbor cycle graph Laplacian:
\[
(L_Nu)(j)=2u(j)-u(j+1)-u(j-1).
\]
Its Fourier eigenvectors \(e_k(j)=e^{2\pi ikj/N}\) (\(k=0,\dots,N-1\)) have eigenvalues
\[
\lambda_k=4\sin^2\!\left(\frac{\pi k}{N}\right),\qquad
0=\lambda_0<\lambda_1=\lambda_{N-1}<\cdots<\lambda_M=\lambda_{M+1}.
\]
Let \(R\) be the reflection \(e_k\mapsto e_{N-k}\). The spectrum formula, the trace \(Z_{N,s}\), and the determinant identity \(\det'((L_N)^s)=N^{2s}\) below are the cycle specialization \(n=\tau(C_N)=N\) of the repository's fractional matrix–tree theorem (`results/fractional_differential_geometry_findings.tex`, Part V, Theorem 3.6) and its finite-graph spectral theory; they are recalled here to state the new graded square-root/index statement. The new content of Theorem 8 is the odd self-adjoint square root \(Q_s^{(N)}\) of \((L_N)^s\) and the reflection-graded supertrace/index; Proposition 9 is the even-cycle obstruction.

### Theorem 8 (exact finite-dimensional fractional SUSY on an odd cycle)

Let \(N=2M+1\), \(s>0\). Define \(Q_s^{(N)}\) by
\[
Q_s^{(N)}e_k=\varepsilon_k\lambda_k^{s/2}e_k,\qquad
\varepsilon_0=0,\quad \varepsilon_k=+1\ (1\le k\le M),\quad
\varepsilon_{N-k}=-1\ (1\le k\le M).
\]
Then \(Q_s^{(N)}\) is self-adjoint, \(R Q_s^{(N)}R=-Q_s^{(N)}\), and
\[
(Q_s^{(N)})^2=(L_N)^s,\qquad
\operatorname{Tr}\!\left(R\,e^{-\beta (Q_s^{(N)})^2}\right)=1
\quad(\beta>0).
\]
Moreover
\[
Z_{N,s}(\beta)=1+2\sum_{k=1}^{M}e^{-\beta\lambda_k^s},
\]
and the nonzero-spectrum determinant is exact:
\[
\prod_{k=1}^{N-1}\lambda_k=N^2,\qquad
\det\nolimits'\big((L_N)^s\big)=\prod_{k=1}^{N-1}\lambda_k^s=N^{2s}.
\]
(The identity \(\prod_{k=1}^{N-1}\lambda_k=N^2\) is the Matrix-Tree theorem for the cycle \(C_N\), whose number of spanning trees is \(N\); it also follows from \(\prod_{k=1}^{N-1}4\sin^2(\pi k/N)=N^2\).)

**Proof.** The only \(R\)-fixed Fourier mode is \(k=0\) because \(N\) is odd; all other modes occur in pairs \(k,N-k\) with equal \(\lambda_k\), and the signs \(\varepsilon_{N-k}=-\varepsilon_k\) make \(Q_s^{(N)}\) odd under \(R\). Its square is diagonal with entries \(\lambda_k^s\), hence equals \((L_N)^s\). The trace computation is identical to Theorem 2: every nonzero pair contributes zero to the \(R\)-weighted trace, and the zero mode contributes \(1\). The determinant identity is the Matrix-Tree theorem. \(\square\)

### Proposition 9 (even-cycle obstruction)

Let \(N\) be even and suppose \(Q\) is a self-adjoint operator on \(V_N\) satisfying
\[
Q^2=(L_N)^s,\qquad RQR=-Q.
\]
Then no such \(Q\) exists with \(Q^2\) equal to the full \((L_N)^s\) (including the \(k=N/2\) mode). Indeed, the mode \(k=N/2\) is \(R\)-fixed (\(Re_{N/2}=e_{N/2}\)) and its eigenvalue \(\lambda_{N/2}=4\) is simple. Since \(Q\) commutes with \(Q^2=(L_N)^s\), it preserves this one-dimensional eigenspace; being odd under \(R\) forces \(Q=0\) on it, contradicting \(Q^2=4^s>0\).

Thus odd \(N\) is the natural finite lattice regularization of the graded fractional supercharge; even \(N\) has a reflection-even unpaired mode that obstructs the odd square root.

---

## 5. Locality, super-derivations and no-go statements

### Proposition 10 (differential-order classification)

(i) For \(s>0\), \(D_s\) is a differential operator on \(\mathbb T\) if and only if \(s\) is a positive odd integer; then \(D_s=D^s=(-i\partial_x)^s\).

(ii) \(H_s=|D|^{2s}\) is a differential operator if and only if \(s\) is a positive integer; then \(H_s=(-\Delta)^s\).

(iii) For \(s\) not an odd positive integer and any nonzero real \(f\in C^\infty(\mathbb T)\), the cross term in
\[
(D_s+M_f)^2=D_s^2+\{D_s,M_f\}+M_f^2
\]
is nonlocal: its distribution kernel is not supported on the diagonal. For \(s\) an odd positive integer, \(H_{s,f}\) is a differential operator of order \(2s\). For \(s\) an even positive integer, \(Q_{1,s,f}\) is nonlocal for every \(f\), and \(H_{s,f}\) is nonlocal for every nonzero \(f\), even though \(H_{s,0}\) is local.

**Proof.** A translation-invariant operator on \(\mathbb T\) is a differential operator of finite order iff its Fourier multiplier is a polynomial in \(n\). The multiplier of \(D_s\) is \(p_s(n)=\operatorname{sgn}(n)|n|^s\). For \(n\ge1\), \(p_s(n)=n^s\); for \(n\le-1\), \(p_s(n)=-|n|^s\). This is a polynomial exactly when \(s\) is an odd positive integer; then it is \(n^s\). The multiplier of \(H_s\) is \(|n|^{2s}\), a polynomial exactly when \(2s\) is a nonnegative even integer, i.e. \(s\in\mathbb N\). For the cross term, the principal symbol of \(D_s\) is \(\operatorname{sgn}(\xi)|\xi|^s\) and that of \(\{D_s,M_f\}\) is \(2f(x)\operatorname{sgn}(\xi)|\xi|^s\), which is not a polynomial symbol when \(s\) is not an odd integer and \(f\not\equiv0\) (the symbol is nonzero on an open set where \(f\ne0\)); hence the operator is not differential. \(\square\)

### Proposition 11 (no fractional translation-invariant derivation; scalar special case of repository Part I)

Let \(s>0\). The only \(s\) for which the Fourier multiplier \(D_s\) satisfies the derivation (Leibniz) rule
\[
D_s(fg)=(D_sf)g+f(D_sg)
\quad\text{for all }f,g\in C^\infty(\mathbb T)
\]
is \(s=1\). Consequently, for \(s\ne1\), neither \(Q_1=D_s\) nor \(Q_2=iRD_s\) can be the generator of an infinitesimal supersymmetry transformation on local fields; the relation \(Q^2=H_s\) is a spectral pairing on the single-particle Hilbert space, not a local super-Poincaré or super-Einstein algebra. In \(d\ge2\) spacetime dimensions a supercharge must carry a spinor index under \(\mathrm{Spin}(d-1,1)\); the scalar pseudodifferential multipliers \(D_s\) carry no spinor index. **Attribution:** this Leibniz obstruction is already established in greater generality in `results/fractional_differential_geometry_findings.tex`, Part I, Theorem 2.1 and Corollary 2.2; the Fourier proof below is a one-line scalar special case included for self-containedness, not a new result.

**Proof.** Apply the would-be Leibniz rule to \(f=e^{ix}\), \(g=e^{ix}\). The left side is
\[
D_s(e^{2ix})=\operatorname{sgn}(2)|2|^s e^{2ix}=2^s e^{2ix},
\]
while the right side is
\[
(D_se^{ix})e^{ix}+e^{ix}(D_se^{ix})=e^{2ix}+e^{2ix}=2e^{2ix}.
\]
Thus \(2^s=2\), so \(s=1\). (For \(s=1\) the ordinary derivation rule holds.) \(\square\)

### Proposition 12 (no translation-invariant local odd square root of an even-order local power)

Let \(m\ge1\), \(H_m:=|D|^{2m}=(-\Delta)^m\). A translation-invariant self-adjoint Fourier multiplier \(Q\) with \(Q^2=H_m\) and \(RQR=-Q\) has multiplier \(q(n)\) satisfying \(q(n)^2=|n|^{2m}\) and \(q(-n)=-q(n)\). Hence \(q(n)=\pm|n|^m\) for \(n\ne0\), and oddness fixes
\[
q(n)=\operatorname{sgn}(n)|n|^m.
\]
This is a polynomial exactly when \(m\) is odd; for odd \(m\), \(q(n)=n^m\) and \(Q=D^m\) is local of order \(m\). For even \(m\), the unique choice is \(Q=D_m=\operatorname{sgn}(D)|D|^m\), which is nonlocal; the local operator \(H_m\) has no translation-invariant local odd square root. (At the forced value \(D_m\), one has the N=2 algebra of Theorem 1 with \(s=m\).)

**Remark (relation to higher-derivative SUSY).** For odd \(m\ge3\), \(Q=D^m\) is a higher-order differential supercharge and \(H=D^{2m}\) is a higher-derivative Hamiltonian. Higher-derivative supercharges and the regularization dependence of the Witten index were discussed by Niemi and Wijewardhana (1984); in our free circle model the index remains \(1\). For noninteger \(s\), even \(H_s\) is nonlocal, so there is no local action in the usual sense.

**Consequence for proposed fractional supersymmetric QFT or worldsheet actions.** A local super-Poincaré (or super-Virasoro) algebra is generated by supercharges that act on local fields as odd derivations and carry the appropriate spinor/vector indices. Proposition 11 shows that a scalar translation-invariant fractional multiplier \(D_s\) cannot be such a derivation for \(s\ne1\); Proposition 12 shows that even when the bosonic Hamiltonian is local, an odd local scalar square root exists only for odd integer order. Therefore a proposal that promotes the derivative in a supercharge or supercurrent to a noninteger fractional power must either (a) accept that the resulting object is not a generator of local symmetry transformations (it is at most a kinematical spectral pairing of the type constructed here), or (b) replace locality by a nonlocal structure whose Jacobi/derivation identities and stress-tensor/Ward identities must be checked independently. The model of Sections 2–4 realizes option (a) exactly on the worldline; it gives no local fractional super-Poincaré algebra in any spacetime dimension.

---

## 6. Fractional calculus versus fractional spin and fractional statistics

The word “fractional” occurs in several mathematically unrelated contexts. The following statements are exact for the scalar fractional operators above.

### Proposition 13 (rotation spin is unchanged)

On \(\mathbb R^d\), the scalar spectral fractional Laplacian \(H_s=(-\Delta)^s\) has Fourier symbol \(|p|^{2s}\), a function of \(|p|^2\) only. Hence it commutes with all spatial rotations \(SO(d)\) and acts as the identity on internal spinor/vector indices:
\[
H_s\ \text{is a scalar operator};\qquad [H_s,J_{ij}]=0
\]
for the angular-momentum generators \(J_{ij}=x_i\partial_j-x_j\partial_i\). It therefore cannot change a scalar field into a field of fractional spin, nor can it supply a spin-\(1/2\) supercharge in a spacetime supersymmetry algebra. Fractional spin in \(2+1\) dimensions (anyons) arises from infinite-dimensional representations of the universal cover of the Lorentz group and/or from coupling to a Chern-Simons gauge field, independently of the differential order \(s\); see Plyushchay (1996) for the group-theoretical construction.

### Proposition 14 (exchange statistics is not changed by a scalar fractional kinetic term)

Consider \(N\) identical particles in \(\mathbb R^2\) with the free fractional Hamiltonian
\[
H_s^{(N)}=\sum_{i=1}^N(-\Delta_{x_i})^s
\]
(acting on scalar wavefunctions). It commutes with every permutation \(P_{ij}\) of the particle labels. On the bosonic/fermionic subspaces \(L^2_{\rm sym}(\mathbb R^{2N})\), \(L^2_{\rm anti}(\mathbb R^{2N})\), the exchange operator has eigenvalues \(+1\) and \(-1\), independently of \(s\). In the centre-of-mass frame the relative two-body operator is a function of the relative momentum \(|k|^2\), hence commutes with rotations and preserves the integer angular-momentum sectors \(l\in\mathbb Z\) of single-valued functions; for a relative wavefunction \(e^{il\theta}\), exchange \(\theta\mapsto\theta+\pi\) gives the phase \(e^{il\pi}=(-1)^l\), independent of \(s\).

Anyonic exchange phase \(e^{i\pi\alpha}\) with \(\alpha\notin\mathbb Z\) requires a nontrivial flat \(U(1)\) connection (holonomy) on the configuration space of ordered points, i.e. the braid group \(B_N\) rather than the permutation group \(S_N\), or equivalently a twisted boundary condition
\[
\psi(\theta+2\pi)=e^{2\pi i\alpha}\psi(\theta)
\]
in the relative coordinate. Such a twist changes the angular momentum spectrum from \(\mathbb Z\) to \(\alpha+\mathbb Z\) but is an independent topological input (Aharonov-Bohm/Chern-Simons flux); it is not produced by replacing \(-\Delta\) with \((-\Delta)^s\). Thus fractional calculus is not fractional statistics, and a continuous order \(s\) does not continuously deform bosons into fermions through a one-parameter family of scalar kinetic operators.

### Proposition 15 (spectral dimension is not spacetime dimension)

The exact Weyl law \(N_s(\Lambda)=1+2\lfloor\Lambda^{1/(2s)}\rfloor\) and heat-trace exponent \(d_s=1/s\) show that \(s\) changes the density of states. It does not change the dimension of the circle (still one), gives no fractional-dimensional spacetime, and does not by itself define a local field theory in fractional dimension. In particular \(d_s=2\) at \(s=1/2\) is a spectral exponent, not a two-dimensional geometric model.

### Terminology table

| Term in the literature | What it means | Relation to fractional derivatives |
|---|---|---|
| Fractional supersymmetric QM of order \(F\) (Durand 1993; Quesne 2003) | \(F\)-th root of the Hamiltonian, paragrassmann \(\theta^F=0\), \(Z_F\)-grading, \(H=Q^F\) | No fractional derivative; our algebra is ordinary N=2 with fractional-order differential supercharge |
| Fractional spin/anyonic supersymmetry (Plyushchay 1996) | \(2+1\)D anyons, fractional spin/statistics, deformed Heisenberg algebra with Klein operator | Topological/group-theoretic; independent of differential order \(s\) |
| “Fractionization” of the Witten index (Niemi–Wijewardhana 1984) | Regularization dependence with continuum spectrum / higher-derivative supercharges | No fractional derivative; our index is exactly \(1\) |
| Time-fractional TSI quantum mechanics (Beims–de Lara 2026) | \(1/2\)-fractional time derivative from a square-root momentum operator | Temporal fractional derivative, not the spatial spectral fractional Laplacian used here |
| This note | Spectral fractional Dirac supercharge \(D_s=\operatorname{sgn}(D)|D|^s\) on \(S^1\), N=2 grading by reflection | Nonlocal for \(s\notin 2\mathbb N_0+1\); exact spectrum and index rigidity |

---

## 7. Primary-source prior-art check and status

The following sources were checked against the arXiv abstract pages/DOI records listed. The list is deliberately selective and separates exact results from formal QFT/string proposals.

### 7.1 Fractional operators and fractional Laplacians

- E. Di Nezza, G. Palatucci, E. Valdinoci, “Hitchhiker’s guide to the fractional Sobolev spaces”, *Bull. Sci. Math.* **136** (2012) 521–573, DOI [10.1016/j.bulsci.2011.12.004](https://doi.org/10.1016/j.bulsci.2011.12.004), arXiv:1104.4345. Standard definitions/embeddings for fractional Sobolev spaces.
- M. Kwaśnicki, “Ten equivalent definitions of the fractional Laplace operator”, *Fract. Calc. Appl. Anal.* **20** (2017) 7–51, DOI [10.1515/fca-2017-0002](https://doi.org/10.1515/fca-2017-0002), arXiv:1507.07356. Equivalence of definitions on \(\mathbb R^d\); our operator is the spectral (Fourier-multiplier) one on the torus, defined explicitly above.

### 7.2 Supersymmetric quantum mechanics and “fractional SUSY”

- E. Witten, “Constraints on supersymmetry breaking”, *Nucl. Phys. B* **202** (1982) 253–316, DOI [10.1016/0550-3213(82)90071-1](https://doi.org/10.1016/0550-3213(82)90071-1). Origin of the Witten index; our supertrace is the standard graded index.
- S. Durand, “Fractional supersymmetry and quantum mechanics”, *Phys. Lett. B* **312** (1993) 115–120, DOI [10.1016/0370-2693(93)90496-5](https://doi.org/10.1016/0370-2693(93)90496-5), arXiv:hep-th/9305128; “Extended fractional supersymmetric quantum mechanics”, *Mod. Phys. Lett. A* **8** (1993) 1795–1804, DOI [10.1142/S0217732393001513](https://doi.org/10.1142/S0217732393001513), arXiv:hep-th/9305129; “Fractional superspace formulation of generalized mechanics”, *Mod. Phys. Lett. A* **8** (1993) 2323–2334, DOI [10.1142/S0217732393003627](https://doi.org/10.1142/S0217732393003627), arXiv:hep-th/9305130. This “fractional SUSY” is paragrassmann/order-\(F\), not a fractional-order derivative.
- C. Quesne, “Fractional supersymmetric quantum mechanics, topological invariants and generalized deformed oscillator algebras”, *Mod. Phys. Lett. A* **18** (2003) 515–526, DOI [10.1142/S021773230300954X](https://doi.org/10.1142/S021773230300954X), arXiv:math-ph/0211019. \(Z_\lambda\)-grading and generalized Witten indices; no fractional derivative.
- A. J. Niemi, L. C. R. Wijewardhana, “Fractionization of the Witten index”, *Phys. Lett. B* **138** (1984) 389–392, DOI [10.1016/0370-2693(84)91924-5](https://doi.org/10.1016/0370-2693(84)91924-5). Regularization dependence/higher-derivative supercharges with continuum spectrum; unrelated to the fractional circle multiplier.
- M. S. Plyushchay, “Deformed Heisenberg algebra, fractional spin fields, and supersymmetry without fermions”, *Ann. Phys.* **245** (1996) 339–360, DOI [10.1006/aphy.1996.0012](https://doi.org/10.1006/aphy.1996.0012), arXiv:hep-th/9601116. Fractional spin in \(2+1\)D via deformed Heisenberg algebra/Klein operator; not a fractional derivative.
- M. W. Beims, A. J. S. de Lara, “Emergent supersymmetry in a time-space inverted quantum mechanics”, arXiv:2605.17507 (2026). Derives \(1/2\)-fractional time derivatives (Liouville) in a time-space-inverted framework; distinct from our spatial spectral fractional operator.

### 7.3 Fractional/nonlocal QFT actions

- R. L. P. G. do Amaral, E. C. Marino, “Canonical quantization of theories containing fractional powers of the d’Alembertian operator”, *J. Phys. A* **25** (1992) 5183–5200, DOI [10.1088/0305-4470/25/19/026](https://doi.org/10.1088/0305-4470/25/19/026). Early canonical quantization of nonlocal fractional-power fields.
- G. Calcagni, L. Rachwał, “Ultraviolet-complete quantum field theories with fractional operators”, *JCAP* **09** (2023) 003, DOI [10.1088/1475-7516/2023/09/003](https://doi.org/10.1088/1475-7516/2023/09/003), arXiv:2210.04914. Fractional d’Alembertian \(\Box^\gamma\) scalar/gauge theories; super-renormalizability and unitarity via products of massive fractional operators; Källén–Lehmann representation with branch cuts. These are formal continuum QFT actions, not the finite-dimensional circle model proved here.
- A. M. Frassino, O. Panella, “Quantization of nonlocal fractional field theories via the extension problem”, *Phys. Rev. D* **100** (2019) 116008, DOI [10.1103/PhysRevD.100.116008](https://doi.org/10.1103/PhysRevD.100.116008), arXiv:1907.00733. Caffarelli–Silvestre extension; canonical quantization of a nonlocal scalar theory “though giving up local commutativity”.
- K. G. Atman, H. Şirin, “Quantization of nonlocal fields via fractional calculus”, *Phys. Scr.* **97** (2022) 065203, DOI [10.1088/1402-4896/ac6b60](https://doi.org/10.1088/1402-4896/ac6b60). Caputo-derivative-based nonlocal field quantization; a formal canonical scheme, not a local superalgebra.

### 7.4 Nonlocal conformal and fractional-string constructions

- B. Basa, G. La Nave, P. W. Phillips, “Nonlocal Conformal Field Theory”, arXiv:2011.04662 (v5 2023). Fractional Virasoro algebra and state-dependent central charge; the abstract states that free Gaussian fixed points with a fractional-Laplacian kinetic term do not fit the criterion, while certain non-Gaussian fixed points do.
- T. Wu, G. La Nave, “Spectral Fractional Bosonic Strings: Exact Polyakov Measure and the Critical Dimension”, arXiv:2609.27873 (2026). Places the spectral fractional Laplacian on a dynamical worldsheet; a zeta Jacobian changes the matter determinant weight \(D\mapsto sD\), Weyl cancellation selects \(D_*=26/s\), and for integer \(1\le D\le26\) a residual local CFT is obtained. This is a bosonic worldsheet construction and does not treat a graded fractional supercharge or the anyon/statistics distinction; it is the closest recent string-theory prior art found.
- The repository’s p-adic/adelic Kaluza–Klein material (`results/padic_adelic_kk_paper.pdf`, `results/adelic_kk_findings/`) and its fractional Klein–Gordon results (`results/fractional_quantum_mechanics_findings.tex`, Section “The dimensionally consistent fractional Klein–Gordon equation”) are separate: the former concerns p-adic/adelic compactification, the latter spatial fractional wave operators and finite propagation. Neither defines the reflection-graded fractional Dirac supercharge \(D_s\) or proves the index-rigidity theorem above. The repository’s `results/fractional_differential_geometry_findings.tex`, Part I, does construct \(d^{(s)}\) on forms, proves a general graded-Leibniz no-go, and proves the form-degree McKean–Singer supertrace; its Part V treats the cycle graph fractional Laplacian, spectrum and matrix–tree determinant. Our Section 1 and Section 4 explain the precise relations (same scalar block on \(S^1\), different grading and different index; cycle spectrum/determinant recalled from Part V). The fractional supercharge model, odd deformation rigidity, finite-cycle graded square-root/index theorem and even-cycle obstruction, local-square-root classification and spin/statistics propositions are not contained there.

### 7.5 Anyons and fractional statistics

- J. M. Leinaas, J. Myrheim, “On the theory of identical particles”, *Nuovo Cimento B* **37** (1977) 1–23, DOI [10.1007/BF02727953](https://doi.org/10.1007/BF02727953). Configuration-space origin of intermediate statistics in two dimensions.
- F. Wilczek, “Magnetic flux, angular momentum, and statistics”, *Phys. Rev. Lett.* **48** (1982) 1144–1146, DOI [10.1103/PhysRevLett.48.1144](https://doi.org/10.1103/PhysRevLett.48.1144); “Quantum mechanics of fractional-spin particles”, *Phys. Rev. Lett.* **49** (1982) 957–959, DOI [10.1103/PhysRevLett.49.957](https://doi.org/10.1103/PhysRevLett.49.957). Charge-flux composites and fractional spin/statistics.
- D. Arovas, J. R. Schrieffer, F. Wilczek, “Fractional statistics and the quantum Hall effect”, *Phys. Rev. Lett.* **53** (1984) 722–723, DOI [10.1103/PhysRevLett.53.722](https://doi.org/10.1103/PhysRevLett.53.722). Anyonic statistics in the quantum Hall context.

**Status summary.** In the checked primary literature, “fractional supersymmetry” almost always means either paragrassmann \(Z_F\)-grading (Durand, Quesne) or anyonic fractional spin (Plyushchay); “fractionization of the Witten index” means regularization dependence with continuum/higher-derivative spectra (Niemi–Wijewardhana); time-fractional SUSY QM uses temporal fractional derivatives (Beims–de Lara). None of these is the reflection-graded spatial spectral multiplier \(D_s=\operatorname{sgn}(D)|D|^s\) on the circle studied here. Within the repository, Part I of `results/fractional_differential_geometry_findings.tex` already constructs the fractional exterior derivative \(d^{(s)}\), proves the general graded-Leibniz no-go (Theorem 2.1, Corollary 2.2), and proves that the form-degree McKean–Singer supertrace equals \(\chi(M)\) (Theorem 3.4); Part V already treats the cycle graph fractional Laplacian, its spectrum and the matrix–tree determinant (Theorem 3.6). As explained in Section 1 and Section 4, our scalar \(D_s\) is the Hodge-identified block of \(d^{(s)}\), Proposition 11 is its scalar special case, and the finite-cycle spectrum/determinant are recalled from Part V. The new statements relative to the repository are the reflection-graded N=2 package of Theorems 1–8, the index-rigidity theorem for arbitrary odd deformations, the exact second-order shift, the finite odd-cycle graded square root and even-cycle obstruction, the local-square-root classification, and the spin/statistics propositions. We did not find a primary source stating Theorem 6 (index rigidity for every odd deformation) or the exact finite odd-cycle graded square-root/index theorem; the bosonic spectrum of \(|D|^{2s}\), the cycle matrix–tree determinant, the Witten index concept, and the \(s=1\) gauge transformation are classical or in the repository. We make no claim of exhaustive priority; the conservative statement is that the model and the no-go propositions are verified here relative to the repository and the sources checked.

---

## 8. Numerical and symbolic verification

`verify.py` runs 143 finite-dimensional checks; `verification_output.txt` records the output; all pass. The checks cover:

1. **Continuum circle truncation** \(|n|\le40\), \(s\in\{0.25,0.5,1,1.5,2,3\}\): self-adjointness, \(\{Q_a,R\}=0\), \(\{Q_1,Q_2\}=0\), \(Q_a^2=H_s\), spectrum \(0,1,1,2^{2s},2^{2s},3^{2s}\), and \(\operatorname{Tr}(R e^{-100H_s})=1\) to \(10^{-10}\).
2. **Odd deformations** \(f=\sin x\), \(0.7\sin x+0.3\sin2x\), \(0.5\sin x-0.4\sin3x\), for \(s\in\{0.5,1,1.5,2\}\): algebra, supertrace \(=1\) at \(\beta=20,100\), and an even zero mode with parity \(+1\).
3. **\(s=1\) pure gauge**: the numerical zero mode agrees with \(e^{ia\cos x}\) to \(10^{-12}\) for \(a=1\), and the spectrum is unchanged.
4. **Second-order shift**: numerical \(c_2^{\rm num}\) agrees with \(c_2(s)=(2^s-2)/(2(2^s-1))\) at \(a=0.002\) for \(s=0.25,0.5,0.75,1,1.5,2,3\) to \(<5\times10^{-5}\).
5. **High-temperature asymptotics**: direct sums at \(\beta=0.02\) agree with the two-term/last-term Mellin expansion to \(<4\times10^{-9}\) relative error for \(s=0.5,0.75,1,1.5\); the exact \(s=1/2\) identity \(Z=\coth(\beta/2)\) holds to \(10^{-12}\).
6. **Finite odd cycles** \(N=5,7,9,15,21\), \(s=0.5,1,1.5,2\): \(Q^2=(L_N)^s\), oddness, supertrace \(=1\), \(\prod_{k=1}^{N-1}\lambda_k=N^2\), and \(\det'((L_N)^s)=N^{2s}\).
7. **Symbol checks**: the Leibniz defect for \(n=m=1\) is \(|2^s-2|\), vanishing only at \(s=1\); the \(s=2\) multiplier at \(n=-1\) is \(-1\), while any polynomial agreeing with \(n^2\) on positive integers would give \(+1\), confirming nonlocality of \(D_2\).
8. **Symbolic second-order effective operator**: an exact SymPy reduction on modes \(-3,\dots,3\) gives \(H_{\rm eff}^{(2)}=\frac{2^s-2}{2(2^s-1)}I_2\), confirming the coefficient in Theorem 7 without floating-point input.

No numerical check is used as a proof of an infinite-dimensional statement; the proofs are in Sections 2–6, and the computations verify the formulas and finite truncations.

---

## 9. Conclusions, novelty, limitations, and open points

**What is established.**

1. A fully explicit 0+1D N=2 supersymmetric model with fractional supercharge \(Q_1=D_s=\operatorname{sgn}(D)|D|^s\), \(Q_2=iRD_s\), \(Q_a^2=H_s=(-\Delta)^s\) on \(S^1\). Exact spectrum, parity pairing, Witten supertrace/index \(1\), partition function \(Z_s(\beta)=1+2\sum_{n\ge1}e^{-\beta n^{2s}}\), zeta determinant \((2\pi)^{2s}\), heat-trace asymptotic and spectral dimension \(d_s=1/s\).
2. Index rigidity: every real smooth odd deformation \(Q_1=D_s+M_f\) keeps the N=2 algebra, supertrace \(1\), index \(1\), and an even zero mode; at \(s=1\) the deformation is pure gauge, while at \(s\ne1\) the excited eigenvalue \(1\) shifts by \(a^2(2^s-2)/(2(2^s-1))+O(a^4)\) for \(f=a\sin x\). Thus fractional nonlocality preserves the topological index but destroys gauge equivalence.
3. An exact finite odd-cycle lattice version with \(Q^2=(L_N)^s\), \(\det'((L_N)^s)=N^{2s}\), and an even-cycle obstruction; plus the locality classification: \(D_s\) is differential iff \(s\) is an odd positive integer, \(H_s\) iff \(s\in\mathbb N\), and for non-odd-integer \(s\) the deformed Hamiltonian has a nonlocal cross term.
4. No-go/structural results: a local translation-invariant odd square root of \((-\Delta)^m\) exists iff \(m\) is odd; scalar fractional Laplacians preserve spin and exchange symmetry and cannot produce anyonic fractional statistics or fractional spin without an independent topological twist; \(d_s=1/s\) is a spectral exponent, not a geometric dimension. The auxiliary statement that no \(D_s\), \(s\ne1\), is a translation-invariant derivation is the scalar special case of the repository's Part I no-go theorem, recalled with attribution in Proposition 11 and not claimed as new.

**New relative to the repository (summary).** (i) The reflection-graded scalar N=2 model \(Q_1=D_s,Q_2=iRD_s\), its parity pairing, supertrace \(1\) and equivariant index; (ii) Theorem 6 index rigidity for every real smooth odd deformation, together with the \(s=1\) pure-gauge/\(s\ne1\) non-isospectral contrast and the exact \(a^2\) coefficient; (iii) Theorem 8 finite odd-cycle graded square root and supertrace/index, plus the even-cycle obstruction (the cycle Laplacian spectrum and \(\det'((L_N)^s)=N^{2s}\) are the cycle specialization of repository Part V Theorem 3.6); (iv) Proposition 12 local-square-root classification; (v) Propositions 13–15 on spin, exchange statistics and spectral dimension. The bosonic fractional Laplacian spectrum, leading heat-trace asymptotic, fractional zeta determinant, and the basic graded-Leibniz no-go belong to the existing repository/classical background and are identified as such.

**What is not claimed.** This is not a second-quantized QFT or a string theory. In string-theory language it is the 0+1-dimensional worldline theory of a superparticle, not a two-dimensional worldsheet action and not a target-space string action. The fractional operator is a spatial spectral multiplier on a fixed compact circle; no Lorentz invariance, no renormalization, no gauge fields, no worldsheet metric and no critical dimension are involved. The model does not “replace” standard QFT; it is a rigorous finite-dimensional/infinite-discrete testbed for what fractional nonlocality can and cannot do to a graded supersymmetric structure. The literature check is selective, not exhaustive; no priority claim is made.

**Open points.** (a) Interacting deformations \(M_f\) with non-odd or matrix-valued \(f\) break the reflection grading; their zero-mode/index behaviour is not covered. (b) The second-quantized many-body version of \(D_s\) on the circle (free fractional Dirac field in 0+1D) and its operator-algebra/reflection-positivity properties are outside this note (and intersect the directions of other members). (c) Whether some higher-dimensional or worldsheet graded operator could realize a local superalgebra with fractional order is obstructed by the derivation/spinor arguments for translation-invariant scalar symbols, but a full classification of non-translation-invariant pseudodifferential supercharges is open.

---

## Appendix A. Quick reference of the main formulas

\[
D_s e_n=\operatorname{sgn}(n)|n|^s e_n,\qquad H_s e_n=|n|^{2s}e_n,\qquad D_s^2=H_s.
\]
\[
Q_1=D_s,\quad Q_2=iRD_s,\quad \{Q_a,Q_b\}=2\delta_{ab}H_s,\quad \{Q_a,R\}=0.
\]
\[
\sigma(H_s)=\{0\}\cup\{n^{2s}:n\ge1\}\quad(\text{mult. }1,2).
\]
\[
\operatorname{Tr}(R e^{-\beta H_s})=1,\qquad
Z_s(\beta)=1+2\sum_{n\ge1}e^{-\beta n^{2s}}.
\]
\[
Z_s(\beta)\sim 2\Gamma\!\left(1+\frac1{2s}\right)\beta^{-1/(2s)}
\quad(\beta\downarrow0),\qquad
\zeta_{H_s}(0)=-1,\qquad \det_\zeta H_s=(2\pi)^{2s}.
\]
\[
Q_{1,s,f}=D_s+M_f,\qquad
\operatorname{Tr}(R e^{-\beta Q_{1,s,f}^2})=1\quad(f\text{ odd}),
\]
\[
E_1(a)=1+a^2\frac{2^s-2}{2(2^s-1)}+O(a^4)\quad(f=a\sin x,\ s\ne1).
\]
\[
D_s\text{ differential}\iff s\in\{1,3,5,\dots\},\qquad
H_s\text{ differential}\iff s\in\mathbb N.
\]
