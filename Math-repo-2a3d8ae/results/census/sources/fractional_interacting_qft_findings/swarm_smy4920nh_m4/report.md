# Correlation inequalities, infrared bounds, and phase structure for fractional lattice Φ⁴

**Member:** `m4` (direction `d8`), swarm `smy4920nh`  
**Date:** 26 December 2026  
**Status of results:** exact finite-volume theorems, exact sharp counterexamples, and precise conditional/infinite-volume corollaries for explicitly defined lattice operators. No claim is made about the continuum fractional Φ⁴₃ measure beyond what is explicitly stated in §8.

---

## 0. Summary

Let \(L_s=(-\Delta)^s\) be the **spectral** fractional Laplacian on the even torus
\(\mathbb T_L^d=(\mathbb Z/L\mathbb Z)^d\), \(d\ge1\), \(L\) even, with symbol
\[
\ell_L(k)=\sum_{j=1}^d\Bigl(2-2\cos\frac{2\pi k_j}{L}\Bigr),\qquad
\lambda_s(k)=\ell_L(k)^s,\qquad k\in\mathbb Z_L^d .
\]
For \(0<s\le 1\) the matrix of \(L_s\) has non-positive off-diagonal entries. Hence the
fractional lattice Φ⁴ measure is a **long-range ferromagnetic Gibbs measure** with a
positive symmetric jump kernel \(H_{s,L}(z)\ge0\), \(H_{s,L}(z)\asymp |z|^{-d-2s}\).

The main new results of this report are:

1. **FKG and Ginibre/GKS inequalities** for the fractional lattice Φ⁴ measure
   (Theorem 3.1), with all hypotheses, and their standard consequences (monotonicity in
   external field and in the mass).
2. **Sharpness of the threshold \(s\le1\):** for every \(s>1\) there is a finite torus
   and \(m^2>0\) for which the Gaussian (quadratic-potential) measure violates GKS I and
   FKG. In the explicit case \(d=1,L=4,s=2\),
   \[
   C_{0,2}=\frac{2(8-m^2)}{m^2(m^2+4)(m^2+16)}<0\quad(m^2>8),
   \qquad C_{0,2}\big|_{m^2=16}=-\frac1{640}.
   \tag{0.1}
   \]
3. **Fractional Fröhlich–Simon–Spencer Gaussian domination / infrared bound**
   (Theorem 3.2): for every confining potential \(V\), every even \(L\), and every
   \(0<s\le1\),
   \[
   \log \mathbb E_{\mu}\exp\Bigl(\sum_x h_x\phi_x\Bigr)
   \le \frac12\langle h,L_s^{+}h\rangle
   =\frac12\sum_{k\ne0}\frac{|\hat h(k)|^2}{\lambda_s(k)},
   \qquad \sum_xh_x=0,
   \tag{0.2}
   \]
   uniformly in \(V\) (hence in the mass renormalisation \(r\) and in the quartic
   coupling). Consequences include the exact bounds
   \[
   \hat C_L(k)\le \frac1{\lambda_s(k)}\quad(k\ne0),\qquad
   \mathbb E[(\phi_x-\phi_y)^2]\le 2\bigl(G^L_s(0)-G^L_s(x-y)\bigr),
   \tag{0.3}
   \]
   and the **energy bound**
   \[
   \mathbb E_{\mu}\Bigl[\frac12\langle\phi,L_s\phi\rangle\Bigr]
   \le \frac{|\mathbb T_L^d|-1}{2},
   \tag{0.4}
   \]
   which is saturated in the Gaussian limit \(m^2\downarrow0\). (The \(\Phi^4\)
   statements in §§1–6 use the normalised action (1.2) with coefficient \(c=1\);
   DGR's actual action has \(c=2\), see Remark 3.4 and §7.)
4. **Sharp infinite-volume threshold.** With
   \[
   G_s(x)=\frac1{(2\pi)^d}\int_{[-\pi,\pi]^d}\frac{e^{ik\cdot x}}
   {\bigl(\sum_j(2-2\cos k_j)\bigr)^s}\,dk,
   \tag{0.5}
   \]
   one has \(G_s(0)<\infty\) iff \(2s<d\); for \(2s<d\),
   \[
   G_s(x)\sim
   \frac{\Gamma((d-2s)/2)}{4^s\pi^{d/2}\Gamma(s)}\,|x|^{2s-d}
   \qquad(|x|\to\infty).
   \tag{0.6}
   \]
   Consequently, for \(2s<d\), any translation-invariant torus-limit covariance satisfies
   the infinite-volume bound (4.3).
5. **Fractional long-range \(O(N)\) model:** a spin-wave condensation bound
   \[
   \frac1{|\mathbb T_L^d|^2}\mathbb E\Bigl|\sum_x S_x\Bigr|^2
   \ge 1-\frac{N}{\beta}\,G_{s,L}(0).
   \tag{0.7}
   \]
   Hence for \(2s<d\) (i.e. \(s<\tfrac12\) in \(d=1\), \(s<1\) in \(d=2\), all \(s\le1\) in
   \(d\ge3\)) and \(\beta>N G_s(0)\), there is long-range order; the standard FSS/Yor
   phase-coexistence consequences of (0.7) give non-uniqueness of the \(O(N)\)-invariant
   Gibbs state and spontaneous symmetry breaking (Theorem 5.1).
6. **Massive uniqueness in every dimension and 1D decay:** for every \(d\ge1\),
   \(0<s\le1\), \(\lambda>0\) and \(m^2-r>0\), the Dobrushin–Wasserstein criterion
   gives a unique DLR Gibbs distribution (Theorem 6.1). For \(d=1\) and \(s>\tfrac12\),
   Menz–Nittka additionally gives algebraic covariance decay at least like
   \((1+|i-j|^{2+\tilde\alpha})^{-1}\) for every \(0<\tilde\alpha<2s-1\)
   (Theorem 6.2); uniform variance bounds follow from the classical Brascamp–Lieb
   inequality (Proposition 6.3).
7. **Deterministic verification:** `verify.py` (output in `verification_output.txt`)
   verifies exact kernels and signs, the explicit counterexample (0.1), the torus
   reflection-positive cross matrices, the Gaussian-domination mgf bound, FKG/GKS,
   the energy bound and the Green-function threshold/constants on finite tori.

The general methods (FKG, Ginibre, Fröhlich–Simon–Spencer Gaussian domination,
Menz–Nittka decay) are prior art and are cited in §9. The explicit fractional-lattice
statements, exact constants, sharpness counterexample, energy bound and corollaries are
the contribution of this report.

---

## 1. The spectral fractional Laplacian on the torus and its sign structure

### 1.1 Definitions

For \(L\ge2\) even let \(\mathbb T_L^d=(\mathbb Z/L\mathbb Z)^d\) and
\[
(-\Delta_L f)(x)=\sum_{j=1}^d\bigl(2f(x)-f(x+e_j)-f(x-e_j)\bigr),
\]
where \(e_j\) are the standard basis vectors. Its Fourier symbol is \(\ell_L(k)\). For
\(s>0\),
\[
L_s:=(-\Delta_L)^s,\qquad
\widehat{L_s f}(k)=\lambda_s(k)\hat f(k),\qquad \lambda_s(k)=\ell_L(k)^s\ge0 .
\]
The operator \(L_s\) is bounded, self-adjoint and positive semidefinite, with unique
zero eigenvector the constant functions. Let \(L_s^+\) denote the inverse of \(L_s\) on
the mean-zero subspace \(1^\perp\), with kernel \(G_s^L(x,y)\) satisfying
\[
L_s^+ f(x)=\sum_{y\in\mathbb T_L^d}G_s^L(x-y)f(y),\qquad
G_s^L(z)=\frac1{|\mathbb T_L^d|}\sum_{k\ne0}\frac{e^{2\pi i k\cdot z/L}}{\lambda_s(k)} .
\tag{1.1}
\]

For a potential \(V:\mathbb R\to\mathbb R\) that is measurable, bounded below and grows at
infinity so that the integrals below are finite (all our potentials are
\(V(u)=\frac12(m^2-r)u^2+\frac{\lambda}{4}u^4\), \(\lambda>0\), \(m^2>0\), \(r\in\mathbb R\)),
define the probability measure on \(\mathbb R^{\mathbb T_L^d}\) by
\[
d\mu_{s,L,V}(\phi)=\frac1{Z_{s,L,V}}
\exp\Bigl(-\frac12\langle\phi,L_s\phi\rangle
-\sum_{x\in\mathbb T_L^d}V(\phi_x)\Bigr)\prod_{x\in\mathbb T_L^d}d\phi_x .
\tag{1.2}
\]
Here \(\langle f,g\rangle=\sum_x f_xg_x\).

### 1.2 Lemma (positivity of the jump kernel for \(0<s\le1\))

Let \(0<s<1\), \(L\) even, and let \(P_t=e^{-t(-\Delta_L)}\). Then
\[
(I-e^{-t(-\Delta_L)})_{xy}\ge0\quad(x\ne y),\qquad
(L_s)_{xy}=-\frac{1}{|\Gamma(-s)|}\int_0^\infty
(P_t)_{xy}\,t^{-1-s}\,dt\le0\quad(x\ne y).
\tag{1.3}
\]
Moreover, with \(S_L=(L_s)_{xx}\) (independent of \(x\) for \(L\) even) and
\[
H_{s,L}(z):=-(L_s)_{x,x-z}\ge0\qquad(z\ne0),
\tag{1.4}
\]
one has \(\sum_{z\ne0}H_{s,L}(z)=S_L\) and
\[
\langle\phi,L_s\phi\rangle
=\frac12\sum_{x,y\in\mathbb T_L^d}H_{s,L}(x-y)(\phi_x-\phi_y)^2 .
\tag{1.5}
\]
For \(s=1\), \(H_{1,L}(\pm e_j)=1\) and \(H_{1,L}(z)=0\) otherwise. On the infinite lattice
\(\mathbb Z\) in \(d=1\), the exact kernel is
\[
k_s(n)=(L_s)_{0n}=(-1)^n\frac{\Gamma(2s+1)}{\Gamma(s+n+1)\Gamma(s-n+1)},\qquad n\in\mathbb Z,
\tag{1.6}
\]
with (for \(s\notin\mathbb N\), \(n\ge1\))
\[
k_s(n)=-\frac{\Gamma(2s+1)\sin(\pi s)}{\pi}\frac{\Gamma(n-s)}{\Gamma(n+s+1)}
\sim-\frac{\Gamma(2s+1)\sin(\pi s)}{\pi}|n|^{-1-2s}.
\tag{1.7}
\]
In particular \(H_s(n)=-k_s(n)>0\) for all \(n\ne0\) when \(0<s<1\), and the tail exponent is
\(1+2s\). For general \(d\), the same Balakrishnan/heat-kernel representation on
\(\mathbb Z^d\) gives \(H_s(z)\ge0\), \(H_s(-z)=H_s(z)\), and the bound
\(H_s(z)\le C_{d,s}|z|^{-d-2s}\) (equivalently, use the standard Gaussian heat-kernel
upper bound for \(p_t(z)\); this is the bound quoted in DGR (1.14)); hence
\(S:=\sum_{z\ne0}H_s(z)<\infty\) for every \(s>0\). Formulae (1.6)–(1.7) are the exact
d=1 kernel proved in the repository volume
`fractional_operator_spectral_theory_findings.tex`, Part VI, Theorem 1; they are quoted
here to identify the operator and are not re-claimed.

**Proof.** The Balakrishnan formula \(L_s=|\Gamma(-s)|^{-1}\int_0^\infty
(I-e^{-t(-\Delta_L)})t^{-1-s}dt\) for \(0<s<1\), the non-negativity of the
nearest-neighbour heat kernel \(P_t\) on the torus, and the identity
\(\phi^TL_s\phi=\frac12\sum_{x,y}H_{s,L}(x-y)(\phi_x-\phi_y)^2\) give (1.3)–(1.5). The
row sum identity follows from \(L_s1=0\). The d=1 explicit formula is quoted.
\(\square\)

**Remark 1.1 (spectral versus integral lattice fractional Laplacians).** The operator
used here, and in Duch–Gubinelli–Rinaldi [DGR], is the spectral functional calculus
\((-\Delta_L)^s\); its d=1 kernel is (1.6). It is not the “discretized/integral”
fractional Laplacian whose jump kernel is a lattice restriction of
\(c_{d,s}|x-y|^{-d-2s}\), nor is it a Caputo derivative; see Ciaurri et al.
[CRSTV]. All statements below use \(L_s=(-\Delta_L)^s\).

### 1.3 Lemma (Hausdorff moments and reflection positivity of the interaction)

Let \(L=-\Delta_L\) be the nearest-neighbour torus Laplacian and \(0<s\le1\).

(i) In \(d=1\), for every integer \(n\ge1\) and \(0<s<1\),
\[
H_s(n)=\int_0^1 t^n\,w_s(t)\,dt,\qquad
w_s(t):=\frac{\sin(\pi s)}{\pi}\,t^{-s-1}(1-t)^{2s}>0 .
\tag{1.8}
\]
Thus \((H_s(n))_{n\ge1}\) is a Hausdorff moment sequence, so the Hankel matrices
\([H_s(a+b-1)]_{a,b=1}^M\) are positive semidefinite for all \(M\).

(ii) On every even torus and for \(0<s<1\), \(x\ne y\),
\[
H_{s,L}(x-y)=\frac{\sin(\pi s)}{\pi}\int_0^\infty
t^s\,(L+t)^{-1}_{xy}\,dt .
\tag{1.9}
\]

(iii) For every coordinate bond hyperplane with reflection \(\theta\), the cross
matrix
\[
K^{(\theta)}_{xy}:=H_{s,L}(x-\theta y)
\qquad(x,y\ \text{in one half-torus})
\tag{1.10}
\]
is symmetric positive semidefinite. At \(s=1\) it is a diagonal matching matrix.

**Proof.** (i) By (1.6)–(1.7) and the beta integral (for \(n\ge1\) and \(s<1\),
so \(n-s>0\)),
\[
H_s(n)=\frac{\Gamma(2s+1)\sin(\pi s)}{\pi}
\frac{\Gamma(n-s)}{\Gamma(n+s+1)}
=\frac{\sin(\pi s)}{\pi}\int_0^1t^{n-s-1}(1-t)^{2s}\,dt,
\]
which is (1.8). Positive mixtures of rank-one Hankel matrices
\([t^{a+b-1}]_{a,b}=[t^{a-1}][t^{b-1}]^T\) are positive semidefinite.

(ii) For \(z>0\) and \(0<s<1\),
\[
z^s=\frac{\sin(\pi s)}{\pi}\int_0^\infty
\frac{z}{z+t}\,t^{s-1}\,dt .
\tag{1.11}
\]
Apply the spectral calculus to \(L\); for \(x\ne y\) the identity matrix has zero
off-diagonal entry, and the zero-mode contributions in \(I-t(L+t)^{-1}\) cancel,
yielding (1.9) (equivalently, integrate the absolutely convergent eigenvector
series term by term).

(iii) For \(t>0\), let \(G_t:=(L+t)^{-1}\). This is the covariance of the massive
nearest-neighbour Gaussian measure. Its reflection positivity across a bond
hyperplane follows as in the proof of Lemma 1.4 below: the crossing
nearest-neighbour bonds form a reflection-paired matching, and after absorbing the
diagonal terms \(\frac12(\phi_x^2+\phi_{\theta x}²)\) into the single-site Gaussian
weights, the cross factor is a product of kernels \(\rho(x)\rho(y)e^{xy}\), each
positive semidefinite because
\(e^{xy}=\sum_{n\ge0}x^ny^n/n!\) gives
\[
\iint f(x)f(y)e^{xy}\rho(x)\rho(y)\,dx\,dy
=\sum_{n\ge0}\frac1{n!}\Bigl(\int f(x)x^n\rho(x)\,dx\Bigr)^2\ge0 .
\tag{1.12}
\]
Products of positive-semidefinite kernels are positive semidefinite (Schur product
theorem); moreover, multiplying a positive-semidefinite kernel by a positive
Gaussian density with respect to Lebesgue measure preserves positive
semidefiniteness (change variables \(f\mapsto f\rho\)). Equivalently, the cross
block \((G_t)_{x,\theta y}\) is positive semidefinite. Integrating (1.9) against
the positive measure
\(\frac{\sin(\pi s)}{\pi}t^sdt\) preserves positive semidefiniteness and gives
(1.10). For \(s=1\), \(H_{1,L}\) is supported on nearest-neighbour bonds, and the
cross block is the identity matrix on the boundary layer. \(\square\)

### 1.4 Lemma (Stieltjes representation and Gaussian reflection positivity)

For \(0<s<1\) and \(\epsilon>0\), \(z>0\),
\[
\frac{1}{z^s+\epsilon}
=\frac{\sin(\pi s)}{\pi}\int_0^\infty
\frac{u^s}{u^{2s}+2\epsilon u^s\cos(\pi s)+\epsilon^2}\,
\frac{du}{z+u}.
\tag{1.13}
\]
The weight is non-negative. Consequently, on the even torus, the centred Gaussian
measure with covariance \((L_s+\epsilon)^{-1}\) is reflection positive with respect
to every reflection in a coordinate bond hyperplane. More generally, for every
\(\epsilon>0\) the measure
\[
d\mu_\epsilon(\phi)\propto
\exp\Bigl(-\frac12\langle\phi,(L_s+\epsilon)\phi\rangle
-\sum_x V(\phi_x)+\frac{\epsilon}{2}\sum_x\phi_x^2\Bigr)\prod_xd\phi_x
\tag{1.14}
\]
is reflection positive in every coordinate direction whenever the single-site
weight is integrable and nonnegative.

**Proof.** The function \(f(z)=(z^s+\epsilon)^{-1}\) is analytic on
\(\mathbb C\setminus(-\infty,0]\), positive on \((0,\infty)\), and maps the upper half
plane into the lower half plane; its boundary value on the negative axis is
\(f(-u+i0)=(\epsilon+u^se^{i\pi s})^{-1}\), whose imaginary part is
\(-u^s\sin(\pi s)/|\epsilon+u^se^{i\pi s}|^2\). The Stieltjes inversion formula yields
(1.13). For \(s=1\), \((z+\epsilon)^{-1}\) is the corresponding delta mass at
\(u=\epsilon\).

Write \((L_s+\epsilon)^{-1}=\int_0^\infty w_{s,\epsilon}(u)(-\Delta_L+u)^{-1}du\)
as a positive mixture of massive nearest-neighbour Gaussian covariances. Each
\((-\Delta_L+u)^{-1}\) is reflection positive by the argument already used in Lemma
1.3(iii); integration in \(u\) preserves reflection positivity. Multiplying a
reflection-positive Gaussian measure by a reflection-symmetric product of
nonnegative single-site weights preserves reflection positivity: if \(V_+\) collects
the sites in the positive half, then for \(F\) supported in the positive half,
\[
\int \theta\!\left(F e^{-V_+}\right)\left(F e^{-V_+}\right)
d\mu_G
=\int (\theta F)F e^{-V_+-\theta V_+}\,d\mu_G\ge0.
\]
The extra factor \(+\frac{\epsilon}{2}\sum_x\phi_x^2\) in (1.14) gives the positive
integrable single-site weight \(A_\epsilon(u)=e^{-V(u)+\epsilon u^2/2}\) for small
\(\epsilon\). \(\square\)

---

## 2. Fractional FKG and Ginibre/GKS inequalities

Write the potential in the standard ferromagnetic form. Let
\(M=L_s+\operatorname{diag}(m^2-r)\) and \(V_0(u)=\frac{\lambda}{4}u^4\), so that
\[
S(\phi)=\frac12\langle\phi,L_s\phi\rangle
+\sum_{x\in\mathbb T_L^d}\Bigl(\frac{m^2-r}{2}\phi_x^2+\frac{\lambda}{4}\phi_x^4\Bigr)
=\frac12\sum_{x,y}M_{xy}\phi_x\phi_y+\sum_{x}V_0(\phi_x).
\tag{2.1}
\]
Because \(M_{xy}=(L_s)_{xy}\le0\) for \(x\ne y\), we may set
\[
J_{xy}:=-M_{xy}=H_{s,L}(x-y)\ge0\quad(x\ne y),\qquad
W(u):=\frac{\lambda}{4}u^4+\frac{m^2-r+S_L}{2}u^2 ,
\tag{2.2}
\]
and then
\[
d\mu(\phi)=\frac1Z\exp\Bigl(\sum_{x<y}J_{xy}\phi_x\phi_y\Bigr)
\prod_{x\in\mathbb T_L^d}e^{-W(\phi_x)}d\phi_x .
\tag{2.3}
\]
This is a long-range ferromagnetic \(\Phi^4\) measure: \(J_{xy}\ge0\) for all \(x\ne y\),
and \(W\) is even with quartic growth (or Gaussian when \(\lambda=0\) and
\(m^2-r+S_L>0\)).

### Theorem 2.1 (FKG inequalities)

Let \(0<s\le1\), \(L\) even, and let \(W\) be as in (2.2) with finite partition function
and finite moments of all orders. Then for all bounded coordinatewise increasing
functions \(f,g:\mathbb R^{\mathbb T_L^d}\to\mathbb R\),
\[
\langle fg\rangle_{\mu}\ge \langle f\rangle_{\mu}\langle g\rangle_{\mu}.
\tag{2.4}
\]
The same holds with an external field \(-\sum_xh_x\phi_x\) in the exponent, for arbitrary
\(h\in\mathbb R^{\mathbb T_L^d}\).

**Proof.** Relative to the product reference measure
\(\prod_x e^{-W(\phi_x)}d\phi_x\), the density
\(\exp(\sum_{x<y}J_{xy}\phi_x\phi_y)\) is log-supermodular: its mixed second logarithmic
derivative in \(\phi_x,\phi_y\) (\(x\ne y\)) is \(J_{xy}\ge0\). The continuous FKG
theorem (Fortuin–Kasteleyn–Ginibre [FKG], extended to continuous product spaces by
Holley/ Preston; proved by monotone finite-volume approximation) gives (2.4).
\(\square\)

### Theorem 2.2 (Ginibre/GKS inequalities)

Assume in addition that \(W\) is even. Then, in zero external field,
\[
\langle \phi_x\phi_y\rangle\ge0\qquad(x,y\in\mathbb T_L^d),
\tag{2.5}
\]
\[
\langle \phi_x^2\phi_y^2\rangle
\ge \langle\phi_x^2\rangle\langle\phi_y^2\rangle
\qquad(x,y\in\mathbb T_L^d),
\tag{2.6}
\]
and for distinct \(x,y,z\),
\[
\langle \phi_x^2\phi_y\phi_z\rangle
\ge \langle\phi_x^2\rangle\langle\phi_y\phi_z\rangle .
\tag{2.7}
\]
These are the GKS (Griffiths–Kelly–Sherman) inequalities in the Ginibre formulation
[Ginibre]. They hold for any even single-site measure with finite moments and any
non-negative symmetric pair couplings \(J_{xy}\).

**Proof.** This is Ginibre's general formulation of Griffiths' inequalities: write the
measure in the symmetric ferromagnetic form (2.3); the evenness of \(W\) and
\(J_{xy}\ge0\) are exactly Ginibre's hypotheses. \(\square\)

### Corollary 2.3 (Monotonicity)

Under the hypotheses of Theorem 2.2:

(a) For every coordinatewise increasing bounded \(F\), adding a nonnegative field
\(h\ge0\) makes the measure stochastically larger; in particular
\[
\frac{\partial}{\partial h_y}\langle F\rangle_h
=\operatorname{Cov}_h(F,\phi_y)\ge0,\qquad
\frac{\partial}{\partial h_y}\langle\phi_x\rangle_h
=\langle\phi_x\phi_y\rangle_h-\langle\phi_x\rangle_h\langle\phi_y\rangle_h\ge0 .
\tag{2.8}
\]

(b) In zero field, for every \(x\),
\[
\frac{\partial}{\partial m^2}\langle\phi_x^2\rangle_{\mu}
=-\frac12\sum_{y\in\mathbb T_L^d}
\Bigl(\langle\phi_x^2\phi_y^2\rangle-\langle\phi_x^2\rangle\langle\phi_y^2\rangle\Bigr)
\le0 .
\tag{2.9}
\]

**Proof.** (a) follows from FKG after tilting by \(e^{(h'-h)\cdot\phi}\) for \(h'\ge h\);
equivalently differentiate.
(b) Differentiate the partition function with respect to \(m^2\):
\(\partial_{m^2}\langle\phi_x^2\rangle
=-\frac12\sum_y(\langle\phi_x^2\phi_y^2\rangle-\langle\phi_x^2\rangle\langle\phi_y^2\rangle)\).
For \(y\ne x\) the summand is non-negative by (2.6); for \(y=x\) it is
\(\operatorname{Var}(\phi_x^2)\ge0\). \(\square\)

### Theorem 2.4 (sharpness: GKS and FKG fail for every \(s>1\))

Let \(s>1\), \(d\ge1\). There exist an even torus \(L\) (in fact \(L=4\) in \(d=1\) for
\(s=2\)), an integer vector \(z\ne0\), and \(m^2>0\) such that for the purely quadratic
potential \(V(u)=\frac12m^2u^2\) (\(\lambda=0\)) the Gaussian covariance
\(C=(L_s+m^2I)^{-1}\) satisfies
\[
C_{0,z}<0 .
\tag{2.10}
\]
Consequently \(\langle\phi_0\phi_z\rangle<0\), so both GKS I (2.5) and FKG (2.4)
(with \(f(\phi)=\phi_0\), \(g(\phi)=\phi_z\)) fail. In the explicit case \(d=1,L=4,s=2\),
\[
C_{0,2}=\frac{2(8-m^2)}{m^2(m^2+4)(m^2+16)},
\tag{2.11}
\]
which is negative precisely for \(m^2>8\); at \(m^2=16\) it equals \(-1/640\). The same
conclusion holds for \(\lambda>0\) sufficiently small and fixed \(m^2>16\), by continuity
of the finite-dimensional integral in \(\lambda\); hence the failure is not an artefact
of \(\lambda=0\).

**Proof.** By the exact d=1 kernel (1.6)–(1.7) and its proof (repository Part VI,
Theorem 3), for every \(s>1\) some off-diagonal coefficient \(k_s(n)\) is positive:
if \(s=N\in\mathbb N\), \(N\ge2\), then \(k_N(2)=\binom{2N}{N+2}>0\); if
\(s\in(m,m+1)\) with \(m\in\mathbb N\), \(m\ge1\), then
\(\operatorname{sgn}k_s(m)=-\operatorname{sgn}k_s(m+1)\), and one of \(k_s(m),k_s(m+1)\)
is positive. Let \(n\ne0\) satisfy \(k_s(n)>0\). On an even torus of large side \(L\),
\((L_s)_{0,z}=k_s(z)+\sum_{\ell\ne0}k_s(z+\ell L)\). The tail (1.7) is
\(O(|z+\ell L|^{-1-2s})\), and \(\sum_{\ell\ne0}|z+\ell L|^{-1-2s}\to0\) as \(L\to\infty\).
Thus for sufficiently large \(L\), \((L_s)_{0,z}>0\). Write
\[
C=(m^2I+L_s)^{-1}=m^{-2}I-m^{-4}L_s+O(m^{-6})
\]
in operator norm as \(m^2\to\infty\) (here \(\|L_s\|_{\ell^2}\le(4d)^s\) is bounded
uniformly in \(L\)). Hence \(C_{0,z}=-m^{-4}(L_s)_{0,z}+O(m^{-6})<0\) for large
\(m^2\).

For \(d=1,L=4,s=2\), \(L_2=L_1^2\) with
\[
L_1=\begin{pmatrix}2&-1&0&-1\\-1&2&-1&0\\0&-1&2&-1\\-1&0&-1&2\end{pmatrix},
\qquad
L_2=\begin{pmatrix}6&-4&2&-4\\-4&6&-4&2\\2&-4&6&-4\\-4&2&-4&6\end{pmatrix}.
\]
A direct inversion of \(L_2+m^2I\) gives the entries
\(C_{00}=(m^4+14m^2+16)/[m^2(m^2+4)(m^2+16)]\),
\(C_{01}=4/[m^2(m^2+16)]\), and (2.11). At \(m^2=16\),
\(C=(1/640)\begin{pmatrix}31&5&-1&5\\5&31&5&-1\\-1&5&31&5\\5&-1&5&31\end{pmatrix}\).
Continuity in \(\lambda\): the partition function is analytic in \(\lambda>0\) in a
neighborhood of \(0^+\) on a finite torus (quartic perturbation with Gaussian tail), so
\(C_{0,2}(\lambda)\to C_{0,2}(0)<0\). \(\square\)

**Remark 2.5.** The threshold \(s=1\) for GKS/FKG is thus the same as the
reflection-positivity threshold \(0<s\le1\) proved in the repository (`m1`, `m8`) and in
DGR; for \(s>1\) the spectral fractional Laplacian is not a Markov generator and the
couplings change sign. For \(0<s\le1\) all correlation inequalities above hold without
any restriction on the sign of the renormalised mass \(m^2-r\), because the quartic term
keeps \(W\) confining and even.

---

## 3. Fractional Gaussian domination and infrared bounds

We use the following standard consequence of reflection positivity.

### Lemma 3.1 (FSS/FILS chessboard estimate)

Let \(L\) be even, and let \(0<s\le1\). Let \(A_x\ge0\), \(x\in\mathbb T_L^d\), be
nonnegative measurable single-site functions with
\(0<\int e^{-\frac12\langle\phi,L_s\phi\rangle}\prod_xA_x(\phi_x)d\phi<\infty\).
Then
\[
\int e^{-\frac12\langle\phi,L_s\phi\rangle}\prod_{x\in\mathbb T_L^d}A_x(\phi_x)\,d\phi
\le
\prod_{y\in\mathbb T_L^d}
\left(
\int e^{-\frac12\langle\phi,L_s\phi\rangle}
\prod_{x\in\mathbb T_L^d}A_y(\phi_x)\,d\phi
\right)^{1/|\mathbb T_L^d|} .
\tag{3.1}
\]
This is the chessboard estimate of Fröhlich–Simon–Spencer [FSS], extended to
long-range interactions by Fröhlich–Israel–Lieb–Simon [FILS]. The hypothesis needed
of the interaction is that for every coordinate bond reflection \(\theta\) the
cross-interaction matrix \(K^{(\theta)}_{xy}=H_{s,L}(x-\theta y)\) is positive
semidefinite; we verified this in Lemma 1.3(iii). Under this hypothesis the
cross-interaction kernel \(e^{\sum J_{xy}\phi_x\phi_y}\) is positive semidefinite
(expand in monomials / use the feature map of a positive-semidefinite matrix), and
the standard repeated Cauchy–Schwarz proof across the coordinate midplanes yields
(3.1). In more detail, splitting the torus across one bond hyperplane and writing
the cross interaction as \(\phi_+^TK\phi_-\) with \(K\) PSD gives, for arbitrary
nonnegative \(A_\pm\) on the two halves,
\[
\Bigl(\int A_+(\phi_+)A_-(\phi_-)\,d\mu_{L_s}\Bigr)^2
\le
\Bigl(\int A_+(\phi_+)A_+(\theta\phi_-)\,d\mu_{L_s}\Bigr)
\Bigl(\int A_-(\theta\phi_+)A_-(\phi_-)\,d\mu_{L_s}\Bigr),
\]
by Cauchy–Schwarz in the positive-semidefinite kernel
\((\phi_+,\phi_-)\mapsto e^{\phi_+^TK\phi_-}\). Applying this successively to the
coordinate midplanes gives (3.1); see FSS [FSS], FILS [FILS], and Brydges' lecture
notes. No new claim is made for the chessboard lemma itself.

### Theorem 3.2 (fractional infrared bound / Gaussian domination)

Let \(d\ge1\), \(L\) even, \(0<s\le1\), and let \(V\) be measurable, bounded below, with
\(e^{-V}\in L^1(\mathbb R)\) and \(e^{-V(u)}\le C e^{-a|u|}\) at infinity for some
\(a>0\) (in particular \(V(u)=\frac12(m^2-r)u^2+\frac{\lambda}{4}u^4\), \(\lambda>0\),
\(r\in\mathbb R\)). Let \(\mu=\mu_{s,L,V}\) be the probability measure (1.2). Then for
every \(h:\mathbb T_L^d\to\mathbb R\) with \(\sum_xh_x=0\),
\[
\boxed{\displaystyle
\log\mathbb E_{\mu}\exp\Bigl(\sum_{x\in\mathbb T_L^d}h_x\phi_x\Bigr)
\ \le\ \frac12\sum_{k\ne0}\frac{|\hat h(k)|^2}{\lambda_s(k)}
=\frac12\langle h,L_s^+h\rangle .}
\tag{3.2}
\]
Consequently, writing
\(\hat C_L(k)=\sum_{z\in\mathbb T_L^d}e^{-2\pi i k\cdot z/L}
\operatorname{Cov}_\mu(\phi_0,\phi_z)\) for \(k\ne0\),
\[
0\le \hat C_L(k)\le \frac1{\lambda_s(k)},\qquad k\ne0.
\tag{3.3}
\]
For every \(x,y\in\mathbb T_L^d\),
\[
\mathbb E_\mu[(\phi_x-\phi_y)^2]
\le 2\bigl(G_s^L(0)-G_s^L(x-y)\bigr),
\tag{3.4}
\]
where \(G_s^L\) is the pseudoinverse kernel (1.1). Finally,
\[
\boxed{\displaystyle
\mathbb E_\mu\Bigl[\frac12\langle\phi,L_s\phi\rangle\Bigr]
\le \frac{|\mathbb T_L^d|-1}{2}.
}
\tag{3.5}
\]
In particular (3.5) is uniform in \(m^2,r,\lambda>0\) and in the size \(L\).

**Proof.** Let \(A=e^{-V}\). For \(g:\mathbb T_L^d\to\mathbb R\) define
\[
I(g):=\int e^{-\frac12\langle\phi,L_s\phi\rangle}
\prod_{x\in\mathbb T_L^d}A(\phi_x-g_x)\,d\phi .
\]
By Lemma 3.1 with \(A_x=A(\cdot-g_x)\),
\[
I(g)\le
\prod_{y\in\mathbb T_L^d}
\left(
\int e^{-\frac12\langle\phi,L_s\phi\rangle}
\prod_{x\in\mathbb T_L^d}A(\phi_x-g_y)\,d\phi
\right)^{1/|\mathbb T_L^d|}.
\]
For each fixed \(y\), the constant shift \(\phi_x\mapsto\phi_x+g_y\) leaves
\(\langle\phi,L_s\phi\rangle\) invariant because \(L_s1=0\), and turns the integral
in the product into \(I(0)=Z\). Hence \(I(g)\le Z\).

On the other hand, shifting \(\phi\mapsto\phi+g\) in the definition of \(I(g)\)
(using that \(L_s\) is symmetric) gives
\[
I(g)
=e^{-\frac12\langle g,L_sg\rangle}
\int e^{-\frac12\langle\phi,L_s\phi\rangle}
e^{-\langle\phi,L_sg\rangle}\prod_xA(\phi_x)\,d\phi
=e^{-\frac12\langle g,L_sg\rangle}Z\,
\mathbb E_\mu\bigl[e^{-\langle\phi,L_sg\rangle}\bigr].
\]
Therefore, for every \(g\),
\[
\log\mathbb E_\mu e^{-\langle\phi,L_sg\rangle}
\le \frac12\langle g,L_sg\rangle.
\tag{3.6}
\]
Given \(h\) with \(\sum_xh_x=0\), choose \(g=L_s^+h\) (extended by zero on
constants, so that \(L_sg=h\)). Replacing \(g\) by \(-g\) in (3.6) and using
\(\langle g,L_sg\rangle=\langle h,L_s^+h\rangle\) gives (3.2).

For (3.3), apply (3.2) with \(h_x=a\cos(2\pi k\cdot x/L)+b\sin(2\pi k\cdot x/L)\),
\(k\ne0\). The quadratic term in \(a,b\) is the Fourier coefficient of the covariance,
and the linear term vanishes by translation invariance (or follows by comparing \(h\)
and \(-h\)); equivalently one may use complexification. Thus
\(\hat C_L(k)\le1/\lambda_s(k)\). Positivity of \(\hat C_L(k)\) follows because it is
the variance of the real Fourier mode divided by \(|\mathbb T_L^d|\) (or from positive
definiteness of the covariance). (3.4) follows by taking \(h=\delta_x-\delta_y\), for
which \(\langle h,L_s^+h\rangle=2(G_s^L(0)-G_s^L(x-y))\).

For (3.5), use (1.5): since \(\mu\) is translation invariant,
\[
\mathbb E[\langle\phi,L_s\phi\rangle]
=\frac12\sum_{x,y}H_{s,L}(x-y)\mathbb E[(\phi_x-\phi_y)^2]
\le \sum_{x,y}H_{s,L}(x-y)\bigl(G_s^L(0)-G_s^L(x-y)\bigr).
\]
For fixed \(x\), using \(\sum_{z\ne0}H_{s,L}(z)=S_L=(L_s)_{xx}\) and
\(L_sG_s^L=I-\frac1{|\mathbb T_L^d|}P_0\),
\[
\sum_{y}H_{s,L}(x-y)\bigl(G_s^L(0)-G_s^L(x-y)\bigr)
=(L_sG_s^L)_{xx}=1-\frac1{|\mathbb T_L^d|}.
\]
Summing over \(x\) yields
\(\mathbb E[\langle\phi,L_s\phi\rangle]\le|\mathbb T_L^d|-1\), proving (3.5).
\(\square\)

### Corollary 3.3 (sharpness and failure for the constant mode)

(a) In the Gaussian quadratic case \(V(u)=\frac12m^2u^2\) (\(\lambda=0\), \(m^2>0\)), the
measure has covariance \(C=(L_s+m^2I)^{-1}\); hence \(\hat C_L(k)=1/(\lambda_s(k)+m^2)
<1/\lambda_s(k)\) for \(k\ne0\), and as \(m^2\downarrow0\),
\[
\mathbb E_\mu[\langle\phi,L_s\phi\rangle]
=\sum_{k\ne0}\frac{\lambda_s(k)}{\lambda_s(k)+m^2}
\longrightarrow |\mathbb T_L^d|-1,
\]
so (3.3) and (3.5) are saturated.

(b) The bound (3.2) cannot be extended to sources with nonzero total mass: for
\(h\equiv1\) in the Gaussian case,
\[
\operatorname{Var}_\mu(\phi(h))=\frac{|\mathbb T_L^d|}{m^2},
\]
which is arbitrarily large as \(m^2\downarrow0\), while \(L_s^+\) is undefined on
constants. The restriction \(\sum h_x=0\) is essential.

**Remark 3.4 (scaling form and normalisation for DGR).** On the lattice
\(\Lambda_{\varepsilon,M}=(\varepsilon\mathbb Z)^d/(M\mathbb Z)^d\), let
\(L_{s,\varepsilon}=(-\Delta_\varepsilon)^s\) be the matrix with symbol
\(q_\varepsilon(k)^{2s}\), where \(q_\varepsilon(k)^2=\sum_j\varepsilon^{-2}(2-2\cos(\varepsilon k_j))\).
The theorems of §3 are stated for the **normalised** action
\[
S^{\rm norm}_{\varepsilon,M}(\phi)
:=\varepsilon^d\sum_x\Bigl[\frac12\phi(x)(L_{s,\varepsilon}\phi)(x)
+\frac{m^2}{2}\phi(x)^2+\frac{\lambda}{4}\phi(x)^4
-\frac{r_{\varepsilon,M}}{2}\phi(x)^2\Bigr],
\]
meaning the measure \(Z^{-1}e^{-cS^{\rm norm}}\) with \(c=1\); its kinetic term
is \(\frac12\varepsilon^d\langle\phi,L_{s,\varepsilon}\phi\rangle_{\rm count}\)
with respect to the **unweighted** counting inner product
\(\langle f,g\rangle_{\rm count}=\sum_x f_xg_x\). This is the DGR/2 convention,
not DGR's actual action: DGR's action (7.1) below carries an overall factor
\(2\varepsilon^d\), i.e. \(S_{\rm DGR}=2S^{\rm norm}\), so their measure is
\(Z^{-1}e^{-2S^{\rm norm}}\). Multiplying an action by a constant does not leave
the probability measure invariant, so the constants must be tracked.

Since the argument of Theorem 3.2 uses only positivity of the quadratic form and
a confining single-site potential, it applies to \(cS^{\rm norm}\) for every
\(c>0\) with the replacement \(L\mapsto c\varepsilon^dL_{s,\varepsilon}\), and
gives for every mean-zero \(h\) on \(\Lambda_{\varepsilon,M}\)
\[
\log\mathbb E_{c}e^{\sum_xh_x\phi_x}
\le\frac{1}{2c}\bigl\langle h,(\varepsilon^dL_{s,\varepsilon})^{+}h\bigr\rangle_{\rm count},
\qquad
\mathbb E_{c}\Bigl[\frac{\varepsilon^d}{2}\langle\phi,L_{s,\varepsilon}\phi\rangle_{\rm count}\Bigr]
\le\frac{|\Lambda_{\varepsilon,M}|-1}{2c}.
\tag{3.7}
\]
Thus the \(c=1\) case of (3.7) is the bound for the normalised DGR/2 action
\(S^{\rm norm}\), whereas for DGR's actual \(c=2\) action both right-hand sides
are **half** of (3.7); the DGR-specialised statements are (7.2)–(7.3). No
condition on \(r_{\varepsilon,M}\in\mathbb R\) is needed: the potential is bounded
below (with \(\lambda>0\)) and the bounds are independent of it. Equivalently,
with \(\psi=\varepsilon^{(d-2s)/2}\phi\), the kinetic form
\(\varepsilon^d\langle\phi,L_{s,\varepsilon}\phi\rangle_{\rm count}\) equals
the unit-lattice form \(\langle\psi,L_s^{\rm unit}\psi\rangle_{\rm count}\); the
potential becomes a confining quartic-dominated single-site potential when
\(2s<d\). For DGR's finite-volume fractional \(\Phi^4_3\) lattice measures
\(\nu_{\varepsilon,M}\) (with any mass renormalisation
\(r_{\varepsilon,M}\in\mathbb R\) and even \(M/\varepsilon\) for the chessboard
step), (3.7) with \(c=2\) gives the exact kinetic-energy bound
\[
\mathbb E_{\nu_{\varepsilon,M}}\Bigl[\varepsilon^3\sum_x\phi(x)(-\Delta_\varepsilon)^s\phi(x)\Bigr]
\le\frac{|\Lambda_{\varepsilon,M}|-1}{2}
=\frac12\Bigl(\frac{M^3}{\varepsilon^3}-1\Bigr)
\]
(equivalently, the half-normalised kinetic term is at most
\(\frac14((M/\varepsilon)^3-1)\), half of the \(c=1\) value). This grows as
\(\varepsilon^{-3}\) at fixed physical volume, as expected for the ultraviolet
kinetic energy. This is a finite-lattice identity only; no continuum limit or OS
statement is asserted here.

---

## 4. Infinite-volume fractional Green function and covariance bound

Define for \(2s<d\)
\[
G_s(x)=\frac1{(2\pi)^d}\int_{[-\pi,\pi]^d}
\frac{e^{ik\cdot x}}{(\sum_{j=1}^d(2-2\cos k_j))^s}\,dk,\qquad x\in\mathbb Z^d.
\tag{4.1}
\]

### Theorem 4.1 (sharp threshold and asymptotic)

Let \(d\ge1\), \(s>0\). The integral defining \(G_s(0)\) converges iff \(2s<d\).
For \(0<2s<d\), \(G_s\in L^\infty(\mathbb Z^d)\), and as \(|x|\to\infty\),
\[
G_s(x)=\frac{\Gamma((d-2s)/2)}{4^s\pi^{d/2}\Gamma(s)}
|x|^{2s-d}+o(|x|^{2s-d}).
\tag{4.2}
\]
If \(2s=d\) the divergence is logarithmic; if \(2s>d\) it is a power divergence.

**Proof.** Near \(k=0\), \(\ell(k)=\sum_j(2-2\cos k_j)=|k|^2+O(|k|^4)\), so
\(\ell(k)^{-s}\asymp|k|^{-2s}\). Thus \(\int_{|k|<1}|k|^{-2s}dk<\infty\) iff
\(2s<d\); away from \(0\) the integrand is smooth. For the asymptotics write
\(k=u/|x|\), \(\hat x=x/|x|\):
\[
|x|^{d-2s}G_s(x)
=\frac1{(2\pi)^d}\int_{[-\pi|x|,\pi|x|]^d}
e^{iu\cdot\hat x}\frac{du}{\bigl(|x|^2\ell(u/|x|)\bigr)^s}.
\]
For \(|u_j|\le\pi|x|\) one has
\(|x|^2(2-2\cos(u_j/|x|))\ge c\,u_j^2\) with \(c>0\): if
\(|u_j|\le|x|\) use \(2-2\cos t\ge c' t^2\) for \(|t|\le1\); if
\(|u_j|\ge|x|\) use \(2-2\cos t\ge c'\) and \(|u_j|\le\pi|x|\).
Hence \(|x|^2\ell(u/|x|)\ge c\sum_j u_j^2\ge c'|u|^2\). The integrand is dominated
by \(C|u|^{-2s}\), which is integrable on \(\mathbb R^d\) iff \(2s<d\), and converges
pointwise to \(e^{iu\cdot\hat x}|u|^{-2s}\). Dominated convergence gives
\[
|x|^{d-2s}G_s(x)\longrightarrow
\frac1{(2\pi)^d}\int_{\mathbb R^d}e^{iu\cdot\hat x}|u|^{-2s}\,du
=\frac{\Gamma((d-2s)/2)}{4^s\pi^{d/2}\Gamma(s)},
\]
where the last identity is the standard Riesz-kernel Fourier transform (also recorded
in the repository volume `fractional_pde_findings.tex` for the continuum fractional
Laplacian). \(\square\)

### Corollary 4.2 (infinite-volume covariance bound)

Suppose \(2s<d\), \(L_j\to\infty\), and let \(\mu\) be a translation-invariant weak
limit of torus measures \(\mu_{s,L_j,V_j}\) with local second moments converging. Then
for every finitely supported real \(h:\mathbb Z^d\to\mathbb R\) with \(\sum_xh_x=0\),
\[
\sum_{x,y\in\mathbb Z^d}h_xh_y
\operatorname{Cov}_\mu(\phi_x,\phi_y)
\le \sum_{x,y\in\mathbb Z^d}h_xh_yG_s(x-y).
\tag{4.3}
\]
Equivalently, on the Fourier side the spectral measure of the centered covariance is
bounded above by \((\sum_j2-2\cos k_j)^{-s}\,dk/(2\pi)^d\) on \(k\ne0\) (a \(\delta\)-mass
at \(k=0\) is not excluded). In particular
\[
\mathbb E_\mu[(\phi_x-\phi_y)^2]
\le 2\bigl(G_s(0)-G_s(x-y)\bigr)\le 2G_s(0)<\infty,\qquad x,y\in\mathbb Z^d.
\tag{4.4}
\]
These bounds are independent of the potential \(V\) (in particular of the mass
renormalisation and of \(\lambda>0\)).

**Proof.** Fixed \(h\) supported in a finite box is a test on the torus once
\(L_j\) is large; pass the finite-volume bound (3.2) (or (3.4)) to the limit. The
one-point means of a translation-invariant measure are constant, so zero-sum \(h\)
annihilates them and the second moment of \(\phi(h)\) is its variance. \(\square\)

**Remark 4.3.** For \(d=1\), (4.1) can be evaluated explicitly:
\[
G_s(0)=\frac{\Gamma(1/2-s)}{4^s\sqrt\pi\,\Gamma(1-s)},\qquad 0<s<\frac12,
\tag{4.5}
\]
and \(G_s(n)\sim \Gamma(1-2s)\sin(\pi s)/\pi\,|n|^{2s-1}\) in agreement with the
repository d=1 Green-kernel theorem (`fractional_operator_spectral_theory_findings.tex`,
Theorem 6). Formula (4.2) extends that asymptotic to every \(d\) with \(2s<d\).
The threshold \(2s<d\) is exactly transience of the symmetric random walk with jump
kernel \(H_s(z)\asymp|z|^{-d-2s}\).

---

## 5. Fractional long-range \(O(N)\) spin model

The Gaussian-domination mechanism also applies to compact spins; this gives an exact
threshold for the fractional \(O(N)\) model and illustrates what the infrared bound does
and does not imply for the unbounded \(\Phi^4\) field.

Let \(N\ge1\), \(L\) even, \(0<s\le1\), \(\beta>0\). On the even torus consider the
\(O(N)\)-invariant probability measure
\[
d\mu_{\beta,L}^{(N)}(S)=\frac1{Z_{\beta,L}^{(N)}}
\exp\Bigl(-\frac{\beta}{2}\langle S,L_sS\rangle\Bigr)
\prod_{x\in\mathbb T_L^d}\delta(|S_x|-1)\,dS_x,
\tag{5.1}
\]
where \(dS_x\) denotes surface measure on the unit sphere \(\mathbb S^{N-1}\) (for
\(N=1\), \(\mathbb S^0=\{\pm1\}\) and the model is a long-range Ising model).
Set
\[
c_L(z):=\mathbb E_{\mu_{\beta,L}^{(N)}}[S_0\cdot S_z],\qquad
\hat c_L(k):=\sum_{z\in\mathbb T_L^d}e^{-2\pi ik\cdot z/L}c_L(z),
\tag{5.2}
\]
\[
G_{s,L}(0):=\frac1{|\mathbb T_L^d|}\sum_{k\ne0}\frac1{\lambda_s(k)}.
\tag{5.3}
\]

### Theorem 5.1 (spin-wave condensation and long-range order)

For every \(k\ne0\),
\[
0\le\hat c_L(k)\le \frac{N}{\beta\,\lambda_s(k)}.
\tag{5.4}
\]
Consequently
\[
\frac1{|\mathbb T_L^d|^2}\mathbb E\Bigl|\sum_{x\in\mathbb T_L^d}S_x\Bigr|^2
=\frac{\hat c_L(0)}{|\mathbb T_L^d|}
\ge 1-\frac{N}{\beta}G_{s,L}(0).
\tag{5.5}
\]
In particular, if \(2s<d\) and \(\beta>N G_s(0)\), then
\[
\liminf_{L\to\infty}
\frac1{|\mathbb T_L^d|^2}\mathbb E\Bigl|\sum_{x\in\mathbb T_L^d}S_x\Bigr|^2
\ge 1-\frac{N}{\beta}G_s(0)>0.
\tag{5.6}
\]
Thus for \(2s<d\) — that is, \(s<\frac12\) in \(d=1\), \(s<1\) in \(d=2\), and all
\(0<s\le1\) in \(d\ge3\) — there is a low-temperature phase with long-range order in
the sense of (5.6). By the standard FSS/Yor phase-coexistence consequences of the
infrared bound (we do not repeat the boundary-condition argument here), this yields
non-uniqueness of the \(O(N)\)-invariant Gibbs state and spontaneous symmetry breaking.
For nearest-neighbour \(O(N)\) spins
(\(s=1\)), (5.6) is the classical Fröhlich–Simon–Spencer theorem in \(d\ge3\); for
\(s<1\) it extends the threshold to \(2s<d\), i.e. \(\sigma=2s<d\) for interactions
\(J(z)\sim|z|^{-d-\sigma}\).

**Proof.** Apply the FSS Gaussian-domination argument to the \(N\)-component field
\(S\) with quadratic form \(\beta\langle S,L_sS\rangle\); the single-site reference
measure is \(\delta(|S|-1)dS\). Lemma 3.1 (with the same \(\epsilon\)-regularisation
of \(L_s\), or directly by FSS for compact spins) yields, for every \(h:\mathbb
T_L^d\to\mathbb R^N\) with \(\sum_x h_x=0\),
\[
\log\mathbb E\exp\Bigl(\sum_x h_x\cdot S_x\Bigr)
\le\frac{1}{2\beta}\sum_{a=1}^N\langle h^a,L_s^+h^a\rangle .
\]
Differentiating twice at \(h=0\) gives
\[
\mathbb E\Bigl|\sum_xu\,e^{2\pi ik\cdot x/L}\cdot S_x\Bigr|^2
\le\frac1\beta\sum_{a=1}^N\langle h^a,L_s^+h^a\rangle,
\]
choosing \(h_x\) in one component, \(h_x=u e^{2\pi ik\cdot x/L}\), \(|u|=1\). By \(O(N)\)-invariance,
\(\mathbb E[S_x^aS_y^b]=\delta_{ab}\frac1N c_L(x-y)\). The left side equals
\(|\mathbb T_L^d|\frac1N\hat c_L(k)\) and the right side equals
\(\frac{|\mathbb T_L^d|}{\beta\lambda_s(k)}\), giving (5.4). Finally
\[
\sum_{k\in\mathbb T_L^{d,*}}\hat c_L(k)=|\mathbb T_L^d|\,c_L(0)=|\mathbb T_L^d|,
\]
so \(\hat c_L(0)=|\mathbb T_L^d|-\sum_{k\ne0}\hat c_L(k)
\ge |\mathbb T_L^d|-\frac N\beta\sum_{k\ne0}\lambda_s(k)^{-1}\), which is (5.5).
Letting \(L\to\infty\), \(G_{s,L}(0)\to G_s(0)\) when \(2s<d\) by Riemann-sum
convergence and Theorem 4.1. \(\square\)

**Remark 5.2.** The theorem does **not** apply to unbounded \(\Phi^4\) spins to give a
phase transition: for compact spins the identity \(\langle S_0^2\rangle=1\) supplies the
lower bound \(\hat c_L(0)=|\mathbb T_L^d|-\sum_{k\ne0}\hat c_L(k)\), while for
\(\Phi^4\) the constant mode is controlled by the single-site potential and the
infrared bound gives only upper bounds on nonzero modes. This is why Theorem 2.4 and
Theorem 5.1 coexist: the infrared mechanism is sharp for the difference/transient
threshold \(2s<d\), but for \(\Phi^4\) it does not by itself determine whether the
constant mode condenses.

---

## 6. Massive uniqueness in every dimension and 1D decay

Let \(d\ge1\), \(0<s\le1\), \(\lambda>0\), \(m^2-r>0\). Write the Hamiltonian as
\[
H(\phi)=\sum_{x\in\mathbb Z^d}\frac{\lambda}{4}\phi_x^4
+\frac12\sum_{x,y\in\mathbb Z^d}M_{xy}\phi_x\phi_y,\qquad
M=L_s+(m^2-r)I,
\tag{6.1}
\]
where \(L_s=(-\Delta)^s\) is the spectral fractional Laplacian on \(\mathbb Z^d\). By
Lemma 1.2, \(M_{xy}=-H_s(x-y)\le0\) for \(x\ne y\) and
\[
S:=\sum_{z\ne0}H_s(z)<\infty,\qquad M_{xx}=S+m^2-r=:a .
\tag{6.2}
\]

### Theorem 6.1 (massive uniqueness in every dimension)

For every \(d\ge1\), every \(0<s\le1\), every \(\lambda>0\) and every \(m^2-r>0\),
the formal Hamiltonian (6.1) has a unique limit (DLR) Gibbs distribution \(\mu\) in
the class of tempered configurations (those with \(\sum_{y\ne x}H_s(x-y)|\phi_y|<\infty\)
for all \(x\); every translation-invariant measure with finite first moment is
tempered here), and its marginals satisfy
\(\sup_{x\in\mathbb Z^d}\mathbb E_\mu|\phi_x|<\infty\). In particular, the
thermodynamic torus limit is unique and no first-order phase transition occurs in the
strictly convex massive region \(m^2-r>0\).

**Proof.** We apply the Dobrushin–Wasserstein uniqueness theorem of Dorlas–Savoie
[DS25, Theorem 3.5] (see also Proposition 7.5 and Remark 7.4 there, which cover convex
perturbations of the Gaussian free field with long-range pair interactions
\(J(|x-y|)(\phi_x-\phi_y)^2\) with \(\sum_{z\ne0}J(z)<\infty\)). The interaction
\(M_{xy}\phi_x\phi_y\) is continuous (condition (C1)); on tempered configurations the
one-site quartic plus positive quadratic term gives finite local partition functions
with uniformly bounded first moments (conditions (C2)–(C3), in the formulation of
[DS25, §7.2]). It remains to verify the weak-dependence condition (3.12)–(3.13).

Given boundary values \(\eta_{\ne x}\), the conditional law of \(\phi_x\) has density
\[
\rho_{b_x}(u)=\frac{1}{Z(b_x)}
\exp\Bigl(-\frac a2u^2-\frac{\lambda}{4}u^4+b_xu\Bigr),\qquad
b_x=\sum_{y\ne x}H_s(x-y)\eta_y ,
\tag{6.3}
\]
with \(a=S+m^2-r>0\). We claim that
\[
W_1(\rho_b,\rho_{b'})\le \frac{|b-b'|}{a}.
\tag{6.4}
\]
Indeed, let \(U(u)=\frac a2u^2+\frac{\lambda}{4}u^4\), so \(U''\ge a\). For every
1-Lipschitz \(f\),
\[
\left|\frac{d}{db}\int f\,d\rho_b\right|
=\bigl|\operatorname{Cov}_{\rho_b}(f,u)\bigr|
\le \bigl(\operatorname{Var}_{\rho_b}f\bigr)^{1/2}
\bigl(\operatorname{Var}_{\rho_b}u\bigr)^{1/2}
\le \frac1a ,
\]
where the one-dimensional Brascamp–Lieb inequality gives
\(\operatorname{Var}_{\rho_b}f\le\mathbb E[|f'|^2/U'']\le1/a\) and
\(\operatorname{Var}_{\rho_b}u\le1/a\). Integrating in \(b\) and using the
Kantorovich–Rubinstein duality gives (6.4). Consequently, for two boundary
configurations \(\eta,\eta'\),
\[
W_1\bigl(\mu_x(\cdot|\eta),\mu_x(\cdot|\eta')\bigr)
\le\sum_{y\ne x}\frac{H_s(x-y)}{a}\,|\eta_y-\eta'_y| .
\tag{6.5}
\]
Thus (3.12)–(3.13) hold with \(\rho(u,v)=|u-v|\) and
\(r(y,x)=H_s(x-y)/a\ge0\), because
\[
\sum_{y\ne x}r(y,x)=\frac{S}{a}=\frac{S}{S+m^2-r}<1 .
\tag{6.6}
\]
Theorem 3.5 of [DS25] therefore yields existence and uniqueness of the limit Gibbs
distribution and the stated moment bound. \(\square\)

### Theorem 6.2 (1D algebraic decay for \(s>\frac12\))

Assume \(d=1\), \(0<s\le1\), \(\lambda>0\), \(s>\frac12\), and \(m^2-r>0\). Let \(\mu\)
be the unique DLR Gibbs measure from Theorem 6.1. Then, for every
\(0<\tilde\alpha<2s-1\), the covariances satisfy, uniformly in finite-volume boxes
\(\Lambda\subset\mathbb Z\) and boundary conditions,
\[
\bigl|\operatorname{Cov}_{\mu_\Lambda}(\phi_i,\phi_j)\bigr|
\le C_{\tilde\alpha}\,\bigl(1+|i-j|^{2+\tilde\alpha}\bigr)^{-1}.
\tag{6.7}
\]
In particular the unique infinite-volume Gibbs measure \(\mu\) has algebraic decay of
correlations in this range.

**Proof.** The exact d=1 kernel (1.6)–(1.7) gives \(k_s(n)<0\) for \(n\ne0\),
\(k_s(0)=\sum_{n\ne0}|k_s(n)|\), and
\[
|M_{ij}|=|k_s(i-j)|\lesssim\frac1{|i-j|^{1+2s}+1}
=\frac1{|i-j|^{2+\alpha}+1},\qquad \alpha:=2s-1>0 .
\tag{6.8}
\]
For \(s=1\), \(k_1(\pm1)=-1\), \(k_1(0)=2\), and the same bound holds. The
single-site potential \(\psi_i(u)=\frac{\lambda}{4}u^4\) is strictly convex
(\(\psi_i^b=0\)); the quadratic matrix \(M=L_s+(m^2-r)I\) satisfies the strict
diagonal-dominance inequality
\[
\sum_{j\ne i}|M_{ij}|+(m^2-r)=M_{ii},
\tag{6.9}
\]
as already used in (6.6). Hence assumptions (1.2)–(1.4) of Menz–Nittka [MN14] hold,
and their Theorem 1.4 yields (6.7). \(\square\)

### Proposition 6.3 (uniform variance input)

In the situation of Theorem 6.1 with \(m^2-r>0\), every finite-volume Gibbs measure
\(\mu_\Lambda\) (with any fixed boundary condition) satisfies the Brascamp–Lieb
covariance bound
\[
\langle f,\operatorname{Cov}_{\mu_\Lambda}f\rangle
\le \langle f,M_\Lambda^{-1}f\rangle\qquad(f:\Lambda\to\mathbb R),
\tag{6.10}
\]
where \(M_\Lambda\) is the Dirichlet restriction of \(M=L_s+(m^2-r)I\) to \(\Lambda\)
(equivalently \(\operatorname{Cov}_{\mu_\Lambda}\preceq M_\Lambda^{-1}\) in Loewner
order). In particular
\(\operatorname{Var}_{\mu_\Lambda}(\phi_x)\le(M_\Lambda^{-1})_{xx}\le(m^2-r)^{-1}\)
uniformly in \(\Lambda\) and boundary conditions. In particular the finite-volume
measures are tight and admit DLR accumulation points.

**Proof.** The potential is strictly convex: its Hessian is
\(L_s^{(\Lambda)}+\operatorname{diag}(3\lambda\phi_x^2)+(m^2-r)I
\ge (m^2-r)I>0\). The Brascamp–Lieb inequality for log-concave measures
[Brascamp–Lieb 1976] gives
\[
\operatorname{Cov}(f,g)\le
\mathbb E\bigl[\nabla f^T(\nabla^2S)^{-1}\nabla g\bigr]
\]
for all smooth \(f,g\); since \(\nabla^2S\succeq M_\Lambda\), this yields (6.10).
\(\square\)

**Remark 6.4.** The threshold \(s>\frac12\) in Theorem 6.2 is exactly the condition
that the interaction decay \(|i-j|^{-1-2s}\) be faster than \(|i-j|^{-2}\), the
Dyson/Menz–Nittka regime; for \(s\le\frac12\) the Menz–Nittka theorem gives no decay
rate, but Theorem 6.1 still gives uniqueness in the convex massive region
\(m^2-r>0\). The results of §§2–4 do not require \(m^2-r>0\). For \(m^2-r\le0\) the
single-site potential is not convex and phase transitions are not excluded (e.g. in
the Dyson regime \(s\le\frac12\) in \(d=1\)); the present report makes no claim
there.

---

## 7. Consequences for the DGR fractional \(\Phi^4_3\) lattice measures

DGR [Duch–Gubinelli–Rinaldi] define, for \(d=3\), \(\varepsilon\in2^{-\mathbb N_0}\),
\(M\in\mathbb N\), \(\mathbb T_{\varepsilon,M}^3=(\varepsilon\mathbb Z)^3/(M\mathbb Z)^3\),
the finite-lattice measure
\[
\nu_{\varepsilon,M}(d\phi)=\frac{1}{Z_{\varepsilon,M}}
e^{-S_{\varepsilon,M}(\phi)}\prod_{x\in\mathbb T_{\varepsilon,M}^3}d\phi(x),
\]
with
\[
S_{\varepsilon,M}(\phi)=2\varepsilon^3\sum_{x\in\mathbb T_{\varepsilon,M}^3}
\Bigl[\frac12\phi(x)(-\Delta_\varepsilon)^s\phi(x)
+\frac{m^2}{2}\phi(x)^2+\frac{\lambda}{4}\phi(x)^4
-\frac{r_{\varepsilon,M}}{2}\phi(x)^2\Bigr],
\tag{7.1}
\]
which is DGR (1.2) with the overall factor \(2\varepsilon^3\); here
\((-\Delta_\varepsilon)^s\) is the spectral fractional Laplacian (the \(s\)-th
power of the nearest-neighbour discrete Laplacian), \(s\in(3/4,1]\), \(m>0\),
\(\lambda>0\), and \(r_{\varepsilon,M}\in\mathbb R\) is a mass renormalisation.
For later use define the normalised (DGR/2) action
\[
S^{\rm norm}_{\varepsilon,M}(\phi):=\frac12S_{\varepsilon,M}(\phi)
=\varepsilon^3\sum_{x\in\mathbb T_{\varepsilon,M}^3}
\Bigl[\frac12\phi(x)(-\Delta_\varepsilon)^s\phi(x)
+\frac{m^2}{2}\phi(x)^2+\frac{\lambda}{4}\phi(x)^4
-\frac{r_{\varepsilon,M}}{2}\phi(x)^2\Bigr].
\]
The measure \(\nu_{\varepsilon,M}\) is \(Z_{\varepsilon,M}^{-1}e^{-2S^{\rm norm}}\),
not \(Z^{-1}e^{-S^{\rm norm}}\): multiplying the action by a constant changes the
measure. Accordingly every bound below is first written for DGR's actual
normalisation \(c=2\), with the normalised \(c=1\) version given explicitly
alongside; write \(\mathbb E_{\nu_{\varepsilon,M}}\) for the former and
\(\mathbb E^{\rm norm}\) for the latter.

The present report gives the following exact finite-lattice statements for these
measures, valid for every \(\varepsilon,M\) with even \(M/\varepsilon\) (and
transferred to odd sizes by standard approximation if desired):

1. **FKG and Ginibre/GKS:** for every \(r_{\varepsilon,M}\in\mathbb R\),
   \(\nu_{\varepsilon,M}\) satisfies the FKG inequalities (2.4) and, because the
   single-site potential \(\frac12(m^2-r_{\varepsilon,M})u^2+\frac{\lambda}{4}u^4\) is
   even, the GKS inequalities (2.5)–(2.7), with the non-negative pair interactions
   \(J_{\varepsilon}(x-y)=2\varepsilon^3 H_{s,\varepsilon}(x-y)\ge0\) (for the
   actual DGR action \(S_{\varepsilon,M}\); in the normalised \(c=1\) convention
   the factor is \(\varepsilon^3\)). In particular
   \[
   \mathbb E_{\nu_{\varepsilon,M}}[\phi(x)\phi(y)]\ge0,\qquad
   \mathbb E_{\nu_{\varepsilon,M}}[\phi(x)^2\phi(y)^2]\ge
   \mathbb E[\phi(x)^2]\,\mathbb E[\phi(y)^2].
   \]
2. **Fractional infrared bound:** for every mean-zero \(h\) on
   \(\mathbb T_{\varepsilon,M}^3\),
   \[
   \log\mathbb E_{\nu_{\varepsilon,M}}
   \exp\Bigl(\sum_x h_x\phi(x)\Bigr)
   \le\frac14\bigl\langle h,(\varepsilon^3L_{s,\varepsilon})^{+}h\bigr\rangle_{\rm count}
   =\frac{1}{4M^3}\sum_{k\ne0}\frac{|\hat h(k)|^2}{q_\varepsilon(k)^{2s}},
   \tag{7.2}
   \]
   where \(\langle f,g\rangle_{\rm count}=\sum_x f_xg_x\) is the unweighted
   counting inner product, \(L_{s,\varepsilon}=(-\Delta_\varepsilon)^s\) has
   symbol \(q_\varepsilon(k)^{2s}\), and \(\hat h(k)=\sum_xe^{-ikx}h_x\) is the
   unnormalised DFT. Indeed, (3.7) with \(c=2\) and \(d=3\) gives
   \(\frac{1}{2c}=\frac14\), and Parseval together with
   \(|\mathbb T_{\varepsilon,M}^3|=M^3/\varepsilon^3\) gives
   \(\langle h,(\varepsilon^3L_{s,\varepsilon})^{+}h\rangle_{\rm count}
   =\frac{1}{M^3}\sum_{k\ne0}|\hat h(k)|^2/q_\varepsilon(k)^{2s}\).
   For the normalised \(c=1\) action \(S^{\rm norm}_{\varepsilon,M}\) the right
   side is twice as large:
   \[
   \log\mathbb E^{\rm norm}\exp\Bigl(\sum_xh_x\phi(x)\Bigr)
   \le\frac12\bigl\langle h,(\varepsilon^3L_{s,\varepsilon})^{+}h\bigr\rangle_{\rm count}
   =\frac{1}{2M^3}\sum_{k\ne0}\frac{|\hat h(k)|^2}{q_\varepsilon(k)^{2s}} .
   \]
3. **Kinetic-energy bound:** for DGR's actual \(c=2\) measure,
   \[
   \mathbb E_{\nu_{\varepsilon,M}}
   \Bigl[\varepsilon^3\sum_{x}\phi(x)(-\Delta_\varepsilon)^s\phi(x)\Bigr]
   \le \frac{|\mathbb T_{\varepsilon,M}^3|-1}{2}
   =\frac12\Bigl(\frac{M^3}{\varepsilon^3}-1\Bigr),
   \tag{7.3}
   \]
   equivalently
   \[
   \mathbb E_{\nu_{\varepsilon,M}}
   \Bigl[\frac{\varepsilon^3}{2}\sum_{x}\phi(x)(-\Delta_\varepsilon)^s\phi(x)\Bigr]
   \le \frac{|\mathbb T_{\varepsilon,M}^3|-1}{4}.
   \]
   For the normalised \(c=1\) action \(S^{\rm norm}_{\varepsilon,M}\) the bound is
   twice as large: \(\mathbb E^{\rm norm}[\frac{\varepsilon^3}{2}\sum_x\phi(x)(-\Delta_\varepsilon)^s\phi(x)]
   \le\frac{|\mathbb T_{\varepsilon,M}^3|-1}{2}\) (equivalently
   \(\le|\mathbb T_{\varepsilon,M}^3|-1\) for
   \(\varepsilon^3\sum_x\phi(x)(-\Delta_\varepsilon)^s\phi(x)\)). These bounds
   are independent of \(r_{\varepsilon,M}\), \(\lambda\), \(m\), and diverge
   as \(\varepsilon^{-3}\) at fixed physical volume, matching the ultraviolet
   divergence of the free kinetic energy.
4. **Infinite-volume covariance bound (conditional):** if a torus limit with local
   second-moment convergence is taken along even sizes and \(2s<3\), then:
   for the normalised \(c=1\) action \(S^{\rm norm}_{\varepsilon,M}\), the limit
   covariance satisfies (4.3)–(4.4) with \(G_s\) from (4.1),
   \[
   \sum_{x,y}h_xh_y\operatorname{Cov}(\phi_x,\phi_y)
   \le\sum_{x,y}h_xh_yG_s(x-y),\qquad
   \mathbb E[(\phi_x-\phi_y)^2]\le2\bigl(G_s(0)-G_s(x-y)\bigr);
   \]
   for DGR's actual \(c=2\) measures \(\nu_{\varepsilon,M}\), all right-hand sides
   are **half** of these:
   \[
   \sum_{x,y}h_xh_y\operatorname{Cov}_{\nu}(\phi_x,\phi_y)
   \le\frac12\sum_{x,y}h_xh_yG_s(x-y),\qquad
   \mathbb E_{\nu}[(\phi_x-\phi_y)^2]\le G_s(0)-G_s(x-y)
   \]
   (on the torus this is
   \(\operatorname{Var}_{\nu}(\phi(h))\le\frac12\langle h,(\varepsilon^3L_{s,\varepsilon})^{+}h\rangle_{\rm count}\),
   then pass to the limit). For \(s\in(3/4,1]\) one has
   \(2s\in(1.5,2]<3\), so \(G_s(0)<\infty\) and the increment bound is a
   nontrivial uniform bound.

**What these results do not establish.** They are finite-lattice theorems and their
immediate thermodynamic-limit corollaries. They do not prove:
- that the DGR continuum accumulation points are rotation invariant, unique, or
  satisfy the full OS axioms;
- that the fractional \(\Phi^4_3\) continuum limit has a mass gap or exponential
  clustering (the infinite-volume bound (4.3) has a massless kernel \(G_s\));
- the existence or absence of a phase transition for the double-well fractional
  \(\Phi^4\) model;
- any replacement of the DGR renormalisation analysis by a purely Gaussian argument.
In particular the FKG/GKS and IR bounds are compatible with both a symmetric massive
phase and a broken phase; the constant mode is not controlled by (3.2).

---

## 8. Deterministic verification

The script `verify.py` in this directory performs exact symbolic and deterministic
numerical checks; its full output is saved in `verification_output.txt`. It checks:

1. **Exact d=1 kernel signs, tails and moments** (sympy): formula (1.6), the values
   \(k_{1/2}(n)=-4/[\pi(4n^2-1)]\), \(k_{1/2}(n)<0\) for \(1\le n\le5\),
   \(k_2(1)=-4\), \(k_2(2)=+1\), the tail constant in (1.7), and the Hausdorff
   moment identity (1.8) (symbolically, for general \(s,n\)).
2. **Torus sign structure:** for \(d=1,2\), \(L=4,6,8\), and
   \(s=0.5,0.75,1.0\), the largest off-diagonal entry of \(L_s\) is \(0\) (to machine
   precision) and its row sum is \(0\); for \(s=1.25\) and \(s=2\) a positive
   off-diagonal entry appears.
3. **Reflection-positive cross matrices:** for the covariance cross block
   \(C(\theta x,y)=(L_s+\epsilon I)^{-1}_{\theta x,y}\) and the interaction cross block
   \(K_{xy}=H_{s,L}(x-\theta y)\) for a bond hyperplane, all eigenvalues are
   non-negative for \(s=0.5,0.75,1.0\); at \(s=1.25,2\) both blocks have negative
   eigenvalues at \(L=6,8\). (The positive range is proved analytically in §1.3; the
   failure for \(s>1\) is the repository/DGR reflection-positivity threshold.)
4. **Explicit GKS/FKG counterexample (2.11):** exact rational inversion of
   \(L_2+m^2I\) at \(L=4\), \(s=2\), yielding
   \(C_{0,2}=2(8-m^2)/[m^2(m^2+4)(m^2+16)]\) and \(C_{0,2}=-1/640\) at \(m^2=16\).
5. **Interacting Φ⁴ on the four-site torus** via deterministic tensor-product
   Gauss–Legendre quadrature (26 nodes per variable, adaptive truncation): for
   \(s=0.75,1.0\), \(m^2=1\), \(r=0\), and \(\lambda=0.05,0.2,1.0\), it verifies:
   zero mean; FKG/GKS I positivity \(\langle\phi_0\phi_2\rangle\ge0\); GKS II
   \(\langle\phi_0^2\phi_2^2\rangle\ge\langle\phi_0^2\rangle\langle\phi_2^2\rangle\);
   the Fourier infrared bounds \(\hat C_4(k)\le1/\lambda_s(k)\) for \(k=1,2,3\);
   the energy bound \(\mathbb E\langle\phi,L_s\phi\rangle\le3\); the mgf bound
   \(\log\mathbb E e^{\langle h,\phi\rangle}\le\frac12\langle h,L_s^+h\rangle\) for
   three zero-sum test vectors \(h\); and the FKG monotonicity
   \(\partial\langle\phi_1\rangle/\partial h_0>0\).
6. **Green-function threshold/constants:** the d=1 exact formula (4.5) and finite-torus
   convergence; finite-torus values \(G_{s,L}(0)\) in \(d=2,3\); divergence at
   \(s\ge d/2\); and the d=1 tail ratio \(G_s(n)\sim c_s n^{2s-1}\).
7. **O(N) spin-wave check:** on \(\mathbb T_2^1\), for \(N=2\), \(\beta=2\) and
   \(s=0.25,0.40,0.49\), direct angular quadrature verifies (5.5).

All computations are deterministic (no random sampling). Numerical quadrature errors
are controlled by increasing the number of nodes: for the representative \(s=1,
\lambda=1\) case the changes between 22 and 26 nodes are \(5.2\times10^{-8}\) in
\(C_{00}\) and \(1.6\times10^{-7}\) in the energy, far below the reported safety
margins.

---

## 9. Prior art, sources, and novelty statement

### 9.1 Prior art and cited primary sources

- **Reflection positivity / exact spectral fractional kernel.**
  The sharp threshold \(0<s\le1\) for the massive spectral fractional covariance
  \(((-\Delta)^s+\mu^{2s})^{-1}\) is proved in the repository archive
  `results/fractional_qft_string_findings/swarm_smy45encj_m1/` and independently
  audited in `.../swarm_smy45encj_m8/`. The exact d=1 kernel (1.6)–(1.7), its spectrum,
  positivity-preserving threshold, and Green-kernel asymptotics are in the repository
  volume `results/fractional_operator_spectral_theory_findings.tex`, Part VI
  (Theorems 1, 2, 3, 6); continuum Riesz-kernel constants are in
  `results/fractional_pde_findings.tex`.
- **Fractional \(\Phi^4_3\) construction.** P. Duch, M. Gubinelli, P. Rinaldi,
  *Parabolic stochastic quantisation of the fractional \(\Phi^4_3\) model*,
  arXiv:2303.18112 (JEMS 2026); M. Gubinelli, M. Hofmanová, *A PDE construction of the
  Euclidean \(\Phi^4_3\) quantum field theory*, Comm. Math. Phys. **384** (2021) 1–75.
  DGR prove tightness, translation invariance, reflection positivity, non-Gaussianity and
  quartic exponential tails for lattice approximants with the spectral fractional
  Laplacian; rotation invariance and the full OS axioms are open. This report does not
  re-prove or claim their results.
- **FKG and Ginibre/GKS.** C. M. Fortuin, P. W. Kasteleyn, J. Ginibre, *Correlation
  inequalities on some partially ordered sets*, Comm. Math. Phys. **22** (1971) 89–103;
  J. Ginibre, *General formulation of Griffiths' inequalities*, Comm. Math. Phys.
  **16** (1970) 310–328.
- **Gaussian domination / infrared bounds.** J. Fröhlich, B. Simon, T. Spencer,
  *Infrared bounds, phase transitions and continuous symmetry breaking*, Comm. Math.
  Phys. **50** (1976) 79–95; J. Fröhlich, R. Israel, E. H. Lieb, B. Simon, *Phase
  transitions and reflection positivity. I. General theory and long range lattice
  models*, Comm. Math. Phys. **62** (1978) 1–34; D. Brydges, SRQ seminar notes
  (2018), chessboard estimate and infrared bounds. The general method and the chessboard
  lemma are theirs; the fractional specialization and exact consequences are derived
  here.
- **1D decay and uniqueness.** G. Menz, R. Nittka, *Decay of correlations in 1D lattice
  systems of continuous spins and long-range interaction*, J. Stat. Phys. **156** (2014)
  239–267, arXiv:1309.0857, DOI 10.1007/s10955-014-1011-1. The Brascamp–Lieb inequality
  is from H. J. Brascamp, E. H. Lieb, J. Funct. Anal. **22** (1976) 366–389.
- **Dobrushin–Wasserstein uniqueness.** T. C. Dorlas, B. Savoie, *On the Wasserstein
  distance and the Dobrushin uniqueness theorem*, arXiv:2305.19371 (v4, 2025),
  Theorem 3.5, Proposition 7.5 and Remark 7.4. Used for existence and uniqueness of the
  limit Gibbs distribution in the strictly convex massive region \(m^2-r>0\).
- **Spectral versus integral discrete fractional Laplacians.** Ó. Ciaurri, L. Roncal,
  P. R. Stinga, J. L. Torrea, J. L. Varona, *Fractional discrete Laplacian versus
  discretized fractional Laplacian*, arXiv:1507.04986. The present report uses only the
  spectral functional calculus \((-\Delta_L)^s\).

### 9.2 What is new relative to the repository and the literature

- The explicit **Hausdorff moment representation** (1.8) of the d=1 spectral
  fractional kernel \(H_s(n)\), and the **positive-semidefinite cross-interaction
  criterion** (1.9)–(1.10) for the torus kernel obtained from the resolvent mixture
  (both valid for \(0<s\le1\)), are recorded here; they make the FSS/FILS chessboard
  hypotheses directly checkable for the spectral fractional Laplacian. The moment
  identity follows from the repository kernel formula by a beta integral and is not
  claimed as deep new analysis.
- The explicit **FKG/GKS theorems for the fractional lattice \(\Phi^4\) measure**
  (Theorem 2.1–2.2) and the sharp counterexample (0.1) for every \(s>1\), including the
  exact rational \(C_{0,2}\) formula, are not in the repository archives and are
  established here.
- The **fractional FSS Gaussian-domination inequality** (3.2) with exact constant
  \(\lambda_s(k)^{-1}\), the **uniform energy bound** (3.5), and its DGR-lattice
  specialization (7.3) are explicit new consequences of the reflection-positive
  long-range method. To our knowledge the exact uniform kinetic-energy bound (7.3) and
  the form of (3.2) for the spectral fractional lattice Laplacian have not been recorded
  in the DGR literature; the underlying Gaussian-domination principle is classical.
- The **threshold \(2s<d\)** for the fractional \(O(N)\) infrared bound / spin-wave
  condensation (Theorem 5.1) and the explicit lower bound (5.5) specialize
  Fröhlich–Simon–Spencer to the spectral fractional kernel; they recover the expected
  lower critical dimension \(d_{lc}=2s\).
- The **Green-function threshold** \(2s<d\) and the exact Riesz constant (4.2) are
  classical for the continuum/1D cases (and the 1D case is in the repository), but their
  combination with the finite-volume IR bound and with the DGR lattice normalization is
  explicit here.
- The **all-dimensional massive uniqueness theorem** (Theorem 6.1) is a direct
  application of the Dorlas–Savoie Dobrushin–Wasserstein criterion to the spectral
  fractional kernel: the new verification is the explicit conditional-contraction
  bound (6.4)–(6.6) with rate \(S/(S+m^2-r)<1\), which uses only the M-matrix sign
  structure and the summability of \(H_s\). The **1D algebraic-decay statement**
  (Theorem 6.2) is an application of Menz–Nittka with the threshold \(s>\frac12\);
  no novelty is claimed for the Dobrushin or Menz–Nittka criteria themselves.
- No novelty is claimed for the FKG/GKS inequalities themselves, the chessboard
  lemma, the Brascamp–Lieb inequality, the Menz–Nittka theorem, the Dobrushin–Wasserstein
  theorem, the reflection-positivity threshold, or the DGR construction.

---

## References

- [FKG] C. M. Fortuin, P. W. Kasteleyn, J. Ginibre, Comm. Math. Phys. **22** (1971) 89–103.
- [Ginibre] J. Ginibre, Comm. Math. Phys. **16** (1970) 310–328.
- [FSS] J. Fröhlich, B. Simon, T. Spencer, Comm. Math. Phys. **50** (1976) 79–95.
- [FILS] J. Fröhlich, R. Israel, E. H. Lieb, B. Simon, Comm. Math. Phys. **62** (1978) 1–34.
- [DGR] P. Duch, M. Gubinelli, P. Rinaldi, arXiv:2303.18112 (JEMS 2026).
- [GH] M. Gubinelli, M. Hofmanová, Comm. Math. Phys. **384** (2021) 1–75.
- [MN14] G. Menz, R. Nittka, J. Stat. Phys. **156** (2014) 239–267, arXiv:1309.0857.
- [DS25] T. C. Dorlas, B. Savoie, arXiv:2305.19371v4 (2025), Theorem 3.5,
  Proposition 7.5, Remark 7.4.
- [BL76] H. J. Brascamp, E. H. Lieb, J. Funct. Anal. **22** (1976) 366–389.
- [CRSTV] Ó. Ciaurri, L. Roncal, P. R. Stinga, J. L. Torrea, J. L. Varona, arXiv:1507.04986.
- Repository archives cited in §9.1: `results/fractional_qft_string_findings/swarm_smy45encj_m1/`,
  `.../m8/`, `results/fractional_operator_spectral_theory_findings.tex`,
  `results/fractional_pde_findings.tex`.
