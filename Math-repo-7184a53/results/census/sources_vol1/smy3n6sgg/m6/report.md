# Fractional Hodge Laplacians on Differential Forms and No-Go Theorems for Fractional Exterior Differentiation

## Scope and status

This report works on a connected, closed (compact, without boundary), oriented smooth Riemannian manifold \((M,g)\) of dimension \(n\), with smooth real differential forms \(\Omega^k(M)\); complexification is used for Fourier modes and is stated explicitly where it occurs. All operators called "fractional" below are defined by spectral functional calculus from the Hodge Laplacian. No boundary data are needed because \(\partial M=\varnothing\); a bounded-domain/APS version is listed under open points.

The results are exact mathematical theorems, propositions, and counterexamples. They do not assert a physical replacement theory or priority in the literature. Computational checks are in `verify_fractional_hodge.py`, with saved output in `verification_output.txt`.

The main conclusions are:

1. The functional-calculus fractional Hodge Laplacians \(\Delta_k^s\) (\(s>0\)) admit a genuinely nilpotent fractional de Rham complex \((\Omega^\bullet(M),d^{(s)})\) with a fractional adjoint \(\delta^{(s)}\), and
   \[
   d^{(s)}\delta^{(s)}+\delta^{(s)}d^{(s)}=\Delta^s.
   \]
   Its cohomology, kernels, images, harmonic forms, and Hodge decomposition coincide with the ordinary de Rham complex; the fractional choice changes the differential operator of order \(s\), not the cohomology.
2. Any degree-\(+1\) derivation of the smooth exterior algebra satisfying graded Leibniz is necessarily a local first-order differential operator on functions. If it is nilpotent and agrees with \(d\) on functions, it equals \(d\). Consequently, nontrivial fractional exterior differentiators cannot satisfy the full graded Leibniz rule; the sharp parameter for exact Leibniz is \(s=1\).
3. Exact spectra are computed on flat tori and on the round 2-sphere (plus scalar and top forms on round \(S^n\)). The supertrace of the fractional heat semigroup is independent of \(t>0\) and \(s>0\) and equals the Euler characteristic, while trace class fails at the sharp boundary \(s=0\).
4. On the circle, exact trigonometric counterexamples quantify failure of the product rule and of pathwise Stokes/fundamental-theorem identities for every \(s\neq1\), even though the closed-circle integral remains zero for every \(s\).
5. For the scalar fractional heat semigroup on a closed manifold, positivity holds for \(0<s\le1\) by subordination and fails explicitly for all orders \(s\ge2\) on \(S^1\). The exact behavior in \(1<s<2\) is left open here.

---

## 0. Conventions, function spaces, and spectral calculus

### 0.1 De Rham-Hodge conventions

Let \((M,g)\) be connected, closed, oriented, \(\dim M=n\). Write \(d_k:\Omega^k(M)\to\Omega^{k+1}(M)\) for exterior differentiation, extended \(\mathbb C\)-linearly. Let \(\delta_k:\Omega^k(M)\to\Omega^{k-1}(M)\) be the formal \(L^2\)-adjoint of \(d_{k-1}\), where
\[
\langle \alpha,\beta\rangle_{L^2}=\int_M \alpha\wedge \overline{*\beta}
\]
on complexified forms (and the usual real version on real forms). Thus
\[
\langle d_{k-1}\alpha,\beta\rangle=\langle \alpha,\delta_k\beta\rangle .
\]
The Hodge Laplacian on \(k\)-forms is
\[
\Delta_k=d_{k-1}\delta_k+\delta_{k+1}d_k,
\]
with \(d_{-1}=\delta_0=0\). It is nonnegative and self-adjoint on \(L^2\Omega^k(M)\), has compact resolvent, and its kernel is the finite-dimensional space
\[
\mathcal H^k(M):=\ker d_k\cap\ker\delta_k
\]
of harmonic \(k\)-forms. The Hodge decomposition on smooth forms and in \(L^2\Omega^k(M)\) is
\[
\Omega^k(M)=\mathcal H^k(M)\oplus d_{k-1}\Omega^{k-1}(M)\oplus\delta_{k+1}\Omega^{k+1}(M),
\]
\[
L^2\Omega^k(M)=\mathcal H^k(M)\oplus\overline{\operatorname{im}d_{k-1}}\oplus\overline{\operatorname{im}\delta_{k+1}},
\]
with the three summands mutually \(L^2\)-orthogonal and the ranges closed. Standard consequences are
\[
d_k\Delta_k=\Delta_{k+1}d_k,\qquad \delta_k\Delta_k=\Delta_{k-1}\delta_k,\qquad
\ker d_k=\mathcal H^k(M)\oplus\overline{\operatorname{im}d_{k-1}}.
\]
The spaces of Sobolev sections of \(\Lambda^kT^*M\) are denoted \(H^r\Omega^k(M)\), \(r\in\mathbb R\); the smooth core is \(C^\infty\Omega^k(M)\).

### 0.2 Fractional Hodge Laplacian

Let \(F_s(\lambda)=\lambda^s\) for \(\lambda>0\) and \(F_s(0)=0\) when \(s>0\). The fractional Hodge Laplacian of order \(s>0\) is defined by Borel spectral functional calculus:
\[
\Delta_k^s:=F_s(\Delta_k).
\]
Thus on harmonic forms \(\Delta_k^s\omega=0\), and on an eigenform of \(\Delta_k\) with eigenvalue \(\lambda>0\),
\[
\Delta_k^s\varphi=\lambda^s\varphi .
\]
For \(s>0\), \(\Delta_k^s\) is nonnegative self-adjoint, has the same kernel \(\mathcal H^k(M)\) as \(\Delta_k\), and is an elliptic classical pseudodifferential operator of order \(2s\) on the complement of \(\mathcal H^k(M)\), with principal symbol \(|\xi|_g^{2s}\mathrm{Id}\). Its operator domain is
\[
D(\Delta_k^s)=H^{2s}\Omega^k(M)
\]
for \(s>0\) on a closed manifold. (For \(s=0\) the Lichnerowicz spectrum with \(0^0=1\) gives the identity; if instead one sets \(0^0=0\), one obtains the orthogonal projection onto \(\mathcal H^{k,\perp}\). We keep this distinction explicit.)

For \(s>0\), define the degree-preserving spectral multiplier
\[
A_{s,k}:=G_s(\Delta_k),\qquad
G_s(\lambda)=
\begin{cases}
\lambda^{(s-1)/2},&\lambda>0,\\
0,&\lambda=0.
\end{cases}
\tag{0.1}
\]
On \(C^\infty\Omega^k(M)\), \(A_{s,k}\) acts by the rapidly convergent spectral expansion, is injective on the orthogonal complement of \(\mathcal H^k(M)\), kills \(\mathcal H^k(M)\), and is bijective on
\[
\mathcal H^{k,\perp}(M):=C^\infty\Omega^k(M)\cap\mathcal H^k(M)^\perp
\]
with inverse \(\Delta_k^{(1-s)/2}\) taken on the nonzero spectrum. For every \(r\in\mathbb R\), \(A_{s,k}\) is bounded \(H^r\Omega^k(M)\to H^{r-(s-1)}\Omega^k(M)\) modulo its zero-mode definition.

### 0.3 Tori and spheres

For flat tori we use
\[
\mathbb T^n=(\mathbb R/2\pi\mathbb Z)^n,\qquad g=\sum_{i=1}^n dx_i^2.
\]
Then the Fourier modes are \(e^{i m\cdot x}\), \(m\in\mathbb Z^n\), and \(\Delta_0\) has eigenvalue \(|m|^2=\sum_i m_i^2\). For the round sphere \(S_R^2\subset\mathbb R^3\) of radius \(R\), scalar spherical harmonics of degree \(\ell\ge0\) have Laplace-Beltrami eigenvalue \(\ell(\ell+1)/R^2\) and multiplicity \(2\ell+1\).

---

## 1. A nilpotent fractional de Rham complex with Hodge Laplacian \(\Delta^s\)

### Lemma 1.1 (Commutation of spectral multipliers)

For every \(s>0\), every \(k\), and every \(\omega\in C^\infty\Omega^k(M)\),
\[
A_{s,k+1}d_k\omega=d_kA_{s,k}\omega,\qquad
A_{s,k-1}\delta_k\omega=\delta_kA_{s,k}\omega.
\tag{1.1}
\]

**Proof.** Since \(d_k\Delta_k=\Delta_{k+1}d_k\) and \(\delta_k\Delta_k=\Delta_{k-1}\delta_k\), the spectral projections of \(\Delta_k\) on \(\lambda>0\) map under \(d_k\) and \(\delta_k\) to the same \(\lambda\)-spectral subspace. On each nonzero spectral subspace \(A_{s,\bullet}\) is multiplication by the scalar \(\lambda^{(s-1)/2}\); on \(\ker\Delta_\bullet=\mathcal H^\bullet\) one has \(d_k=0\) and \(\delta_k=0\) on the relevant harmonic domain. Thus both sides of (1.1) agree on every spectral subspace and hence on the smooth core. \(\square\)

### Definition 1.2 (Fractional exterior derivative and codifferential)

For \(s>0\), define
\[
d_k^{(s)}:=d_kA_{s,k}:\Omega^k(M)\to\Omega^{k+1}(M),
\tag{1.2}
\]
\[
\delta_k^{(s)}:=A_{s,k-1}\delta_k=\delta_kA_{s,k}:\Omega^k(M)\to\Omega^{k-1}(M).
\tag{1.3}
\]
Extend both as closed operators on the natural Sobolev domains; on \(H^\sigma\) the operator \(d_k^{(s)}\) has order \(s\) and is bounded \(H^\sigma\Omega^k\to H^{\sigma-s}\Omega^{k+1}\).

### Theorem 1.3 (Fractional de Rham complex and fractional Hodge theorem)

Let \((M,g)\) be closed, connected, oriented, \(n\)-dimensional, and let \(s>0\).

1. (Nilpotence and adjunction)
   \[
   d_{k+1}^{(s)}d_k^{(s)}=0,\qquad \delta_{k-1}^{(s)}\delta_k^{(s)}=0,
   \qquad (d_k^{(s)})^*=\delta_{k+1}^{(s)}
   \tag{1.4}
   \]
   on the natural domains.
2. (Fractional Hodge Laplacian) On smooth \(k\)-forms,
   \[
   d_{k-1}^{(s)}\delta_k^{(s)}+\delta_{k+1}^{(s)}d_k^{(s)}=\Delta_k^s.
   \tag{1.5}
   \]
3. (Identical smooth kernel and image) With \(A_{s,k}\) as in (0.1),
   \[
   \ker d_k^{(s)}=\ker d_k,\qquad
   \operatorname{im}d_{k-1}^{(s)}=\operatorname{im}d_{k-1},
   \qquad
   \ker\delta_k^{(s)}=\ker\delta_k,\qquad
   \operatorname{im}\delta_{k+1}^{(s)}=\operatorname{im}\delta_{k+1},
   \tag{1.6}
   \]
   as subspaces of \(C^\infty\Omega^k(M)\). Consequently
   \[
   H^k(\Omega^\bullet(M),d^{(s)})=H^k_{\mathrm{dR}}(M)
   \tag{1.7}
   \]
   literally as quotient spaces of smooth forms, and
   \[
   \mathcal H^k_s(M):=\ker\Delta_k^s=\mathcal H^k(M),\qquad
   \dim\ker\Delta_k^s=b_k(M).
   \tag{1.8}
   \]
4. (Ellipticity) For \(s>0\), \((\Omega^\bullet(M),d^{(s)})\) is an elliptic complex of order \(s\). At a nonzero covector \(\xi\in T_x^*M\), its symbol is
   \[
   \sigma_s(d^{(s)})(x,\xi)=i|\xi|_g^{s-1}\varepsilon_{\xi^\sharp},
   \qquad
   \sigma_s(\Delta^{(s)})(x,\xi)=|\xi|_g^{2s}\mathrm{Id},
   \tag{1.9}
   \]
   where \(\varepsilon_v\) denotes exterior multiplication. Its symbol sequence is exact (the Koszul complex scaled by the nonzero scalar \(|\xi|^{s-1}\)).
5. (Hodge decomposition) For \(s>0\),
   \[
   C^\infty\Omega^k(M)=\mathcal H^k(M)\oplus d_{k-1}^{(s)}C^\infty\Omega^{k-1}(M)\oplus\delta_{k+1}^{(s)}C^\infty\Omega^{k+1}(M),
   \tag{1.10}
   \]
   \[
   L^2\Omega^k(M)=\mathcal H^k(M)\oplus\overline{\operatorname{im}d_{k-1}^{(s)}}\oplus\overline{\operatorname{im}\delta_{k+1}^{(s)}},
   \tag{1.11}
   \]
   orthogonally.

**Proof.** (1) Using (1.1):
\[
d_{k+1}^{(s)}d_k^{(s)}
=d_{k+1}A_{s,k+1}d_kA_{s,k}
=d_{k+1}d_kA_{s,k}A_{s,k}=0.
\]
The identity for \(\delta^{(s)}\) is the adjoint or the same computation. For the adjoint, for smooth compactly supported (here closed \(M\)) forms,
\[
(d_k^{(s)})^*=(d_kA_{s,k})^*=A_{s,k}\delta_{k+1}
=\delta_{k+1}A_{s,k+1}=\delta_{k+1}^{(s)}.
\]
(2) Write \(\delta^{(s)}_k=A_{s,k-1}\delta_k\) and \(d^{(s)}_{k-1}=d_{k-1}A_{s,k-1}\). Then
\[
d_{k-1}^{(s)}\delta_k^{(s)}
=d_{k-1}A_{s,k-1}^2\delta_k.
\]
Because \(A_{s,k}\) is a function of \(\Delta_k\), it commutes with \(d_{k-1}\delta_k\) and \(\delta_{k+1}d_k\) (both commute with \(\Delta_k\); for the latter, \(\Delta(\delta d)=\delta d\Delta\) follows from \(d^2=\delta^2=0\)). Thus
\[
d_{k-1}^{(s)}\delta_k^{(s)}
=A_{s,k}^2d_{k-1}\delta_k
\]
and similarly
\[
\delta_{k+1}^{(s)}d_k^{(s)}
=A_{s,k}\delta_{k+1}d_kA_{s,k}
=A_{s,k}^2\delta_{k+1}d_k .
\]
Adding,
\[
d_{k-1}^{(s)}\delta_k^{(s)}+\delta_{k+1}^{(s)}d_k^{(s)}
=A_{s,k}^2\Delta_k.
\]
On a nonzero eigenvalue \(\lambda\) the right-hand side acts by \((\lambda^{(s-1)/2})^2\lambda=\lambda^s\), and on \(\lambda=0\) it is \(0\). This is precisely \(\Delta_k^s\).
(3) We show the assertions for \(d\); those for \(\delta\) are adjoint or identical. Since \(d_k^{(s)}=A_{s,k+1}d_k=d_kA_{s,k}\), \(d_k\omega=0\) implies \(d_k^{(s)}\omega=0\). Conversely, if \(d_k^{(s)}\omega=0\), then \(d_k^{(s)}=A_{s,k+1}d_k\) gives \(A_{s,k+1}d_k\omega=0\). The form \(d_k\omega\) is exact, hence orthogonal to \(\mathcal H^{k+1}\); \(A_{s,k+1}\) is injective on \(\mathcal H^{k+1,\perp}\), so \(d_k\omega=0\). Hence \(\ker d_k^{(s)}=\ker d_k\).
For images, \(d_{k-1}^{(s)}=d_{k-1}A_{s,k-1}\). A smooth exact form is orthogonal to \(\mathcal H^k\). On \(\mathcal H^{k-1,\perp}\), \(A_{s,k-1}\) is bijective and commutes with \(d_{k-1}\); after removing the harmonic part of a primitive (which \(d\) kills), every exact form can be written \(d_{k-1}A_{s,k-1}\beta=d_{k-1}^{(s)}\beta\). Thus images agree.
The kernel assertion (1.8) follows from \(d^{(s)}\omega=\delta^{(s)}\omega=0\iff d\omega=\delta\omega=0\), or directly from \(\ker\Delta_k^s=\ker\Delta_k\).
(4) The symbol of \(A_{s,k}\) is \(|\xi|^{s-1}\mathrm{Id}\) for \(\xi\neq0\) (modulo lower order); composing with \(d\)'s symbol \(i\varepsilon_{\xi^\sharp}\) gives the first formula in (1.9). The Hermitian adjoint of \(\varepsilon_{\xi^\sharp}\) is \(\iota_{\xi^\sharp}\), and
\[
\varepsilon_{\xi^\sharp}\iota_{\xi^\sharp}+\iota_{\xi^\sharp}\varepsilon_{\xi^\sharp}
=|\xi|_g^2\,\mathrm{Id}.
\]
Scaling by \(|\xi|^{s-1}\) gives the second formula. At each \(\xi\neq0\), the sequence \(0\to\Lambda^0\to\Lambda^1\to\cdots\to\Lambda^n\to0\) with maps \(\varepsilon_{\xi^\sharp}\) is the classical exact Koszul complex, and multiplication by the nonzero scalar \(|\xi|^{s-1}\) preserves exactness.
(5) Combines (1.4), (1.8), and the identical images in (1.6) with the classical Hodge decomposition. \(\square\)

### Corollary 1.4 (Fractional Hodge-de Rham operator and index)

Let \(s>0\) and define
\[
D_s:=d^{(s)}+\delta^{(s)}=(d+\delta)A_s=A_s(d+\delta)
\]
on the total graded space \(\Omega^\bullet(M)\). Then \(D_s\) is essentially self-adjoint, elliptic of order \(s\), and
\[
D_s^2=\Delta_\bullet^s
\]
(degreewise \(\Delta_k^s\)). Its kernel is \(\mathcal H^\bullet(M)\), and the spectrum is symmetric about \(0\): every nonzero eigenvalue of \(D_s\) has the form \(\pm\lambda^{s/2}\), where \(\lambda>0\) is an eigenvalue of \(\Delta_\bullet\).

Let \(D_s^+:\Omega^{\mathrm{even}}(M)\to\Omega^{\mathrm{odd}}(M)\). Then
\[
\operatorname{Ind}(D_s^+)=\dim\ker D_s^+|_{even}-\dim\ker D_s^+|_{odd}
=\sum_{k=0}^n(-1)^k b_k(M)=\chi(M).
\tag{1.12}
\]

**Proof.** The adjunction \(d^{(s)}{}^*=\delta^{(s)}\) gives self-adjointness; \(D_s^2=d^{(s)}\delta^{(s)}+\delta^{(s)}d^{(s)}=\Delta^s\). If \(\Delta^s\varphi=\lambda\varphi\) with \(\lambda>0\), then \(D_s\varphi\) is another eigenvector with the same \(\Delta^s\)-eigenvalue and \(D_s^2\varphi=\lambda\varphi\); diagonalizing the two-by-two action of \(D_s\) gives eigenvalues \(\pm\lambda^{1/2}\). The kernel is \(\ker D_s=\ker D_s^2=\ker\Delta^s=\mathcal H^\bullet\), and the index is the alternating sum of Betti numbers. \(\square\)

### Proposition 1.5 (Naturality, scaling, and uniqueness in the spectral class)

1. If \(F:(M,g)\to(N,h)\) is an isometry, then \(F^*\Delta_{\bullet,h}=\Delta_{\bullet,g}F^*\), hence \(F^*d^{(s)}_h=d^{(s)}_gF^*\) and \(F^*\delta^{(s)}_h=\delta^{(s)}_gF^*\). Thus the construction is \(O(g)\)-natural, and on homogeneous spaces it commutes with all isometries.
2. Under a constant rescaling \(g'=c^2g\) (\(c>0\)),
   \[
   \Delta'_{k}=c^{-2}\Delta_k,\qquad
   A'_{s,k}=c^{-(s-1)}A_{s,k},\qquad
   d'^{(s)}=c^{-(s-1)}d^{(s)}=c^{1-s}d^{(s)}.
   \tag{1.13}
   \]
   In particular the metric-independent unnormalized operator occurs only at \(s=1\).
3. Suppose \(B_k\) is a degree-preserving family of positive self-adjoint spectral multipliers commuting with \(d\) and \(\delta\), invertible on \(\mathcal H^{k,\perp}\) and annihilating \(\mathcal H^k\), and set \(d_B=dB\), \(\delta_B=B\delta\). Then
   \[
   d_B\delta_B+\delta_Bd_B=B^2\Delta.
   \]
   Requiring this to equal \(\Delta^s\) forces \(B_k=\Delta_k^{(s-1)/2}\) on \(\mathcal H^{k,\perp}\) (with \(0\) on \(\mathcal H^k\)). Hence Definition 1.2 is the unique positive spectral choice compatible with the fractional Hodge Laplacian.

**Proof.** (1) Isometries intertwine \(d,\delta,\Delta\) and all spectral projections. (2) If \(g'=c^2g\), the Laplace-Beltrami operator scales by \(c^{-2}\); spectral calculus gives the formula. (3) On an eigenvalue \(\lambda>0\) of \(\Delta_k\), the equation \(B_k(\lambda)^2\lambda=\lambda^s\) with \(B_k(\lambda)>0\) gives \(B_k(\lambda)=\lambda^{(s-1)/2}\). \(\square\)

---

## 2. No-go theorem: graded Leibniz forces locality and rigidity

We now consider a putative fractional exterior derivative independently of the particular spectral construction above. Let \(D_k:\Omega^k(M)\to\Omega^{k+1}(M)\) be \(\mathbb R\)-linear maps, and suppose they satisfy the graded Leibniz rule
\[
D_{p+q}(\alpha\wedge\beta)
=D_p\alpha\wedge\beta+(-1)^p\alpha\wedge D_q\beta
\qquad(\alpha\in\Omega^p,\ \beta\in\Omega^q).
\tag{2.1}
\]
Write \(D_0f\) for the action on functions.

### Theorem 2.1 (Locality and rigidity of graded derivations)

Let \(M\) be a connected smooth manifold (no metric required).

1. If \(D_\bullet\) satisfies (2.1), then \(D_0(1)=0\) and at every point \(p\), \(D_0\) depends only on the first jet of \(f\) at \(p\). More precisely, there is a smooth bundle map \(A:T^*M\to T^*M\) such that
   \[
   D_0f=A(df)\qquad(f\in C^\infty(M)).
   \tag{2.2}
   \]
   In particular, \(D_0\) is a local first-order differential operator and cannot equal a nonlocal fractional gradient or a nonlocal fractional exterior derivative on functions.
2. If additionally \(D_{k+1}D_k=0\) for all \(k\) and
   \[
   D_0f=df\qquad\text{for every }f\in C^\infty(M),
   \tag{2.3}
   \]
   then \(D_k=d_k\) on all smooth forms.
3. More generally, if the principal symbol of \(D\) is the standard exterior-derivative symbol, then (2.3) holds, and if \(D^2=0\) then \(D=d\).

**Proof.** (1) Putting \(f=g=1\) in \(D_0(fg)=D_0(f)g+fD_0(g)\) gives \(D_0(1)=2D_0(1)\), so \(D_0(1)=0\). Fix a coordinate chart \((x^1,\dots,x^n)\) with origin at \(p\). Taylor's formula with remainder yields smooth functions \(h_{ij}\) such that
\[
f(x)=f(0)+\sum_{i=1}^n x^i\partial_i f(0)+\sum_{i,j}x^ix^jh_{ij}(x).
\]
Applying the scalar Leibniz rule repeatedly and evaluating at \(x=0\),
\[
D_0f(p)=\sum_{i=1}^n\partial_i f(p)\,D_0(x^i)(p).
\]
The right side depends only on \(df_p\). The covectors \(D_0(x^i)(p)\) patch to a smooth bundle map \(A_p:T_p^*M\to T_p^*M\) by coordinate invariance, giving (2.2). Thus \(D_0\) is local and of order at most one.
(2) By (2.3), \(D_0(x^i)=dx^i\). Nilpotence gives
\[
0=D_1D_0(x^i)=D_1(dx^i).
\]
On a coordinate chart, every \(k\)-form is a finite \(C^\infty\)-linear combination of \(\wedge\)-monomials in the \(dx^i\). Since \(D_0(f)=df\) and \(D_1(dx^i)=0\), the graded Leibniz rule gives, on a monomial \(f\,dx^{i_1}\wedge\cdots\wedge dx^{i_k}\),
\[
D_k(f\,dx^{i_1}\wedge\cdots\wedge dx^{i_k})
=df\wedge dx^{i_1}\wedge\cdots\wedge dx^{i_k}
=d(f\,dx^{i_1}\wedge\cdots\wedge dx^{i_k}).
\]
Thus \(D_k=d_k\).
(3) A derivation \(C^\infty(M)\to\Omega^1(M)\) has no zero-order part: equation (2.2) contains no \(f\)-term. If its principal (order-one) symbol is the standard symbol \(df\mapsto df\), then the bundle map \(A\) in (2.2) is the identity, so \(D_0= d\). Part (2) applies. \(\square\)

### Corollary 2.2 (Obstruction to Leibniz fractional exterior derivatives)

Let \(d^{(s)}\) be any degree-\(+1\) family on a closed manifold with at least one nonconstant smooth function.

1. No family satisfying the exact graded Leibniz rule (2.1) can be an elliptic pseudodifferential operator of positive noninteger order \(s\), nor an order-zero nonlocal Calderón-type projection, unless its action on functions is the local first-order operator (2.2).
2. If \(d^{(s)}\) is elliptic with the standard first-order symbol on functions and \((d^{(s)})^2=0\), then \(d^{(s)}=d\); in particular the spectral family of Definition 1.2 can satisfy the exact graded Leibniz rule only for \(s=1\) (and indeed \(d^{(1)}=d\)).
3. The obstruction is not repaired by imposing only \(d^2=0\): the spectral family \(d^{(s)}\) in (1.2) is nilpotent for all \(s>0\) but fails Leibniz for every \(s\neq1\), as quantified in Section 4.

**Proof.** The first two assertions are Theorem 2.1. The last is the exact circle computation of Proposition 4.1 below. \(\square\)

### Remark 2.3 (What a fractional exterior derivative can still be)

Corollary 2.2 does not say that nonlocal nilpotent complexes are impossible. Theorem 1.3 constructs such complexes for every order \(s>0\) and computes the failure of the Leibniz rule explicitly. The nonlocality enters through the degree-preserving spectral factor \(A_s\), not through an altered Leibniz product rule.

---

## 3. Exact spectra on flat tori and round spheres

### 3.1 Flat tori

Let \(\mathbb T^n=(\mathbb R/2\pi\mathbb Z)^n\) with flat metric. Complexifying forms, every smooth \(k\)-form has a Fourier expansion
\[
\omega(x)=\sum_{m\in\mathbb Z^n}e^{i m\cdot x}\omega_m,
\qquad \omega_m\in\Lambda^k\mathbb C^n.
\]
For \(m\in\mathbb Z^n\) define
\[
W_{m,k}:\Lambda^k\mathbb C^n\to\Lambda^{k+1}\mathbb C^n,\quad W_{m,k}\eta=m^\flat\wedge\eta,
\]
\[
I_{m,k}:\Lambda^k\mathbb C^n\to\Lambda^{k-1}\mathbb C^n,\quad I_{m,k}=\iota_{m^\sharp}.
\]
Then \(I_{m,k+1}=W_{m,k}^*\) for the standard Hermitian inner product, \(W_{m,k}W_{m,k-1}=0\), \(I_{m,k}I_{m,k+1}=0\), and the Clifford identity
\[
W_{m,k-1}I_{m,k}+I_{m,k+1}W_{m,k}=|m|^2\,\mathrm{Id}_{\Lambda^k\mathbb C^n}
\tag{3.1}
\]
holds. The Fourier symbols of \(d_k\) and \(\delta_k\) are
\[
\sigma(d_k)(m)=iW_{m,k},\qquad \sigma(\delta_k)(m)=-iI_{m,k},
\tag{3.2}
\]
up to the conventional choice of sign for \(\delta\), which cancels from \(\Delta\).

### Theorem 3.1 (Torus spectrum and exact fractional Hodge decomposition)

On \(\mathbb T^n\) (periods \(2\pi\)):

1. For every \(k=0,\dots,n\), \(s>0\), and \(m\in\mathbb Z^n\),
   \[
   \Delta_k^s(e^{im\cdot x}\eta)=|m|^{2s}e^{im\cdot x}\eta,
   \qquad \eta\in\Lambda^k\mathbb C^n,
   \tag{3.3}
   \]
   where \(|0|^{2s}:=0\). Thus every nonzero eigenvalue \(|m|^{2s}\) has multiplicity \(\binom nk\); the zero eigenvalue has multiplicity \(\binom nk\) (the constant parallel \(k\)-forms).
2. The operator domain is
   \[
   D(\Delta_k^s)=H^{2s}\Omega^k(\mathbb T^n)
   =\left\{\omega:\ \sum_{m\in\mathbb Z^n}(1+|m|^2)^{2s}\|\omega_m\|^2<\infty\right\}.
   \tag{3.4}
   \]
3. For \(m\neq0\), let \(P_{\mathrm{ex},m}^{(k)}\) and \(P_{\mathrm{coex},m}^{(k)}\) be the projections on \(\Lambda^k\mathbb C^n\) onto exact and coexact Fourier fibers,
   \[
   P_{\mathrm{ex},m}^{(k)}
   =\frac{W_{m,k-1}I_{m,k}}{|m|^2}\quad(k\ge1),
   \qquad
   P_{\mathrm{coex},m}^{(k)}=\mathrm{Id}-P_{\mathrm{ex},m}^{(k)}
   \quad(k\le n-1),
   \tag{3.5}
   \]
   with \(P_{\mathrm{ex}}^{(0)}=0\), \(P_{\mathrm{coex}}^{(n)}=0\). These are orthogonal projections with ranks
   \[
   \operatorname{rank}P_{\mathrm{ex},m}^{(k)}=\binom{n-1}{k-1},
   \qquad
   \operatorname{rank}P_{\mathrm{coex},m}^{(k)}=\binom{n-1}{k}.
   \tag{3.6}
   \]
   They decompose
   \[
   \Lambda^k\mathbb C^n
   =\operatorname{im}W_{m,k-1}\oplus\operatorname{im}I_{m,k+1}
   \tag{3.7}
   \]
   orthogonally. At \(m=0\), all \(\binom nk\) components are harmonic.
4. The fractional exterior derivative and codifferential act fiberwise by
   \[
   \sigma(d_k^{(s)})(m)=i|m|^{s-1}W_{m,k},\qquad
   \sigma(\delta_k^{(s)})(m)=-i|m|^{s-1}I_{m,k},
   \tag{3.8}
   \]
   with the zero mode killed by \(A_{s,k}\).
5. The heat trace is
   \[
   \operatorname{Tr}_{L^2\Omega^k}e^{-t\Delta_k^s}
   =\binom nk\left(1+\sum_{m\in\mathbb Z^n\setminus\{0\}}e^{-t|m|^{2s}}\right)
   \quad(t>0)
   \tag{3.9}
   \]
   and, as \(t\downarrow0\),
   \[
   \operatorname{Tr}_{L^2\Omega^k}e^{-t\Delta_k^s}
   \sim
   \binom nk
   \frac{2\pi^{n/2}}{2s\,\Gamma(n/2)}
   \Gamma\!\left(\frac{n}{2s}\right)
   t^{-n/(2s)}.
   \tag{3.10}
   \]
6. The Betti numbers are \(b_k(\mathbb T^n)=\binom nk\); in particular the kernel of every \(\Delta_k^s\) has dimension \(\binom nk\).

**Proof.** The symbol of \(\Delta=d\delta+\delta d\) at \(m\neq0\) is
\[
(iW)(-iI)+(-iI)(iW)=WI+IW=|m|^2\mathrm{Id}
\]
by (3.1). Hence \(\Delta_k\) acts on every component as \(|m|^2\), and spectral functional calculus gives (3.3) and (3.4). The projection formula follows from the Clifford identity: \(P_{\mathrm{ex}}^2=P_{\mathrm{ex}}\), \(P_{\mathrm{ex}}^*=P_{\mathrm{ex}}\), and \(W P_{\mathrm{ex}}\) annihilates because \(W^2=0\). Its trace/rank is calculated by dimension count \(\operatorname{im}W_{m,k-1}\) of dimension \(\binom{n-1}{k-1}\) for \(m\neq0\); the complement has dimension \(\binom nk-\binom{n-1}{k-1}=\binom{n-1}{k}\) and equals \(\operatorname{im}I_{m,k+1}\). Formula (3.8) follows from \(A_s\) multiplying each nonzero mode by \((|m|^2)^{(s-1)/2}=|m|^{s-1}\). Formula (3.9) is immediate; (3.10) follows by Riemann-sum approximation continued to the lattice \(\mathbb Z^n\):
\[
\sum_{m\in\mathbb Z^n}e^{-t|m|^{2s}}
\sim\int_{\mathbb R^n}e^{-t|\xi|^{2s}}d\xi
=t^{-n/(2s)}\int_{\mathbb R^n}e^{-|u|^{2s}}du
=t^{-n/(2s)}\frac{2\pi^{n/2}}{2s\Gamma(n/2)}\Gamma\!\left(\frac{n}{2s}\right).
\]
Finally \(b_k(\mathbb T^n)=\binom nk\), represented by the constant parallel forms. \(\square\)

### 3.2 Round spheres

We state first the elementary \(S^2\) case where all form degrees are controlled explicitly, then the scalar/top-degree \(S^n\) extension.

### Theorem 3.2 (Fractional Hodge spectrum on the round 2-sphere)

Let \(S_R^2\) have radius \(R>0\), and let \(s>0\).

1. On functions (\(k=0\)) and on top forms (\(k=2\), via the Hodge star):
   \[
   \Delta_0^s \text{ eigenvalues:}\quad
   0\ \text{(multiplicity 1)},\qquad
   \left(\frac{\ell(\ell+1)}{R^2}\right)^s
   \ \text{(multiplicity \(2\ell+1\))},\quad \ell\ge1.
   \tag{3.11}
   \]
2. On 1-forms (\(k=1\)): there is no zero mode, and for every \(\ell\ge1\),
   \[
   \Delta_1^s \text{ eigenvalues:}\quad
   \left(\frac{\ell(\ell+1)}{R^2}\right)^s,
   \qquad\text{multiplicity }2(2\ell+1).
   \tag{3.12}
   \]
3. Harmonic dimensions:
   \[
   b_0(S^2)=1,\qquad b_1(S^2)=0,\qquad b_2(S^2)=1.
   \tag{3.13}
   \]
4. The supertrace of the fractional heat kernel is exactly
   \[
   \sum_{k=0}^2(-1)^k\operatorname{Tr}e^{-t\Delta_k^s}=2
   \qquad(t>0,\ s>0),
   \tag{3.14}
   \]
   with termwise cancellation for every \(\ell\ge1\).

**Proof.** The scalar spectrum is the classical spherical-harmonic spectrum. Hodge decomposition on \(S^2\) gives
\[
\Omega^1(S^2)=d\Omega^0(S^2)\oplus\delta\Omega^2(S^2),
\]
since \(\mathcal H^1(S^2)=0\). For a scalar eigenfunction \(f\) of degree \(\ell\ge1\),
\[
\Delta_1(df)=d\Delta_0f=\frac{\ell(\ell+1)}{R^2}df.
\]
The map \(f\mapsto df\) is injective on the \((2\ell+1)\)-dimensional degree-\(\ell\) eigenspace (its kernel is constants, absent for \(\ell\ge1\)). Every coexact 1-form is of the form \(\delta(h\,d\mathrm{vol})\) up to sign, and in two dimensions \(\delta(h\,d\mathrm{vol})=\pm *dh\). More directly, from \(\Delta_1\delta=\delta\Delta_2\) and the identification of top forms with functions via Hodge star, if \(\Delta_0h=\ell(\ell+1)h/R^2\) then
\[
\Delta_1\delta(h\,d\mathrm{vol})
=\delta(\Delta_0 h\,d\mathrm{vol})
=\frac{\ell(\ell+1)}{R^2}\delta(h\,d\mathrm{vol}).
\]
Again the multiplicity is \(2\ell+1\). The exact and coexact subspaces are orthogonal because for any \(\alpha\) and any 2-form \(\eta\), \(\langle d\alpha,\delta\eta\rangle=\langle d^2\alpha,\eta\rangle=0\). Hence the total multiplicity of the 1-form eigenvalue is \(2(2\ell+1)\). On 2-forms Hodge star intertwines \(\Delta_2\) with \(\Delta_0\) (both have the scalar spectrum), and constants give the unique zero mode. Finally,
\[
\begin{aligned}
\operatorname{Supertrace}
&=\bigl(1+\sum_{\ell\ge1}(2\ell+1)e^{-t\lambda_\ell^s}\bigr)
-\sum_{\ell\ge1}2(2\ell+1)e^{-t\lambda_\ell^s}\\
&\quad+\bigl(1+\sum_{\ell\ge1}(2\ell+1)e^{-t\lambda_\ell^s}\bigr)=2,
\end{aligned}
\]
where \(\lambda_\ell=\ell(\ell+1)/R^2\). \(\square\)

### Proposition 3.3 (Scalar and top forms on \(S^n\), \(n\ge2\))

On the round \(n\)-sphere \(S_R^n\) of radius \(R\), for \(s>0\), the degree-0 and degree-\(n\) fractional Hodge Laplacians have spectrum
\[
0\quad\text{(multiplicity 1)},\qquad
\left(\frac{\ell(\ell+n-1)}{R^2}\right)^s
\quad\text{with multiplicity}\quad
m_{n,\ell}=\frac{(2\ell+n-1)(\ell+n-2)!}{\ell!\,(n-1)!},
\quad \ell\ge1.
\tag{3.15}
\]
For \(n=2\), \(m_{2,\ell}=2\ell+1\), recovering the scalar part of Theorem 3.2.

**Proof.** Classical spherical-harmonic spectrum; Hodge star identifies top forms with functions and commutes with the Laplacian in the sense \(\Delta_n*=\,*\Delta_0\). \(\square\)

### Theorem 3.4 (Fractional McKean-Singer supertrace and sharp trace-class threshold)

Let \((M,g)\) be a closed oriented Riemannian \(n\)-manifold and \(s>0\).

1. For every \(t>0\) and \(s>0\), \(e^{-t\Delta_k^s}\) is trace class on \(L^2\Omega^k(M)\), and
   \[
   \sum_{k=0}^n(-1)^k\operatorname{Tr}_{L^2\Omega^k(M)}e^{-t\Delta_k^s}
   =\chi(M).
   \tag{3.16}
   \]
2. The value in (3.16) is independent of \(t>0\), \(s>0\), and the metric (it depends only on the manifold). All nonzero eigenvalues pair between even and odd form degrees under \(D_s=d^{(s)}+\delta^{(s)}\) and cancel in the supertrace.
3. The parameter threshold \(s>0\) is sharp for trace class. With the standard convention \(0^0=1\) on the zero eigenspace, \(e^{-t\Delta^0}=e^{-t}\mathrm{Id}\) is not trace class; for \(s<0\), the nonzero eigenvalues of \(\Delta^s\) tend to \(0\), so \(e^{-t\Delta^s}\) has infinitely many eigenvalues tending to \(1\) and is not compact, hence not trace class.

**Proof.** On the nonzero spectrum of \(\Delta_k\), Weyl's law gives eigenvalues \(\lambda_j\sim C j^{2/n}\to\infty\). For \(s>0\), \(\lambda_j^s\to\infty\), so \(\sum_j e^{-t\lambda_j^s}<\infty\) for every \(t>0\). The kernel \(\mathcal H^k\) is finite dimensional. To prove (3.16), write \(\Omega^\bullet=\Omega^{even}\oplus\Omega^{odd}\). The operator \(D_s\) interchanges these two spaces, satisfies \(D_s^2=\Delta^s\), and commutes with \(\Delta^s\). On each nonzero \(\Delta^s\)-eigenspace \(E_\lambda\) (\(\lambda>0\)), the map \(T_\lambda=D_s/\sqrt{\lambda}:E_\lambda\to E_\lambda\) is self-adjoint and \(T_\lambda^2=\mathrm{Id}\); it maps \(E_\lambda\cap\Omega^{even}\) isomorphically onto \(E_\lambda\cap\Omega^{odd}\). Hence the traces cancel on every nonzero eigenspace. The zero eigenspace contributes the superdimension of \(\ker D_s=\mathcal H^\bullet\), namely \(\sum(-1)^k b_k=\chi(M)\). Part (3) is the spectral behavior just described. \(\square\)

### Proposition 3.5 (A positivity boundary for the scalar fractional heat semigroup)

Let \(M\) be a closed connected Riemannian manifold and consider the scalar fractional Laplacian \((-\Delta_0)^s=\Delta_0^s\) on functions.

1. For \(0<s\le1\) and every \(t>0\), the heat semigroup \(e^{-t\Delta_0^s}\) has a nonnegative integral kernel with respect to \(d\mathrm{vol}_g\). In particular it is positivity preserving.
2. On \(S^1=\mathbb R/2\pi\mathbb Z\), for \(s=2\) and \(t=1/10\), the kernel at distance \(\pi\) is strictly negative:
   \[
   K_{2}(t,\pi)=\sum_{m\in\mathbb Z}e^{-t m^4}e^{im\pi}
   =1+2\sum_{m=1}^{\infty}(-1)^m e^{-t m^4}<0.
   \tag{3.17}
   \]
   More generally, for every \(s\ge2\), setting \(t_s=3\cdot2^{-2s}\) gives \(K_s(t_s,\pi)<0\).

**Proof.** (1) For \(0<s<1\), the function \(x\mapsto x^s\) is a Bernstein function on \([0,\infty)\), so \(e^{-t x^s}\) is completely monotone in \(x\), and there is a positive measure \(\mu_{t,s}\) on \([0,\infty)\) with
\[
e^{-t x^s}=\int_0^\infty e^{-u x}\,\mu_{t,s}(du).
\]
Since the ordinary heat semigroup \(e^{-u\Delta_0}\) on a closed connected Riemannian manifold has strictly positive heat kernel, spectral subordination gives
\[
p_s(t,x,y)=\int_0^\infty p_{\mathrm{heat}}(u,x,y)\,\mu_{t,s}(du)\ge0.
\]
The endpoint \(s=1\) is the ordinary heat semigroup. (This is classical Bernstein subordination; see `references.md`.)
(2) On \(S^1\), \(\Delta_0\) has eigenvalues \(m^2\), so \(\Delta_0^s\) has eigenvalues \(|m|^{2s}\). The integral kernel (without the harmless factor \(1/(2\pi)\)) is
\[
K_s(t,x)=\sum_{m\in\mathbb Z}e^{-t|m|^{2s}}e^{imx}.
\]
At \(x=\pi\),
\[
K_s(t,\pi)=1+2\sum_{m=1}^\infty(-1)^m b_m,\qquad b_m=e^{-t m^{2s}}.
\]
For \(t>0\), \(b_m\) is strictly decreasing in \(m\ge1\). By the alternating-series estimate, the tail sum \(S=\sum_{m=1}^\infty(-1)^m b_m\) satisfies \(S\le -b_1+b_2\), hence
\[
K_s(t,\pi)\le 1-2e^{-t}+2e^{-t2^{2s}}.
\tag{3.18}
\]
For \(s=2\), \(t=1/10\),
\[
1-2e^{-1/10}+2e^{-8/5}=-0.40588\ldots<0,
\]
which proves (3.17). For \(s\ge2\) and \(t=t_s=3\cdot2^{-2s}\le3/16\), one has \(e^{-t}\ge e^{-3/16}\) and \(e^{-t2^{2s}}=e^{-3}\), so
\[
K_s(t_s,\pi)\le 1-2e^{-3/16}+2e^{-3}=-0.558\ldots<0.
\]
\(\square\)

**Status of the missing range.** We prove positivity for \(0<s\le1\) and failure for \(s\ge2\); the exact set of \(s\in(1,2)\) for which positivity fails is not settled in this report (see Open points).

---

## 4. Exact counterexamples on the circle: Leibniz and Stokes

Let \(S^1=\mathbb R/2\pi\mathbb Z\) with the flat metric. On complex Fourier modes, \(\Delta_0e^{imx}=m^2e^{imx}\), so for \(s>0\),
\[
\Delta_0^s e^{imx}=|m|^{2s}e^{imx},\qquad m\ne0,
\]
and \(\Delta_0^s1=0\). Therefore \(A_{s,0}e^{imx}=|m|^{s-1}e^{imx}\) for \(m\ne0\) and \(A_{s,0}1=0\). Since \(d=\partial_x\),
\[
d^{(s)}e^{imx}=i\,m\,|m|^{s-1}e^{imx}\qquad(m\ne0),
\tag{4.1}
\]
and \(d^{(s)}1=0\). In particular,
\[
d^{(s)}\cos(kx)=-k^s\sin(kx)\quad(k=1,2,\ldots)
\tag{4.2}
\]
for every \(s>0\).

### Proposition 4.1 (Exact product-rule defect)

For every \(s>0\),
\[
d^{(s)}(\cos^2 x)-2\cos x\,d^{(s)}(\cos x)
=\bigl(1-2^{s-1}\bigr)\sin(2x)\,dx,
\tag{4.3}
\]
where we identify the 1-form coefficient with its \(dx\) component. Hence the product rule fails for every \(s\ne1\), with an explicit nonzero defect; at \(s=1\) it vanishes and \(d^{(1)}=d\).

**Proof.** \(\cos^2x=(1+\cos2x)/2\). Since \(d^{(s)}1=0\) and \(d^{(s)}\cos2x=-2^s\sin2x\),
\[
d^{(s)}(\cos^2x)=-\frac{2^s}{2}\sin2x=-2^{s-1}\sin2x.
\]
Also \(d^{(s)}\cos x=-\sin x\), so
\[
2\cos x\,d^{(s)}(\cos x)=-2\cos x\sin x=-\sin2x.
\]
The difference is \((1-2^{s-1})\sin2x\). This coefficient is zero for all \(x\) iff \(s=1\). \(\square\)

### Proposition 4.2 (Pathwise Stokes/fundamental-theorem defect and its closed-circle cancellation)

Let \(s>0\) and \(f(x)=\cos 2x\) on the arc \([0,\pi/2]\subset\mathbb R/2\pi\mathbb Z\). Then
\[
\int_0^{\pi/2} d^{(s)}f
=-2^s,\qquad
f(\pi/2)-f(0)=-2,
\tag{4.4}
\]
so
\[
\int_0^{\pi/2}d^{(s)}f-\bigl(f(\pi/2)-f(0)\bigr)=2-2^s,
\tag{4.5}
\]
which vanishes iff \(s=1\). On the other hand, for every \(s>0\) and every periodic smooth function,
\[
\int_0^{2\pi}d^{(s)}f=0,
\tag{4.6}
\]
because \(d^{(s)}f=\partial_x(A_s f)\) is the derivative of a periodic smooth function.

**Proof.** From (4.2), \(d^{(s)}\cos2x=-2^s\sin2x\), and
\[
\int_0^{\pi/2}(-2^s\sin2x)\,dx=-2^s.
\]
The endpoint difference is \(\cos\pi-\cos0=-2\). Equation (4.6) is the periodic fundamental theorem of calculus. \(\square\)

### Remark 4.3 (Closed-manifold Stokes does not detect the failure)

On any closed oriented \(n\)-manifold, for every smooth \((n-1)\)-form \(\eta\),
\[
\int_M d^{(s)}\eta=\int_M d(A_s\eta)=0
\]
for every \(s>0\), since the integral of an exact top form vanishes. Thus integral Stokes over a closed manifold is preserved automatically by the range of \(d^{(s)}\). The genuine nonlocal obstruction appears in pathwise/local Stokes data, in the Leibniz rule, and in adjunction against the classical codifferential; Proposition 4.2 gives an exact one-dimensional witness.

---

## 5. Summary: what survives and what fails

| Structure / property | Spectral fractional construction | Threshold / obstruction |
|---|---|---|
| Self-adjoint nonnegative \(\Delta_k^s\), elliptic order \(2s\) | holds for every \(s>0\) | positive order fails at \(s=0\) |
| Nilpotent complex \(d^{(s)}{}^2=0\) | holds for every \(s>0\) | \(s=1\) is ordinary \(d\); no obstruction to nilpotence alone |
| Adjoint \(\delta^{(s)}=(d^{(s)})^*\), abstract Hodge identity | holds for every \(s>0\) | \(d^{(s)}\delta^{(s)}+\delta^{(s)}d^{(s)}=\Delta^s\) |
| Kernel, images, cohomology, Betti numbers | identical to ordinary de Rham for every \(s>0\) | fractional choice does not change topology |
| Graded Leibniz rule on forms | holds only at \(s=1\) in the spectral family | no-go Theorem 2.1: any graded derivation is local first-order; circle defect \( (1-2^{s-1})\sin2x\) |
| Pathwise Stokes/FTC | only at \(s=1\) | circle defect \(2-2^s\) |
| Closed-manifold top-degree integral | holds for all \(s>0\) | automatic because \(d^{(s)}\) is an exact \(d\)-derivative |
| Heat trace and fractional supertrace | trace class for all \(s>0\); supertrace \(=\chi(M)\) | sharp trace-class boundary at \(s=0\) |
| Scalar heat-kernel positivity on \(S^1\) | holds for \(0<s\le1\) | fails for \(s\ge2\); range \(1<s<2\) open here |
| Isometry naturality | holds for all \(s>0\) | under \(g\mapsto c^2g\), \(d^{(s)}\mapsto c^{1-s}d^{(s)}\); ordinary scale invariance only at \(s=1\) |

---

## 6. Explicit verification

The script `verify_fractional_hodge.py` performs:

1. Finite-dimensional exterior-algebra checks for \(\mathbb T^n\), \(n=2,3,4\), over random integer covectors \(m\):
   - \(W_{m,k}^*=I_{m,k+1}\);
   - \(W I+I W=|m|^2\mathrm{Id}\);
   - nilpotence \(d^2=\delta^2=0\);
   - the fractional identity \(\Delta^{(s)}=|m|^{2s}\mathrm{Id}\) for \(s\in\{0,0.5,1,1.7,3\}\);
   - adjointness and ranks of the exact/coexact projections (3.5).
   The maximum relative error over all checks is \(2.742\times10^{-14}\).
2. Torus Betti-number dimensions and the \(S^2\) fractional heat supertrace for several \(s,t\), returning \(2\) to machine precision.
3. Symbolic exactness of the circle Leibniz defect (4.3) and pathwise Stokes defect (4.5), including the full-circle integral \(0\).
4. The alternating-series negative bound for \(K_2(1/10,\pi)\), giving \(K_2(1/10,\pi)\le-0.40588<0\).

The complete output is saved in `verification_output.txt`.

---

## 7. Open points

1. **Exact positivity range \(1<s<2\).** We proved positivity for \(0<s\le1\) and failure for \(s\ge2\). Numerical evaluations suggest failure for every \(s>1\), but a proof covering \(1<s<2\) on \(S^1\) is not included.
2. **Manifolds with boundary and APS/relative boundary conditions.** The spectral construction can be adapted using a self-adjoint realization of the Hodge Laplacian with absolute/relative or APS boundary conditions, but \(d^{(s)}\) then need not preserve the boundary condition unless the spectral factor commutes with the boundary projection. A mixed boundary Stokes theorem and pathwise boundary defect are not developed here.
3. **General nilpotent graded derivations without agreeing with \(d\) on functions.** Theorem 2.1 classifies the local first-order form of any graded derivation and shows rigidity when \(D_0=d\). A full classification of nilpotent derivations with arbitrary bundle map \(A\) in (2.2) is not needed here and is left aside.
4. **Twisted bundles and nonflat connections.** For a vector bundle \(E\) with connection \(\nabla\), the twisted covariant exterior differential \(d_\nabla\) satisfies \(d_\nabla^2=F_\nabla\wedge\). Spectral fractionalization requires a self-adjoint twisted Hodge Laplacian commuting with \(d_\nabla\); this holds cleanly for flat connections, while curvature produces an order-zero commutator obstruction. A detailed fractional Bianchi/characteristic-class analysis is beyond the present scope.
5. **Fractional zeta/eta invariants.** The supertrace is frozen to \(\chi(M)\), but the fractional spectral zeta residues and eta-type invariants depend on \(s\); extracting topological information beyond the kernel/index contribution is open in this framework.
6. **Non-spectral fractional operators.** All results here concern the functional-calculus Hodge Laplacian. Integral/restricted fractional Laplacians on manifolds with kernels based on geodesic distance are metric-nonlocal in a different way and are not covered by Lemma 1.1.
