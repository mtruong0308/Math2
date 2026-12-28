# Ward-identity classification of local stress tensors in fractional theories: all-order scalar composites, the nonlocal canonical tensor, and fractional Maxwell

**Swarm `smy4pcj4c`, member `m6`.** Direction `d1`.

This report attacks cluster (C), the local stress tensor, by exact Ward-identity algebra. It builds on
`results/fractional_open_qft_findings/swarm_smy4nezdq_m6/` (prior Theorems 2 and 3 on local bilinear
scalars and free Wick algebra), on `results/fractional_qft_string_findings/swarm_smy45encj_m7/`
(fractional Maxwell action and transverse propagator), and on the archived DGR/OS reduction. Nothing
here proves rotation invariance, clustering, mass gap, a phase transition, or existence of an
interacting local stress tensor; such statements are explicitly separated as conditional/open.

**New results proved below (all exact).**

1. **Theorem 1 (all-order composite no-go, scalar).** In the free fractional generalized field on
   \(\mathbb R^d\) with symbol \(K(p)=|p|^{2s}+m^2\), \(0<s<1\), no translation-invariant local
   symmetric \(2\)-tensor that is a finite-order polynomial in \(\varphi\) and its derivatives of
   **arbitrary Wick degree** can solve the two-point translation Ward identity with nonzero canonical
   charge (diagonal contact terms arbitrary). The proof shows that only Wick-degree \(\le 2\) can
   contribute to the two-point insertion; degrees \(\ge 3\) vanish by normal ordering, and the
   bilinear remainder is excluded by the non-polynomial inverse symbol.
2. **Corollary 1.2 (massless free-Wick-algebra no-go in \(d=3\)).** In the window
   \(s\in(3/4,1)\), the **massless** free fractional Wick algebra has no local scalar (spin \(0\))
   operator of dimension \(3\) either; combined with prior Theorem 3 (no spin \(2\)) this excludes
   every local symmetric rank-\(2\) dimension-\(3\) tensor in the massless theory. In the massive
   theory the scalar \(a:\!\varphi^2\!:\) has dimension \(3\) (Remark 1.3), so there only the
   spin-\(2\) traceless part is excluded by prior Theorem 3; Theorem 1.1 still excludes any local
   tensor carrying canonical translation charge.
3. **Theorem 2 (explicit nonlocal canonical tensor and uniqueness).** For every \(K(p)=|p|^{2s}+m^2\)
   we exhibit an explicit symmetric bilinear symbol \(V^{\rm can}_{\mu\nu}(p,q)\) solving
   \((p+q)^\mu V_{\mu\nu}=p_\nu K(q)+q_\nu K(p)\). It is tempered and locally bounded near
   \(p+q=0\), unique modulo zero-charge improvements, and non-polynomial for \(0<s<1\); hence its
   position-space tensor is pseudodifferential of order \(2s\), not a finite-order local tensor. Its
   trace is computed exactly. In \(d=3\), the massless charge-carrying class also contains a
   distributional traceless representative obtained by an explicit nonlocal zero-charge improvement;
   the obstruction to locality is polynomiality of the symbol, not the trace. At \(s=1\) it differs
   from the local improved tensor by a zero-charge improvement.
4. **Theorem 3 (fractional Maxwell no-go).** For free Abelian fractional Maxwell
   \(S_\sigma=\frac14\int F_{\mu\nu}(-\Delta)^{\sigma-1}F^{\mu\nu}\), \(0<\sigma<1\), in any
   dimension \(d\ge2\), no translation-invariant local gauge-invariant finite-order symmetric tensor
   polynomial in \(F\) and derivatives solves the translation Ward identity with nonzero canonical
   charge, even allowing diagonal contact terms. In \(d=4\) there is in fact no local
   gauge-invariant dimension-\(4\) operator at all (so no local dimension-\(4\) stress tensor),
   whereas at \(\sigma=1\) the standard \(F_{\mu\alpha}F_\nu{}^\alpha-\frac14\delta_{\mu\nu}F^2\)
   works.
5. **Theorem 4 (lattice Fourier obstruction).** For \(0<s<1\), the fractional lattice symbol
   \((2-2\cos\theta)^s\) has Fourier coefficients
   \(c_n(s)=(-1)^n\Gamma(2s+1)/[\Gamma(s+n+1)\Gamma(s-n+1)]\), all nonzero. Hence no
   uniformly bounded-degree trigonometric vertex can supply the fractional inverse symbol in the
   momentum-space Ward identity; this extends the prior \(N=6,s=\tfrac12\) finite-cycle witness
   beyond bounded degree.
6. Exact finite-dimensional symbolic checks (polynomial improvement nullspaces, Maxwell rational
   obstruction, scaling dimensions, Fourier coefficients) are in `verify.py` and
   `verify_output.txt` (32/32 checks pass).

---

## 0. Notation and imported inputs

We work in Euclidean \(\mathbb R^d\) with Fourier convention
\[
\hat f(p)=\int_{\mathbb R^d}e^{-ip\cdot x}f(x)\,dx,\qquad
f(x)=\int_{\mathbb R^d}\frac{dp}{(2\pi)^d}e^{ip\cdot x}\hat f(p).
\tag{0.1}
\]
The spectral fractional Laplacian is the multiplier \(|p|^{2s}\). A free centred Gaussian generalized
field \(\varphi\) with covariance symbol \(C(p)=1/K(p)\) has
\[
\langle\varphi(x)\varphi(y)\rangle
=\int_{\mathbb R^d}\frac{dp}{(2\pi)^d}e^{ip\cdot(x-y)}\,C(p),
\qquad K(p)=|p|^{2s}+m^2,\quad 0<s<1,\ m\ge0.
\tag{0.2}
\]
Normally ordered Wick monomials are defined with respect to this Gaussian covariance.

**Imported from the prior volumes (not re-proved).**

* **(I1)** For \(0<s<1\) the covariance (0.2) is reflection positive and defines a nontrivial
  Poincaré-covariant microcausal generalized free field of dimension \((d-2s)/2\)
  (`smy45encj/m1,m2,m4,m8`). Its free Wick-power \(L^2\) threshold in \(d=3\) is
  \(s_n=3(n-1)/(2n)\): \(s_2=3/4,\ s_3=1,\ s_4=9/8\) (`smy4920nh/m6`).
* **(I2)** Prior `smy4nezdq/m6`, Theorem 2: for a polynomial symmetric bilinear vertex
  \(V_{\mu\nu}(p,q)\) and non-polynomial \(K(p)\), any solution of the translation Ward identity
  with arbitrary diagonal contact terms has \((p+q)^\mu V_{\mu\nu}=0\) and hence
  \(V_{\mu\nu}(p,-p)=0\); zero-charge improvements
  \(((p+q)^2\delta_{\mu\nu}-(p+q)_\mu(p+q)_\nu)h(p,q)\) exist. Prior Theorem 3: in \(d=3\),
  \(s\in(3/4,1)\), the free fractional Wick algebra contains no local spin-\(2\) tensor of
  dimension \(3\). Sharpness at \(s=1\) is the improved local scalar stress tensor.
* **(I3)** Prior `smy45encj/m7`: the fractional Maxwell action
  \(S_\sigma=\frac14\int F_{\mu\nu}(-\Delta)^{\sigma-1}F^{\mu\nu}\) has transverse propagator
  \[
  C^{\mu\nu}_\sigma(p)=\frac{\delta^{\mu\nu}-p^\mu p^\nu/p^2}{|p|^{2\sigma}},
  \tag{0.3}
  \]
  and the field-strength two-point function carries the scalar factor \(|p|^{2-2\sigma}\).
* **(I4)** DGR accumulation points in \(d=3\), \(s\in(3/4,1]\), are tight, non-Gaussian, translation-
  and \(B_3\)-invariant, reflection positive, with weighted quartic moments; the only missing OS
  inputs are continuous \(O(3)\) rotation invariance and clustering (`smy4920nh/m7,m8`,
  `smy4nezdq/README`). We use only their free-field/OS context conditionally in §6; no new DGR claim
  is made.

---

## 1. Scalar Ward algebra and all-order composite no-go

### 1.1 Scalar Ward lemma

We first record the algebraic core (a self-contained form of prior Theorem 2; needed for the
all-order and Maxwell reductions below).

**Lemma 1.1 (non-polynomial inverse lemma).** Let \(K\) be a tempered continuous function on
\(\mathbb R^d\setminus\{0\}\) that agrees with no polynomial on any nonempty open set, let
\(C=1/K\), and let \(V_{\mu\nu}(p,q)\) be a polynomial, symmetric in \((\mu,\nu)\) and in
\((p,q)\). Put \(A_\nu(p,q):=(p+q)^\mu V_{\mu\nu}(p,q)\). Suppose that, as functions on the open set
where \(C(p)C(q)\neq0\),
\[
A_\nu(p,q)\,C(p)C(q)=H_\nu(p)+H_\nu(q)
\tag{1.1}
\]
for some functions (or tempered distributions represented on that open set) \(H_\nu\). Then
\[
A_\nu(p,q)\equiv0\qquad\text{and}\qquad V_{\mu\nu}(p,-p)=0\quad\forall p.
\tag{1.2}
\]
*Proof.* Fix \(q_0\) with \(C(q_0)\ne0\). Since \(A_\nu(\cdot,q_0)\) is a polynomial,
\[
H_\nu(p)=A_\nu(p,q_0)C(p)C(q_0)-H_\nu(q_0)=C(p)P_\nu(p)+c_\nu,
\tag{1.3}
\]
where \(P_\nu(p):=A_\nu(p,q_0)C(q_0)\) is polynomial and \(c_\nu\) is a constant. Substituting
(1.3) into (1.1) and multiplying by \(K(p)K(q)\) gives the polynomial identity
\[
A_\nu(p,q)=P_\nu(p)K(q)+P_\nu(q)K(p)+2c_\nu K(p)K(q).
\tag{1.4}
\]
Fix \(q\) in an open set where \(K(q)\neq0\). As a function of \(p\),
\[
A_\nu(p,q)=K(q)P_\nu(p)+\bigl(2c_\nu K(q)+P_\nu(q)\bigr)K(p).
\tag{1.5}
\]
If the coefficient of \(K(p)\) were nonzero, the right-hand side would be a nonzero constant times
the non-polynomial function \(K(p)\) plus a polynomial, contradicting that \(A_\nu(\cdot,q)\) is
polynomial. Hence \(2c_\nu K(q)+P_\nu(q)=0\) for all \(q\) in a nonempty open set. Since \(P_\nu\) is
polynomial and \(K\) is not, this forces \(c_\nu=0\) and then \(P_\nu\equiv0\). Equation (1.4) gives
\(A_\nu\equiv0\). Taylor expanding \(0=A_\nu(p,p+k)=k^\mu V_{\mu\nu}(p,-p)+O(|k|^2)\) in
\(k=p+q\) at fixed \(p\) yields \(V_{\mu\nu}(p,-p)=0\). \(\square\)

For \(K(p)=|p|^{2s}+m^2\) with \(0<s<1\), \(K\) is not polynomial on any open set. In the
contact-free Ward identity the right-hand side of (1.1) contains the nonzero canonical term
\(p_\nu C(p)+q_\nu C(q)\); Lemma 1.1 then yields a contradiction. Allowing arbitrary diagonal
contact terms only changes \(H_\nu\), and Lemma 1.1 shows that the canonical (non-contact) charge
must vanish. This is the content of prior Theorem 2; we shall use both the conclusion and the
contact-term robustness.

### 1.2 All local Wick composites

Let \(T_{\mu\nu}(x)=T_{\nu\mu}(x)\) be a translation-invariant local symmetric \(2\)-tensor that is a
finite linear combination of normally ordered monomials in \(\varphi\) and its derivatives at the
same point:
\[
T_{\mu\nu}(x)=\sum_{n=0}^{N}\ \sum_{\alpha_1,\dots,\alpha_n}
c^{\alpha_1\cdots\alpha_n}_{\mu\nu}\,
:\!\partial^{\alpha_1}\varphi(x)\cdots\partial^{\alpha_n}\varphi(x)\!:
\tag{1.6}
\]
with finite differential order (\(\alpha_j\in\mathbb N_0^d\), only finitely many nonzero, constant
coefficients, symmetric tensor indices). Its Wick degree is the number \(n\) of fields. The
translation Ward identity for the two-point insertion is
\[
\partial_x^\mu\langle T_{\mu\nu}(x)\varphi(y)\varphi(z)\rangle
=-\delta(x-y)\partial_{y^\nu}G(y-z)-\delta(x-z)\partial_{z^\nu}G(y-z)
+W_{\mu\nu}(x;y,z),
\tag{1.7}
\]
where \(G\) is the covariance (0.2) and \(W_{\mu\nu}\) is any distribution supported on the
diagonals \(x=y\), \(x=z\) (the standard contact-term freedom). The coefficient \(1\) of the
displayed canonical terms is the normalization of the translation Ward charge; it is not altered by
\(W\).

**Theorem 1.1 (all-order composite no-go in the free fractional field).** Let \(0<s<1\), \(m\ge0\),
\(d\ge1\), and let \(T_{\mu\nu}\) be of the form (1.6) with arbitrary finite Wick degree and finite
differential order. If (1.7) holds with arbitrary diagonal contact terms, then the Wick-degree-two
part \(V_{\mu\nu}(p,q)\) of \(T\) satisfies
\[
(p+q)^\mu V_{\mu\nu}(p,q)\equiv0,\qquad V_{\mu\nu}(p,-p)=0.
\tag{1.8}
\]
Consequently the canonical translation charge of \(T\) is zero. In particular, **no** local finite
order symmetric tensor polynomial in \(\varphi\) and derivatives, of any finite Wick degree, can
generate translations in the free fractional generalized field with \(0<s<1\).

*Proof.* Let \(T^{(n)}\) denote the degree-\(n\) part of (1.6). We compute
\(\langle T_{\mu\nu}(x)\varphi(y)\varphi(z)\rangle\) by Wick's theorem.

* \(n\ge3\): contract the two external fields \(\varphi(y),\varphi(z)\) with at most two of the
  \(n\) normal-ordered fields. At least \(n-2\ge1\) normal-ordered fields at \(x\) remain
  uncontracted; the expectation of a nonempty normal-ordered monomial in a centred Gaussian field is
  zero. This remains true with derivatives, which only differentiate propagators. Hence
  \(\langle T^{(n)}_{\mu\nu}(x)\varphi(y)\varphi(z)\rangle=0\) for every \(n\ge3\).
* \(n=1\): by Gaussian parity (or Wick's theorem), the three-point function
  \(\langle :\!\partial^\alpha\varphi(x)\!:\varphi(y)\varphi(z)\rangle=0\).
* \(n=0\): a constant tensor \(c_{\mu\nu}\) contributes \(c_{\mu\nu}G(y-z)\), independent of \(x\);
  its \(x\)-divergence is zero and it produces no canonical charge.
* \(n=2\): after normal ordering and symmetrizing the two identical fields, there is a polynomial
  symmetric vertex \(V_{\mu\nu}(p,q)\) (the Fourier transform of the local differential bilinear
  form) such that
  \[
  \langle T^{(2)}_{\mu\nu}(x)\varphi(y)\varphi(z)\rangle
  =\int\frac{dp\,dq}{(2\pi)^{2d}}\,
  e^{i(p+q)\cdot x-ip\cdot y-iq\cdot z}\,
  V_{\mu\nu}(p,q)\,C(p)C(q)
  \tag{1.9}
  \]
  (up to an overall factor \(2\) absorbed into \(V\)). Taking the divergence and Fourier transforming
  (1.7) at total momentum zero gives
  \[
  A_\nu(p,q)C(p)C(q)=H_\nu(p)+H_\nu(q),
  \qquad A_\nu=(p+q)^\mu V_{\mu\nu},
  \tag{1.10}
  \]
  where \(H_\nu(p)+H_\nu(q)\) combines the terms \(p_\nu C(p)+q_\nu C(q)\) coming from the
  canonical right side of (1.7) with the Fourier transform of \(W_{\mu\nu}\), which by translation
  invariance and support on \(x=y\) or \(x=z\) is a sum of a function of \(p\) and a function of
  \(q\). Lemma 1.1 applies with \(K(p)=|p|^{2s}+m^2\) and yields (1.8). \(\square\)

**Remarks.**
1. Equation (1.8) says the non-contact two-point Ward vertex vanishes. The tensor may still be a
   nonzero zero-charge improvement in the bilinear sector (prior (2.4a)), and it may have nonzero
   higher Wick components; but its two-point T-φ-φ insertion carries no translation charge. In the
   free theory, a genuine stress tensor generating translations would act additively on the
   one-particle sector and therefore must have nonzero canonical Ward coefficient on
   \(\varphi\varphi\); Theorem 1.1 excludes it at every Wick degree.
2. The all-order statement is genuinely stronger than prior Theorem 2, which assumed a bilinear
   vertex. Here arbitrary local composites \(:\!\varphi^n\partial^\alpha\varphi\cdots\!:\) are
   allowed, and the proof shows their reduction to the bilinear term is exact in the free
   two-point function (no extra contact contribution from normal-ordered \(n\ge3\) terms).
3. For an interacting measure Theorem 1.1 does not directly apply: higher Wick-degree terms then
   contribute to \(\langle T\varphi\varphi\rangle\) through interaction contractions. This is the
   principal open point for DGR, discussed in §6.

### 1.3 Trace/spin completeness in the 3D free Wick algebra

Prior Theorem 3 excluded a local **spin-\(2\)** dimension-\(3\) tensor in the free fractional Wick
algebra for \(d=3\), \(s\in(3/4,1)\). A symmetric rank-\(2\) tensor decomposes under \(SO(3)\) into a
scalar trace (spin \(0\)) and a symmetric traceless spin-\(2\) part. In the massless theory the
trace is a local scalar and can be excluded as well, completing the massless free Wick-algebra
no-go. In the massive theory a scalar dimension-\(3\) operator exists (Remark 1.3), so there the
exclusion concerns only the spin-\(2\) part.

**Corollary 1.2 (no local dimension-3 scalar or rank-2 tensor in the massless free 3D Wick
algebra).** Let \(d=3\), \(s\in(3/4,1)\), and let \(\varphi\) be the massless free fractional field
with \(C_s(p)=|p|^{-2s}\), \(\Delta=(3-2s)/2\). In the local Wick algebra, no scalar local operator
of scaling dimension \(3\) exists; consequently no local symmetric rank-\(2\) tensor of dimension
\(3\) exists.

*Proof.* By the imported \(L^2\) threshold (`smy4920nh/m6`), in \(s\in(3/4,1)\) only \(n=1,2\) Wick
powers are \(L^2\): \(s_2=3/4<s<s_3=1\) and \(s_n\ge s_3=1\) for \(n\ge3\). A local monomial with
\(n\) fields and \(\ell\) total derivatives has exact massless dimension
\[
\delta(n,\ell)=n\Delta+\ell,\qquad \Delta=\frac{3-2s}{2}.
\tag{1.11}
\]
A scalar (rotation invariant, parity even) monomial requires \(\ell\) even. For \(n=1\),
\(\delta=3\) requires \(\ell=3-\Delta=(3+2s)/2\in(9/4,5/2)\), not an integer. For \(n=2\),
\(\delta=3\) requires \(\ell=3-2\Delta=2s\in(3/2,2)\), not an integer. Terms with \(n\ge3\) are
not in the \(L^2\) Wick algebra in this window because \(s_n=3(n-1)/(2n)\ge s_3=1>s\); this is the
same scope as prior Theorem 3. Prior Theorem 3 already excludes the spin-\(2\) traceless part; the
massless scalar trace is now excluded, so no symmetric rank-\(2\) dimension-\(3\) tensor exists in
the massless free Wick algebra. \(\square\)

**Remark 1.3 (massive scalar trace exists; correction to the naive massive dimension count).** For
the massive covariance \((|p|^{2s}+a)^{-1}\) the mass parameter \(a\) has dimension \(2s\), so a
coefficient polynomial of degree \(k\) shifts the dimension to \(n\Delta+\ell+2sk\). For \(n=2\),
\(\ell=0\), \(k=1\),
\[
2\Delta+0+2s=(3-2s)+2s=3.
\tag{1.12}
\]
Thus the scalar operator \(a:\!\varphi^2\!:\) has dimension \(3\) for every \(0<s<1\), and
\(\delta_{\mu\nu}\,a:\!\varphi^2\!:\) is a local symmetric rank-\(2\) tensor of dimension \(3\) in
the spin-\(0\) (trace) sector; \(:\!\varphi^2\!:\) is an \(L^2\) Wick power for \(s>3/4\). The
massive dimension count therefore does **not** exclude the scalar trace sector. Prior Theorem 3
still excludes the massive spin-\(2\) (traceless) part; a hypothetical massive local stress tensor
would have to use or remove this trace sector, and its canonical translation charge is still zero
by Theorem 1.1 (the vertex \(a\delta_{\mu\nu}\), for example, is polynomial and violates the
charge equation by Lemma 1.1). Only the massless scalar/rank-\(2\) no-go is asserted in Corollary
1.2. (The check of (1.12) is included in `verify.py`.)

At \(s=1\), \(\Delta=1/2\) and \((n,\ell)=(2,2)\) gives dimension \(3\); the trace \(\frac32 m^2-p\cdot q\)
(see §2) and the traceless improved tensor are both local, as they must be.

---

## 2. The explicit nonlocal canonical stress tensor

Prior Theorem 2 says a local polynomial bilinear vertex cannot carry nonzero translation charge for
non-polynomial \(K\). Here we exhibit a charge-carrying symmetric vertex; it is necessarily
nonlocal. Let \(p,q\in\mathbb R^d\), \(m\ge0\), \(K(p)=|p|^{2s}+m^2\), \(0<s<1\), and set
\[
k:=p+q,\qquad r:=\frac{p-q}{2},\qquad
S:=K(p)+K(q),\qquad D:=K(q)-K(p).
\tag{2.1}
\]
For \(k\neq0\) define
\[
\boxed{\displaystyle
V^{\rm can}_{\mu\nu}(p,q)
=\frac{D}{k^2}\bigl(k_\mu r_\nu+r_\mu k_\nu\bigr)
+\left(\frac{S}{2}-\frac{D\,(k\cdot r)}{k^2}\right)\delta_{\mu\nu},
\qquad k^2=|k|^2 .}
\tag{2.2}
\]

**Theorem 2.1 (nonlocal canonical tensor: existence, uniqueness, nonlocality, trace).**

1. **(Identities.)** \(V^{\rm can}\) is symmetric in \((\mu,\nu)\) and under \(p\leftrightarrow q\),
   smooth on \(k\neq0\), bounded near \(k=0\), tempered, and satisfies
   \[
   (p+q)^\mu V^{\rm can}_{\mu\nu}(p,q)=p_\nu K(q)+q_\nu K(p).
   \tag{2.3}
   \]
   Hence the Wick-ordered bilinear tensor with vertex (2.2) satisfies the translation Ward identity
   (1.7) (away from coincident points, or as a distributional point-splitting) with the canonical
   right-hand side normalized to \(1\).
2. **(Uniqueness modulo improvements.)** If \(V\) is any symmetric bilinear solution of (2.3) on
   \(k\neq0\), then \(V-V^{\rm can}=W\) with \(k^\mu W_{\mu\nu}=0\). If \(W\) is polynomial, then
   \(W(p,-p)=0\). There is no polynomial representative in the charge-carrying class (2.3):
   since \(K\) is non-polynomial, any polynomial solution would contradict Lemma 1.1.
3. **(Nonlocality.)** For \(0<s<1\), \(V^{\rm can}\) is not a polynomial in \((p,q)\). In fact
   \(V^{\rm can}=V^{\rm can}_{m=0}+m^2\delta_{\mu\nu}\), and:
   * if \(2s\notin\mathbb Z\), \(V^{\rm can}_{m=0}\) is homogeneous of degree \(2s\notin\mathbb Z\),
     so it cannot be polynomial;
   * if \(2s=1\) (i.e. \(s=\tfrac12\)), for \(d\ge2\) the restriction
     \(p=(t,0,\ldots,0)\), \(q=(0,1,0,\ldots,0)\) gives
     \(V^{\rm can}_{22}=|t|\) (second component, \(d\ge2\)), which is not a polynomial in \(t\).
   Thus the position-space operator is pseudodifferential of order \(2s\), not a finite-order local
   differential tensor.
4. **(Trace.)** In dimension \(d\),
   \[
   V^{\rm can}_{\mu\mu}(p,q)
   =(2-d)\frac{(K(q)-K(p))(k\cdot r)}{k^2}+\frac d2\,(K(p)+K(q)).
   \tag{2.4}
   \]
   Writing \(K=K_0+m^2\) (\(K_0(p)=|p|^{2s}\)):
   \[
   V^{\rm can}_{\mu\mu}(K_0+m^2)=V^{\rm can}_{\mu\mu}(K_0)+d\,m^2.
   \tag{2.5}
   \]
   In \(d=3\), for \(m=0\), the nonlocally improved vertex
   \[
   V'_{\mu\nu}=V^{\rm can}_{\mu\nu}
   +\bigl(k^2\delta_{\mu\nu}-k_\mu k_\nu\bigr)\frac{-V^{\rm can}_{\rho\rho}}{2k^2}
   \tag{2.6}
   \]
   is still a distributional tempered solution of (2.3) and is traceless:
   \(V'_{\mu\mu}=0\). Thus a traceless nonlocal charge-carrying symbol exists in \(d=3\); the
   obstruction to a local stress tensor is not the trace but non-polynomiality.
5. **(Sharpness at \(s=1\).)** For \(K(p)=p^2+m^2\), the polynomial improved vertex
   \[
   V^{\rm imp}_{\mu\nu}(p,q)
   =p_\mu q_\nu+p_\nu q_\mu-\delta_{\mu\nu}\bigl(p\cdot q-m^2\bigr)
   \tag{2.7}
   \]
   satisfies (2.3), and \(V^{\rm can}(s=1)-V^{\rm imp}\) is a zero-charge improvement.

*Proof.* (1) The tensor symmetry is immediate. Under \(p\leftrightarrow q\), \(k\) is fixed,
\(r\mapsto-r\), \(K(p)\leftrightarrow K(q)\), so \(D\mapsto-D\) and \(k\cdot r\mapsto-(k\cdot r)\);
every term in (2.2) is invariant. Using \(p=k/2+r,\ q=k/2-r\),
\[
p_\nu K(q)+q_\nu K(p)
=\frac{k_\nu}{2}\bigl(K(q)+K(p)\bigr)+r_\nu\bigl(K(q)-K(p)\bigr)
=\frac{S}{2}k_\nu+D\,r_\nu.
\tag{2.8}
\]
Contracting (2.2) with \(k^\mu\) gives
\[
k^\mu V^{\rm can}_{\mu\nu}
=\frac{D}{k^2}\bigl(k^2r_\nu+(k\cdot r)k_\nu\bigr)
+\left(\frac S2-\frac{D(k\cdot r)}{k^2}\right)k_\nu
=D\,r_\nu+\frac S2\,k_\nu,
\]
which equals (2.8). Near \(k=0\) with \(p,q\to -p\), smoothness of \(K\) on \(\mathbb R^d\setminus\{0\}\)
(or for \(K_0\) at \(p\ne0\)) gives \(D=O(|k|)\); since \(|k_\mu r_\nu+r_\mu k_\nu|=O(|k|)\) and
\(|k\cdot r|=O(|k|)\), both terms in (2.2) are \(O(1)\). Polynomial growth at infinity is clear
from \(|D|,S\lesssim |p|^{2s}+|q|^{2s}+m^2\), so \(V^{\rm can}\) is tempered and locally integrable
on \(\mathbb R^{2d}\).

(2) Both \(V\) and \(V^{\rm can}\) have the same contraction \(p_\nu K(q)+q_\nu K(p)\), so
\(k^\mu(V-V^{\rm can})_{\mu\nu}=0\). If \(W=V-V^{\rm can}\) is polynomial, expanding
\(0=k^\mu W_{\mu\nu}(p,-p+k)\) at \(k=0\) gives \(W_{\mu\nu}(p,-p)=0\). A polynomial \(V\) solving
(2.3) would give a polynomial solution of (1.1) with nonzero canonical term, contradicting
Lemma 1.1.

(3) Since \(D=V_{\mu\nu}\) depends only on \(K(p),K(q)\), adding \(m^2\) to both leaves \(D\)
unchanged and adds \(m^2\) to \(S/2\), hence adds \(m^2\delta_{\mu\nu}\); this proves the
decomposition. For \(m=0\), \(K(\lambda p)=|\lambda|^{2s}K(p)\) and both \(D,S\) are homogeneous
of degree \(2s\) in \((p,q)\). In (2.2), \(k\) and \(r\) are homogeneous of degree \(1\), while the
ratio \(k_\mu r_\nu/k^2\) and \(D(k\cdot r)/k^2\) are homogeneous of degree \(0\) times \(D\sim
\lambda^{2s}\); hence \(V^{\rm can}\) is homogeneous of degree \(2s\). A polynomial is a sum of
integer homogeneous degrees; if \(2s\notin\mathbb Z\), contradiction. At \(s=\tfrac12\),
\(K(p)=|p|\) and \(D=|q|-|p|\). Take \(d\ge2\), \(p=(t,0,\ldots,0)\), \(q=(0,1,0,\ldots,0)\) with
\(t\in\mathbb R\). Then \(K(p)=|t|\), \(K(q)=1\), so \(k=(t,1,0,\dots)\), \(k^2=t^2+1\), and direct
evaluation of the \(2\)-component of (2.2) gives \(V^{\rm can}_{22}=|t|\) (verified symbolically in
`verify.py`); \(|t|\) is not a polynomial.

(4) Contracting \(\delta_{\mu\nu}\) in (2.2) gives
\(D(k\cdot r+r\cdot k)/k^2+d(S/2-D(k\cdot r)/k^2)=(2-d)D(k\cdot r)/k^2+dS/2\), which is (2.4).
Equation (2.5) follows since \(D\) is unchanged and \(S/2\mapsto S/2+m^2\). For (2.6), set
\(h=-V^{\rm can}_{\rho\rho}/(2k^2)\) in \(W_{\mu\nu}=(k^2\delta_{\mu\nu}-k_\mu k_\nu)h\); then
\(k^\mu W_{\mu\nu}=0\), and
\(W_{\mu\mu}=(3-1)k^2h=-V^{\rm can}_{\rho\rho}\). In \(d=3\), \(V^{\rm can}_{\rho\rho}\) is bounded
near \(k=0\), so \(h\sim k^{-2}\) is locally integrable near \(k=0\) and \(W\) is bounded near
\(k=0\) and tempered at infinity; hence \(V'\) is a tempered distribution solution with zero trace.
(At \(d=2\), \(1/k^2\) is logarithmically non-integrable; we do not claim (2.6) there.)

(5) Direct polynomial algebra gives \((p+q)^\mu V^{\rm imp}_{\mu\nu}
=p_\nu(q^2+m^2)+q_\nu(p^2+m^2)\); subtracting shows the difference has zero contraction. \(\square\)

**Position-space interpretation.** Since \(V^{\rm can}\) has homogeneity \(2s\) (massless), the
bilinear operator is a pseudodifferential quadratic form of order \(2s\): symbolically it involves
\(K(p)=(-\Delta)^s\) acting on one field and inverse powers of \((-\Delta)\) from the \(1/k^2\)
kinematic projector. It is the natural nonlocal Noether energy-momentum tensor of the fractional
kinetic action (cf. Rajabpour, arXiv:1103.3625, who constructs such a nonlocal tensor). The theorem
makes precise that no local polynomial representative in this charge-carrying class exists.

---

## 3. Fractional Maxwell: no local charge-carrying stress tensor

Let \(d\ge2\), \(0<\sigma<1\), and consider the free Abelian fractional Maxwell field with action
\[
S_\sigma[A]=\frac14\int d^dx\,F_{\mu\nu}(-\Delta)^{\sigma-1}F^{\mu\nu},
\qquad F_{\mu\nu}=\partial_\mu A_\nu-\partial_\nu A_\mu,
\tag{3.1}
\]
in transverse gauge with propagator (0.3) (imported (I3)). The field-strength two-point function is
\[
\widehat{\langle F_{\alpha\beta}(p)F_{\gamma\delta}(-p)\rangle}
=|p|^{2-2\sigma}\,\mathbb P_{\alpha\beta,\gamma\delta}(\hat p),
\tag{3.2}
\]
where \(\mathbb P\) is the standard dimensionless transverse \(2\)-form projector. We consider
translation-invariant local gauge-invariant symmetric tensors
\[
T_{\mu\nu}(x)=\text{finite sum of normally ordered polynomial monomials in }F_{\alpha\beta},
\ \partial_{\gamma}F_{\alpha\beta},\ldots
\tag{3.3}
\]
with constant coefficients. The analogue of Ward identity (1.7) is taken with two external
field-strength insertions,
\[
\partial_x^\mu\langle T_{\mu\nu}(x)F_{\rho\sigma}(y)F_{\kappa\lambda}(z)\rangle
=-\delta(x-y)\partial_{y^\nu}\langle F_{\rho\sigma}(y)F_{\kappa\lambda}(z)\rangle
-\delta(x-z)\partial_{z^\nu}\langle F_{\rho\sigma}(y)F_{\kappa\lambda}(z)\rangle
+W_{\mu\nu}(x;y,z),
\tag{3.4}
\]
with \(W\) supported on \(x=y,x=z\).

**Theorem 3.1 (fractional Maxwell Ward no-go).** Assume \(0<\sigma<1\), \(d\ge2\), and let
\(T_{\mu\nu}\) be as in (3.3), symmetric, with finite differential order and arbitrary finite
polynomial degree in \(F\). If (3.4) holds with arbitrary diagonal contact terms, then its
canonical translation charge is zero. In particular there is no local gauge-invariant finite-order
symmetric stress tensor generating translations in free fractional Maxwell for \(0<\sigma<1\).

*Proof.* As in Theorem 1.1, expand \(T\) in Wick degree in \(F\). In the free Gaussian gauge theory,
a normal-ordered monomial of degree \(n\ge3\) in \(F,\partial F,\dots\) has zero two-point function
against two external \(F\)'s (at least one uncontracted normal-ordered field remains, expectation
zero); a degree-\(1\) term has zero three-point function; a degree-\(0\) constant gives no
\(x\)-divergence and no canonical charge. Thus only the quadratic-in-\(F\) part contributes. By
translation invariance and locality it has a polynomial vertex
\(V_{\mu\nu}^{ab,cd}(p,q)\) symmetric in \((\mu,\nu)\), in the external pair labels, and under
\(p\leftrightarrow q\). (Any contact distribution supported on \(y=z\) independently of \(x\) has
zero \(x\)-derivative and cannot affect the non-contact vertex below.)

Now evaluate on a gauge-invariant physical configuration. Work in \(d=4\) first (the same
one-component reduction works in any \(d\ge3\); \(d=2\) is noted below). Use Euclidean coordinates
\((0,1,2,3)\) and take momenta along the \(1\)-direction and transverse polarization along the
\(2\)-direction:
\[
p=(0,P,0,0),\qquad q=(0,Q,0,0),\qquad P,Q\in\mathbb R\setminus\{0\}.
\tag{3.5}
\]
For such a transverse plane wave the only nonvanishing field-strength component is \(F_{12}\): with
\(A_1=0,\ A_2=A_2(p)\), one has \(F_{12}(p)=iP\,A_2(p)\), and the gauge-field propagator gives
\(\langle A_2(p)A_2(-p)\rangle=|P|^{-2\sigma}\). Hence
\[
G(P):=\langle F_{12}(p)F_{12}(-p)\rangle
=P^2|P|^{-2\sigma}=|P|^{2-2\sigma},\qquad
G(Q)=|Q|^{2-2\sigma}.
\tag{3.6}
\]
Because the chosen external state has only \(F_{12}\neq0\), all field-strength indices in the
quadratic part of \(T\) are forced to be \(12,12\); the vertex reduces to a scalar polynomial
\(W(P,Q):=V^{12,12}_{11}(p,q)\) (taking the divergence component \(\nu=1\), which is the only
nonzero component of \(k=p+q\)). Thus the Fourier transform of (3.4) at total momentum zero
becomes the scalar equation
\[
(P+Q)\,W(P,Q)\,G(P)G(Q)=H_1(P)+H_1(Q),
\tag{3.7}
\]
where \(H_1\) combines the canonical terms \(P G(P)\), \(Q G(Q)\) with the diagonal contact terms
(functions of one momentum only). This is exactly (1.1) with
\[
C(P)=G(P)=|P|^{2-2\sigma},\qquad K(P)=G(P)^{-1}=|P|^{2\sigma-2}.
\tag{3.8}
\]
Since \(0<\sigma<1\), \(K\) is continuous on \(P\neq0\), tempered, and not a polynomial on any open
interval (at \(\sigma=\tfrac12\), \(K=|P|^{-1}\), still not a polynomial). Lemma 1.1 forces
\[
W(P,Q)\equiv0.
\tag{3.9}
\]
In the contact-free Ward identity, the right-hand side of (3.7) contains
\(P G(P)+Q G(Q)\), equivalent after dividing to
\[
(P+Q)W(P,Q)=P|Q|^{2\sigma-2}+Q|P|^{2\sigma-2}\not\equiv0
\tag{3.10}
\]
(and the exact rational contradiction at \(\sigma=\tfrac12\) with \(W\) polynomial is checked in
`verify.py`). Thus the canonical charge cannot be nonzero. For \(d=2\), write coordinates
\((0,1)\), take \(p=(0,P)\), \(q=(0,Q)\) and the single transverse polarization \(A_0\); then
\(F_{01}(p)=iP\,A_0(p)\) and the same scalar reduction gives (3.7). For \(d\ge4\) the \(F_{12}\)
plane wave works with all other momenta zero. This proves the claim. \(\square\)

**Corollary 3.2 (scaling-dimension no-go in \(d=4\)).** In the free massless fractional Maxwell
theory in \(d=4\), \(0<\sigma<1\), there is **no local gauge-invariant operator of scaling dimension
\(4\)** at all; in particular no local dimension-\(4\) stress tensor.

*Proof.* From \(\langle F(p)F(-p)\rangle\sim |p|^{2-2\sigma}\), the field strength has exact UV
scaling dimension
\[
\Delta_F=\frac{d}{2}+1-\sigma\Big|_{d=4}=3-\sigma
\tag{3.11}
\]
(equivalently \(\langle F(x)F(0)\rangle\sim |x|^{-2\Delta_F}=|x|^{-6+2\sigma}\)). In the free
theory a local gauge-invariant monomial with \(n\ge1\) field strengths and \(\ell\ge0\) derivatives
has dimension \(n(3-\sigma)+\ell\). Setting this equal to \(4\):
* \(n=1\): \(\ell=1+\sigma\in(1,2)\), not an integer;
* \(n=2\): \(\ell=2\sigma-2<0\);
* \(n\ge3\): \(n(3-\sigma)+\ell\ge 9-3\sigma>6>4\).
No pair \((n,\ell)\) satisfies the equation. At \(\sigma=1\), \(n=2,\ell=0\) gives the standard
Maxwell stress tensor \(F_{\mu\alpha}F_\nu{}^\alpha-\frac14\delta_{\mu\nu}F_{\alpha\beta}^2\),
which is local and conserved on shell. \(\square\)

**Remarks.**
1. Any charge-carrying solution of (3.7) has, after dividing by \(G(P)G(Q)\), a symbol of
   homogeneous degree \(2\sigma-2\in(-2,0)\) (the right side of (3.10) has degree
   \(1+2\sigma-2=2\sigma-1\)); it is therefore necessarily non-polynomial and pseudodifferential
   of negative fractional order relative to the local Maxwell tensor. A nonlocal canonical
   fractional-Maxwell energy-momentum tensor is produced by the Noether/metric variation of (3.1),
   analogous to the scalar case; we do not need its explicit form here.
2. Equation (3.11) and the proof use only the exact free Gaussian two-point function. Interacting
   fractional gauge theories (including the covariant nonlocal action
   \(-\frac12\int\operatorname{tr}(F(\Delta_A+\mu^2)^{\sigma-1}F)\) of prior `smy4nezdq/m7`) are
   not covered; see §6.
3. In BRST language, a local BRST-exact symmetric tensor has vanishing matrix elements on the
   physical cohomology and cannot generate nonzero translations; any physical charge-carrying
   tensor must be BRST-closed and non-exact. Theorem 3.1 excludes it in the free Abelian theory
   independently of gauge fixing.

---

## 4. Lattice finite-range obstruction via exact Fourier coefficients

Prior `smy4nezdq/m6` gave an exact finite-cycle witness: on the \(6\)-cycle with \(s=\tfrac12\),
\(q_6(k)^{1/2}\) is not a degree-\(\le2\) trigonometric polynomial, so a range-\(1\) local vertex
cannot solve the lattice Ward identity. The following exact Fourier formula upgrades this to an
all-orders no-go.

**Theorem 4.1 (all Fourier coefficients of the fractional lattice symbol are nonzero).** Let
\(0<s<1\) and \(f_s(\theta)=|2-2\cos\theta|^s=(2|\sin(\theta/2)|)^{2s}\). Then the Fourier series
\(f_s(\theta)=\sum_{n\in\mathbb Z}c_n(s)e^{in\theta}\) has
\[
c_n(s)=(-1)^n\frac{\Gamma(2s+1)}{\Gamma(s+n+1)\Gamma(s-n+1)},
\qquad n\in\mathbb Z,
\tag{4.1}
\]
and \(0<|c_n(s)|<\infty\) for every \(n\in\mathbb Z\). In particular, \(f_s\) is not a
trigonometric polynomial of any finite degree.

*Proof.* For \(\theta\in(0,2\pi)\), write \(z=e^{i\theta}\). Then
\(f_s(\theta)=(1-z)^s(1-z^{-1})^s\), with the principal branches, and the binomial theorem gives
\[
f_s(\theta)
=\sum_{k,l\ge0}(-1)^{k+l}\binom{s}{k}\binom{s}{l}z^{k-l}.
\tag{4.2}
\]
The coefficient of \(z^n\) is
\[
c_n=(-1)^n\sum_{k\ge\max(0,n)}\binom{s}{k}\binom{s}{k-n}
=(-1)^n\binom{2s}{s+n}
=(-1)^n\frac{\Gamma(2s+1)}{\Gamma(s+n+1)\Gamma(s-n+1)},
\tag{4.3}
\]
where the second equality is Vandermonde's identity and the third is the Gamma definition of the
generalized binomial coefficient. (Equivalently, (4.1) is the standard Beta integral
\(c_n=\frac1{2\pi}\int_{-\pi}^{\pi}e^{-in\theta}f_s(\theta)d\theta\).) For \(0<s<1\), \(s\) is not
an integer, so \(s+n+1\) and \(s-n+1\) are never non-positive integers (the only poles of
\(\Gamma\)); the numerator is finite and nonzero. Hence every \(c_n(s)\neq0\). \(\square\)

**Corollary 4.2 (bounded-degree trigonometric vertices cannot supply the fractional charge symbol).**
Let \(V_{\mu\nu}(p,q)\) be a trigonometric polynomial in each momentum with uniformly bounded degree
(this is the momentum-space form of a translation-invariant bilinear tensor of uniformly bounded
range \(r\)). Then the continuum-form charge equation
\[
(p+q)^\mu V_{\mu\nu}(p,q)=p_\nu K_s(q)+q_\nu K_s(p)
\tag{4.4}
\]
has no solution with \(K_s(k)=q(k)^s\), \(0<s<1\) (respectively \(K_\sigma=q^\sigma\), \(0<\sigma<1\)),
in the following exact sense: after clearing the finitely many trigonometric coefficients in a
lattice Ward identity, the \(q\)-dependence at fixed generic \(p\) contains a nonzero trigonometric
multiple of \(K_s(q)\). Indeed, in one dimension \(K_s(\theta)=|2-2\cos\theta|^s\) has the nonzero
Fourier series (4.1) and a branch singularity \(|2\sin(\theta/2)|^{2s}\) at \(\theta=0\); multiplying
by a nonzero trigonometric polynomial is an analytic factor near \(\theta=0\) and leaves a
non-analytic function (a finite-order zero can shift the exponent but not make it integer).
Hence the result is not a trigonometric polynomial of any finite degree, whereas in a lattice Ward
identity the corresponding left-hand side is a finite trigonometric coefficient times the
trigonometric vertex \(V\) and hence a trigonometric polynomial. The prior \(N=6,s=\tfrac12\) exact calculation is
the finite-cycle shadow of this all-orders obstruction. We do not formulate a full discrete
Ward identity with its finite-difference translation generator here; Theorem 4.1 and this
corollary concern the momentum symbol and the class of uniformly finite-range vertices.

---

## 5. Exact finite-dimensional and symbolic witnesses

`verify.py` performs deterministic symbolic/exact checks; its output is saved in
`verify_output.txt` (32/32 PASS). The checks are:

1. **Symbolic identities for \(V^{\rm can}\):** symmetry, \(p\leftrightarrow q\) symmetry, Ward
   contraction, and trace formula (Theorem 2.1(1),(4)) verified in \(d=2,3,4\).
2. **Non-polynomiality:** \(V^{\rm can}_{11}=t^{3/2}\) at \(s=3/4\) on
   \(p=(t,0,0),q=(0,t,0)\); \(V^{\rm can}_{22}=|t|\) at \(s=1/2\) on
   \(p=(t,0,0),q=(0,1,0)\); `sympy.Poly` rejects both as polynomials.
3. **Sharpness at \(s=1\):** \(V^{\rm imp}\) satisfies the Ward identity with
   \(K=p^2+m^2\); \(V^{\rm can}(s=1)-V^{\rm imp}\) has zero contraction.
4. **Trace representative:** mass shift of \(V^{\rm can}_{\mu\mu}\) is \(3m^2\) in \(d=3\); the
   improvement (2.6) is transverse and makes the trace vanish identically.
5. **Exact finite-dimensional improvement classification:** general homogeneous symmetric
   polynomial vertices \(V_{\mu\nu}(p,q)=V_{\nu\mu}=V_{\mu\nu}(q,p)\) in \(d=3\) degree
   \(0,1,2\), with \(k^\mu V_{\mu\nu}=0\). Solution-space dimensions are \(0,0,6\), and every
   null vector satisfies \(V(p,-p)=0\) exactly over \(\mathbb Q\). (Degree \(2\) contains the
   trace-type improvements \((k^2\delta_{\mu\nu}-k_\mu k_\nu)\) and transverse-traceless
   improvements.)
5b. **Massive scalar dimension check (Remark 1.3):** \(2\Delta=3-2s\neq3\) symbolically, while
   \(2\Delta+0+2s=3\): the massive scalar \(a:\!\varphi^2\!:\) of dimension \(3\) exists and is
   not excluded; only the massless scalar is excluded in Corollary 1.2.
6. **Fractional Maxwell:** \(G(P)=|P|^{2-2\sigma}\) on the \(F_{12}\) plane wave; for
   \(\sigma=\tfrac12\), the polynomial identity \(PQ(P+Q)W=P^2+Q^2\) has no polynomial solution
   \(W\) of degree \(\le3\) (rank test of the exact rational linear system); the \(d=4\) scaling
   equation \(n(3-\sigma)+\ell=4\) has no solution for rational samples \(\sigma\in(0,1)\),
   \(n\le6,\ell\le12\).
7. **Lattice Fourier coefficients:** exact \(c_n(s)\) nonzero for \(s=\tfrac12,\tfrac34\) and
   \(|n|\le3\); high-precision quadrature agrees with (4.1) to \(2.3\times10^{-41}\).

---

## 6. Interacting DGR, conditional statements, and open problems

The results above are exact for the free fractional generalized field and free Abelian fractional
Maxwell. They do **not** prove or disprove existence of a local stress tensor for the interacting
DGR fractional \(\Phi^4_3\) accumulation points, nor for the interacting covariant nonlocal gauge
action. We record precisely what is and is not implied.

### 6.1 Formal weak-coupling obstruction for interacting Wick composites

Before turning to DGR specifically, the free theorem yields a precise formal perturbation statement that
covers interacting Wick composites with a regular weak-coupling expansion.

**Proposition 6.1 (formal weak-coupling no-go).** Consider a formal Euclidean scalar theory with
action \(S_0+\lambda\int\varphi^4\) around a centred Gaussian with covariance
\(C=(|p|^{2s}+m^2)^{-1}\), \(0<s<1\), and a local symmetric tensor with a formal power-series
expansion
\[
T_{\mu\nu}(x;\lambda)=\sum_{k\ge0}\lambda^k T^{(k)}_{\mu\nu}(x),
\tag{6.1}
\]
where every \(T^{(k)}\) is a finite-order local Wick polynomial in \(\varphi\) and its derivatives
(arbitrary Wick degree). Suppose the renormalized two-point translation Ward identity holds order by
order in \(\lambda\) with the canonical right-hand side normalized to \(1\) and diagonal contact
terms allowed. Then the non-contact canonical Ward vertex of \(T\) vanishes at order \(\lambda^0\);
since the canonical term is already nonzero at order \(\lambda^0\), only contact distributions can
balance it, so \(T\) cannot generate translations (its canonical charge is zero). In particular no
regular weak-coupling local stress tensor exists.

*Proof.* Expand the connected two-point insertion
\(\langle T_{\mu\nu}(x;\lambda)\varphi(y)\varphi(z)\rangle_c\) in powers of \(\lambda\). At order
\(\lambda^0\) it equals \(\langle T^{(0)}_{\mu\nu}(x)\varphi(y)\varphi(z)\rangle_0\) in the free
Gaussian theory. By the Wick expansion used in the proof of Theorem 1.1, all Wick degrees
\(n\ne2\) of \(T^{(0)}\) give zero (degrees \(\ge3\)), zero by parity (degree \(1\)), or no
\(x\)-derivative/canonical charge (degree \(0\)); the degree-\(2\) part is a polynomial vertex and
Lemma 1.1 forces its canonical vertex to vanish. On the right-hand side, the canonical term
\(-\delta(x-y)\partial_{y^\nu}G(y-z)-\delta(x-z)\partial_{z^\nu}G(y-z)\) is nonzero already at
order \(\lambda^0\) because \(G=C\) and \(C\not\equiv0\). Interaction corrections to
\(\langle T\varphi\varphi\rangle_c\) start at order \(\lambda^1\) and cannot cancel a nonzero order
\(\lambda^0\) canonical term. Diagonal contact terms cannot create a nonzero non-contact Ward
vertex, so they may formally absorb the canonical contact term only in the zero-charge case.
Higher orders do not alter the order-\(\lambda^0\) non-contact vertex. \(\square\)

The statement is formal because the \(\lambda\)-series need not converge: in the DGR scaling variable
\(g=\lambda\varepsilon^{4s-3}\) the bare Taylor series in fact has radius zero (`smy4nezdq/m5`). It
therefore says that an interacting local stress tensor cannot arise as an ordinary weak-coupling
renormalized composite with finite coefficients at \(\lambda=0\); a non-perturbative definition or
singular/nonlocal mixing at \(\lambda=0\) would be required.

### 6.2 Why the DGR lattice measure is not covered by Theorem 1.1

In an interacting measure the Wick expansion of a local tensor \(T_{\mu\nu}\) of degree \(n\ge3\)
in \(\varphi\) no longer has zero \(\langle T\varphi\varphi\rangle\): fields at \(x\) can contract
with interaction vertices. Formally, in perturbation theory around the Gaussian fixed point, a
degree-\(n\) tensor contributes to the connected two-point insertion first with
\(L=(n-2)/2\) loops for quartic interactions; for \(n=3\) it is parity odd/vanishes, for \(n=4\)
it enters at one loop. Thus:

* at **tree level** only the bilinear part contributes, and the non-polynomial inverse symbol
  argument applies;
* at **one loop and beyond**, higher-degree local composites can generate nonlocal momentum
  functions through loop integrals, so cancellation of the fractional Ward symbol is not excluded
  by free Wick algebra.

In the DGR window \(d=3\), \(s\in(3/4,1)\), the theory is superrenormalizable and power counting
excludes field-strength and coupling renormalization (`smy4920nh/m6`, imported); only vacuum and
mass counterterms occur. Nevertheless, renormalized composite operators such as a candidate stress
tensor may mix and acquire loop contributions; no theorem in the prior volumes computes them.
Therefore the free no-go does not extend to DGR without a new composite-operator analysis.

### 6.3 Conditional UV-scaling no-go

The following is a clean conditional statement; its hypothesis (exact UV homogeneity of the
interacting two-point function) is not established for DGR and should not be assumed.

**Proposition 6.2 (conditional).** Let a translation-invariant Euclidean scalar theory in \(d=3\)
have a symmetric local tensor \(T_{\mu\nu}\) whose connected vertex with two fundamental fields is a
polynomial \(V_{\mu\nu}(p,q)\) of finite degree \(m\), and suppose its connected two-point momentum
symbol satisfies
\[
C(p)=c\,|p|^{-2s}(1+o(1))\qquad(|p|\to\infty),\qquad c>0,\quad 0<s<1,
\tag{6.2}
\]
with \(C(p)C(q)\neq0\) on large momenta. If the two-point translation Ward identity holds with
nonzero canonical coefficient and diagonal contact terms of lower homogeneity, then
\[
m+1=2s+1,\qquad\text{i.e.}\qquad m=2s,
\tag{6.3}
\]
which is impossible for \(s\in(0,1)\setminus\{\tfrac12\}\) and impossible at \(s=\tfrac12\) too
because \(|p|\) is not a polynomial. Hence no polynomial connected vertex of finite degree can
carry the canonical charge under (6.2).

*Proof.* In momentum space the Ward identity reads
\(A_\nu(p,q)C(p)C(q)=H_\nu(p)+H_\nu(q)\) with \(A_\nu=(p+q)^\mu V_{\mu\nu}\). At large independent
momenta, substituting (6.2) and dividing by \(C(p)C(q)\) gives
\[
A_\nu(p,q)=c^{-1}\bigl(p_\nu |q|^{2s}+q_\nu |p|^{2s}\bigr)(1+o(1))+\text{contact},
\tag{6.4}
\]
homogeneous of degree \(2s+1\) in \((p,q)\). The left side is a polynomial of degree at most
\(m+1\). Comparing leading homogeneous parts forces \(m+1=2s+1\) (or \(A=0\) on an open cone if
the leading term vanished, contradicting the nonzero coefficient). At \(s=\tfrac12\) the degree
is \(2\), but the function \(|p|\) is not homogeneous-polynomial; substituting \(p=(t,0,0)\),
\(q=(0,1,0)\) shows \(p_\nu|q|+q_\nu|p|\) has an \(|t|\) term and is not polynomial. \(\square\)

For DGR, only weighted negative Sobolev estimates and tightness are proved, not (6.2); moreover the
connected vertex with two φ's in an interacting theory need not be polynomial even if
\(T_{\mu\nu}\) is local (composite renormalization and descendant operators). Thus Proposition 6.2
is a reduction to a precise analytic input, not a DGR theorem.

### 6.4 What a DGR local stress tensor would have to be

Combining Theorem 1.1, Corollary 1.2 and Proposition 6.2, a hypothetical local stress tensor in
the interacting DGR limit would necessarily:

1. not be a massless free Wick composite of dimension \(3\) (in the massless free UV scaling
   algebra neither the trace nor the spin-\(2\) part has dimension \(3\); the massive scalar
   \(a:\!\varphi^2\!:\) of Remark 1.3 is not a UV scaling operator at the massless fixed point);
2. have a genuinely interacting connected \(\varphi\varphi\) vertex that is **not** a finite
   polynomial, or else the exact UV homogeneity (6.2) must fail in a precise way that cancels
   the non-integer degree;
3. satisfy the translation Ward identity with the nonlocal fractional kernel; its trace
   (anomaly) can in principle be a local scalar only if the would-be trace class is realizable by
   renormalized composites, which is not established.

This is consistent with the conditional OS/Wightman statement of prior `smy4nezdq/m6`: existence of
an \(O(3)\)-invariant clustering DGR limit would give a microcausal Wightman field, but the
Wightman axioms do not imply a local stress tensor. The free fractional generalized field is the
sharp counterexample: it satisfies Poincaré covariance, reflection positivity and microcausality,
yet has no local finite-order stress tensor (Theorems 1.1, 2.1, Corollary 1.2).

### 6.5 Open statements (not claimed)

* **DGR local stress tensor:** existence or non-existence for interacting fractional \(\Phi^4_3\)
  remains open. Required inputs: renormalized composite \(\varphi^2\), \(\partial\varphi\partial\varphi\),
  \(\varphi^4\) OPE and dimensions in the DGR limit; exact UV homogeneity or a nonlocal
  counterterm/Ward analysis; control of loop-induced non-polynomial vertices.
* **Fractional Maxwell interacting / covariant nonlocal gauge action:** Theorem 3.1 covers free
  Abelian fractional Maxwell in transverse gauge. The covariant nonlocal action
  \(-\frac12\int\operatorname{tr}(F(\Delta_A+\mu^2)^{\sigma-1}F)\) is gauge invariant and has local
  BRST (`smy4nezdq/m7`), but its quantum positivity/renormalizability and stress tensor are open;
  no claim is made.
* **Trace anomaly in DGR:** the free trace structure (2.4)–(2.6) is exact algebra, but whether an
  interacting DGR trace is local/anomalous is open; the singular traceless improvement (2.6) is
  distributional and not an allowed local counterterm.
* **Mass-gap / clustering / \(O(3)\):** untouched here; the stress-tensor no-go is independent of
  those open questions.

---

## 7. Summary of novelty relative to prior volumes

* Prior `smy4nezdq/m6` proved the momentum-space no-go for **polynomial bilinear** vertices and the
  **spin-2** scaling obstruction in the free Wick algebra. This report adds:
  * all-order Wick-composite reduction (Theorem 1.1), removing the bilinear restriction in the free
    two-point Ward identity;
  * the massless trace/spin-0 part of the free 3D Wick-algebra no-go (Corollary 1.2), completing
    the rank-2 exclusion in the massless theory, with the massive scalar \(a:\varphi^2:\) exception
    recorded in Remark 1.3;
  * an explicit charge-carrying **nonlocal** canonical symbol \(V^{\rm can}\) with uniqueness,
    non-polynomiality, trace formula, and a distributional traceless representative (Theorem 2.1);
  * the fractional-Maxwell gauge-sector no-go and \(d=4\) scaling obstruction (Theorem 3.1,
    Corollary 3.2), previously absent;
  * the all-orders lattice Fourier-coefficient nonlocality theorem (Theorem 4.1, Corollary 4.2),
    extending the \(N=6,s=\tfrac12\) witness;
  * exact finite-dimensional verification of polynomial improvement nullspaces and Maxwell rational
    obstruction.
* Prior `smy45encj/m4` proved the 2D worldsheet weight obstruction; prior `smy4920nh/m6` gave Wick
  thresholds; prior `smy45encj/m7` gave the fractional Maxwell action/propagator; all cited, not
  re-proved. Rajabpour arXiv:1103.3625 is prior art for the existence of a nonlocal canonical
  energy-momentum tensor in fractional scalar theories; Theorem 2.1 makes the local-vs-nonlocal
  distinction exact and classifies all bilinear solutions.

No claim is made that rotation invariance, clustering, mass gap, a phase transition, or a local
stress tensor for interacting DGR/fractional gauge theories has been proved.
