# A conserved Hermitian KL-diagonal stress tensor for the OS-reconstructed spectral fractional generalized free field

**Swarm `smy53ro7n`, member `m1`, direction `d4` (target Q6).**

**Status.** Complete proof of the results below, together with deterministic symbolic/numerical verification in `verify.py` (output in `verify_output.txt`, ending in `ALL CHECKS PASSED`). Archived inputs are separated from new material in §6 and `sources.md`.

---

## 0. Summary

Let \(0<s<1\), let \(\mu>0\) be the mass parameter of the archived massive spectral fractional covariance, and let \(d=2\) (one space and one time dimension). The archived Osterwalder--Schrader reconstruction produces a Poincaré-covariant generalized free scalar Wightman field \(\phi\) whose one-particle spectral measure is supported on the whole positive mass half-line, with strictly positive Källén--Lehmann density
\[
  \rho_{s,\mu}(\lambda)
  =\frac{\sin(\pi s)}{\pi}\,
   \frac{\lambda^s}
   {\mu^{4s}+2\mu^{2s}\lambda^s\cos(\pi s)+\lambda^{2s}},
  \qquad \lambda>0 .
\tag{0.1}
\]
The archived reports showed that (i) no local weight-\((2,0)\) stress tensor exists in this sector, and (ii) the naive Lorentzian continuation of the *spectral metric-variation* divided-difference kernel is complex/non-Hermitian on timelike momenta. The surviving open point was whether *another* Hermitian nonlocal stress tensor can be built for the OS generalized free field.

This report constructs it.

As above, a future on-shell four-momentum of mass squared \(\lambda>0\) has
\(p^0=\omega_{\lambda,p}=\sqrt{(p^1)^2+\lambda}\). Define the symmetric one-particle tensor kernel
\[
  K^{\mu\nu}_{\lambda}(p,q)
  :=p^\mu q^\nu+q^\mu p^\nu-\eta^{\mu\nu}\bigl(p\!\cdot\! q-\lambda\bigr),
  \qquad
  \eta=\operatorname{diag}(+1,-1).
\tag{0.2}
\]
Here \(p\cdot q=p^0q^0-p^1q^1\).

**Theorem 1 (canonical KL-diagonal stress density).**
For every \(0<s<1\) and \(\mu>0\), the Fock space of the OS-reconstructed generalized free field carries a nonlocal, symmetric, conserved, Hermitian rank-two operator-valued distribution \(T^{\mu\nu}(x)\) such that:

1. **(Hermiticity and symmetry.)** For \(h\in C_c^\infty(\mathbb R^2)\),
   \[
     T^{\mu\nu}(h)^*=T^{\mu\nu}(\bar h),\qquad T^{\mu\nu}=T^{\nu\mu}.
   \tag{0.3}
   \]
   In particular \(T^{\mu\nu}(h)\) is Hermitian/symmetric on its stated dense domain for real \(h\) (its closure may be taken in the standard quadratic-form sense).
2. **(Local conservation and covariance.)**
   \[
     \partial_\mu T^{\mu\nu}(x)=0,\qquad
     T^{\mu\nu}(x)\ \text{is a Poincaré-covariant rank-two distribution.}
   \tag{0.4}
   \]
3. **(Energy--momentum charges and positive energy.)**
   \[
     P^0=\int_{\mathbb R} dx\,T^{00}(0,x)
       =d\Gamma\!\left(\omega_{\lambda,p}\right),\qquad
     P^1=\int_{\mathbb R} dx\,T^{01}(0,x)
       =d\Gamma\!\left(p\right),
   \tag{0.5}
   \]
   where \(d\Gamma\) is second quantization on bosonic Fock space. Consequently
   \[
     \langle\Psi,P^0\Psi\rangle\ge 0\quad\text{for every }\Psi\text{ in the Fock space},
   \tag{0.6}
   \]
   with equality if and only if \(\Psi\) is a multiple of the vacuum. Thus the integrated energy is positive and the vacuum is the unique zero-energy state.
4. **(Exact one-particle kernel and trace.)** Between one-particle mass eigenstates \((\lambda,p)\), \((\lambda,q)\), the kernel is \(K^{\mu\nu}_{\lambda}(p,q)\), diagonal in the Källén--Lehmann mass \(\lambda\), and
   \[
     \eta_{\mu\nu}K^{\mu\nu}_{\lambda}(p,q)=2\lambda .
   \tag{0.7}
   \]
5. **(Nonlocality and distinction from the spectral metric-variation kernel.)**
   \(T^{\mu\nu}\) is diagonal in the Källén--Lehmann mass variable and therefore is not a finite-order local differential polynomial in \(\phi\). It is not the archived spectral metric-variation kernel: the latter contains the nonzero off-diagonal divided difference \(L_s(\lambda,\lambda')\), whereas \(K_\lambda^{\mu\nu}\) vanishes between distinct mass shells and has no branch cut.

An optional explicit pair-sector completion is given in Proposition 4.1; it produces a full quadratic field with nonzero vacuum-to-two-particle matrix element while leaving (0.3)--(0.7) intact.

---

## 1. Setting and archived Fock-space input

We work on \(1+1\)-dimensional Minkowski space with signature \(\eta=\operatorname{diag}(+1,-1)\). For a future mass-shell four-momentum \(p=(p^0,p^1)\) of mass squared \(\lambda>0\) we write
\[
  p^0=\omega_{\lambda,p}:=\sqrt{(p^1)^2+\lambda}.
\]
In one-dimensional momentum integrals below, \(dp\) integrates the spatial component \(p^1\in\mathbb R\); squares of spatial components are always written explicitly as \((p^1)^2\), while \(p^2:=p\cdot p\). The invariant measure on the positive hyperboloid is
\[
  d\mu_\lambda(p):=\frac{dp}{(2\pi)\,2\omega_{\lambda,p}} .
\tag{1.1}
\]
Let
\[
  d\nu(\lambda):=\rho_{s,\mu}(\lambda)\,d\lambda
  \qquad (0<s<1)
\tag{1.2}
\]
be the archived Källén--Lehmann measure (0.1). The one-particle Hilbert space of the generalized free field is the direct integral
\[
  \mathcal K
  :=\int_{(0,\infty)}^\oplus \mathcal H_\lambda\,d\nu(\lambda),
  \qquad
  \mathcal H_\lambda:=L^2\!\left(\mathbb R,d\mu_\lambda\right),
\tag{1.3}
\]
with inner product
\[
  \langle\Psi_1,\Psi_2\rangle_{\mathcal K}
  =\int_0^\infty d\nu(\lambda)
    \int_{\mathbb R}d\mu_\lambda(p)\,
      \overline{\Psi_1(\lambda,p)}\,\Psi_2(\lambda,p).
\tag{1.4}
\]
This is positive because \(\rho_{s,\mu}(\lambda)>0\). The bosonic Fock space is
\(\mathcal F(\mathcal K)=\bigoplus_{n\ge0}\mathcal K^{\otimes_s n}\), with vacuum \(\Omega\). For a decomposable one-particle operator \(B=\int^\oplus B_\lambda\,d\nu(\lambda)\), \(d\Gamma(B)\) acts on the \(n\)-particle sector as \(\sum_{j=1}^n B^{(j)}\) (and is \(0\) on \(\Omega\)).

These are the standard Fock-space form of the archived OS reconstruction. We import from the archive: existence of the positive Wightman generalized free field, its positivity and microcausality, and the exact density (0.1). We do not re-prove reflection positivity or OS reconstruction.

---

## 2. Definition of the KL-diagonal stress distribution

### 2.1 The one-particle tensor kernel

For \(\lambda>0\) and two future on-shell momenta \(p,q\) with \(p^2=q^2=\lambda\), put
\[
  K_\lambda^{\mu\nu}(p,q)
  :=p^\mu q^\nu+q^\mu p^\nu-\eta^{\mu\nu}(p\cdot q-\lambda).
\tag{2.1}
\]
Equivalently,
\[
  K_\lambda^{\mu\nu}(p,q)=2p^{(\mu}q^{\nu)}-\eta^{\mu\nu}(p\cdot q-\lambda).
\]
It is real and symmetric in \(p,q\):
\[
  K_\lambda^{\mu\nu}(p,q)=K_\lambda^{\nu\mu}(p,q)=K_\lambda^{\mu\nu}(q,p).
\tag{2.2}
\]

### 2.2 Smeared one-particle operators

For \(h\in C_c^\infty(\mathbb R^2)\) define
\[
  \widetilde h(k_0,k_1)
  :=\int_{\mathbb R^2} h(t,x)\,
    e^{\,i(k_0t-k_1x)}\,dt\,dx .
\tag{2.3}
\]
For each \(\lambda>0\), define an integral operator \(B_\lambda^{\mu\nu}(h)\) on
\(\mathcal S(\mathbb R)\subset\mathcal H_\lambda\) by
\[
  \bigl(B_\lambda^{\mu\nu}(h)\psi\bigr)(p)
  :=\int_{\mathbb R} d\mu_\lambda(q)\,
    \widetilde h\!\left(\omega_{\lambda,p}-\omega_{\lambda,q},\,p-q\right)
    K_\lambda^{\mu\nu}(p,q)\,\psi(q).
\tag{2.4}
\]
Because \(\widetilde h\) is Schwartz, \(K_\lambda^{\mu\nu}\) is polynomial, and
\(\omega_{\lambda,q}\ge\sqrt\lambda>0\), the integral converges absolutely and maps Schwartz functions to Schwartz functions. Thus (2.4) gives a densely defined symmetric operator. For \(h\) real, symmetry follows from
\[
  \overline{\widetilde h(k)}
  =\widetilde h(-k),\qquad
  K_\lambda^{\mu\nu}(p,q)=K_\lambda^{\mu\nu}(q,p),
\tag{2.5}
\]
as checked explicitly in §3.1.

Let
\[
  B^{\mu\nu}(h):=\int_{(0,\infty)}^\oplus B_\lambda^{\mu\nu}(h)\,d\nu(\lambda).
\tag{2.6}
\]
This is a densely defined decomposable operator on \(\mathcal K\). Define the stress distribution on the dense finite-particle domain generated by Schwartz sections with compact support in \(\lambda\in(0,\infty)\) by
\[
  \boxed{\ T^{\mu\nu}(h):=d\Gamma\!\left(B^{\mu\nu}(h)\right).\ }
\tag{2.7}
\]
Since \(h\mapsto T^{\mu\nu}(h)\) is continuous in the test-function topology, (2.7) is an operator-valued distribution. Formally, in creation/annihilation notation,
\[
  T^{\mu\nu}(h)
  =\int_0^\infty d\nu(\lambda)
    \int_{\mathbb R}d\mu_\lambda(p)
    \int_{\mathbb R}d\mu_\lambda(q)\,
      \widetilde h(p-q)\,
      K_\lambda^{\mu\nu}(p,q)\,
      a_\lambda^*(p)a_\lambda(q),
\tag{2.8}
\]
with \(p-q=(\omega_{\lambda,p}-\omega_{\lambda,q},p-q)\). Formula (2.8) is only notation for the well-defined second-quantized operator (2.7).

The operator is number-preserving and annihilates the vacuum:
\[
  T^{\mu\nu}(h)\Omega=0.
\tag{2.9}
\]
Its one-particle restriction is exactly \(B^{\mu\nu}(h)\); equivalently, between generalized one-particle mass eigenstates its kernel is diagonal in \(\lambda\) and equals \(K_\lambda^{\mu\nu}(p,q)\).

---

## 3. Proof of Theorem 1

### 3.1 Hermiticity and symmetry

The kernel in (2.4) is
\[
  B_{\lambda,p,q}:=
  \widetilde h\!\left(\omega_{\lambda,p}-\omega_{\lambda,q},p-q\right)
  K_\lambda^{\mu\nu}(p,q).
\]
For \(\phi,\psi\in\mathcal S(\mathbb R)\),
\[
  \langle\phi,B_\lambda(h)\psi\rangle_{\mathcal H_\lambda}
  =\int d\mu_\lambda(p)d\mu_\lambda(q)\,
    \overline{\phi(p)}\,B_{\lambda,p,q}\,\psi(q).
\]
For real \(h\), using (2.5),
\[
  \overline{B_{\lambda,p,q}}
  =\widetilde h\!\left(\omega_{\lambda,q}-\omega_{\lambda,p},q-p\right)
   K_\lambda^{\mu\nu}(q,p)
  =B_{\lambda,q,p}.
\]
After interchanging \(p\leftrightarrow q\) in the inner product, this gives
\(\langle\phi,B_\lambda(h)\psi\rangle
 =\langle B_\lambda(h)\phi,\psi\rangle\).
Integrating over \(\lambda\) against the positive measure \(d\nu\) preserves symmetry. Hence
\[
  T^{\mu\nu}(h)^*=T^{\mu\nu}(\bar h),
\]
and \(T^{\mu\nu}(h)\) is symmetric on the dense domain described above for real \(h\); its closure can be taken in the standard quadratic-form sense. The same identities give
\(T^{\mu\nu}=T^{\nu\mu}\), since \(K^{\mu\nu}=K^{\nu\mu}\).

### 3.2 Conservation

We prove the algebraic identity
\[
  (p-q)_\mu K_\lambda^{\mu\nu}(p,q)=0
  \qquad\text{whenever }p^2=q^2=\lambda .
\tag{3.1}
\]
Using \(p\cdot p=q\cdot q=\lambda\),
\[
\begin{aligned}
  (p-q)_\mu\bigl(p^\mu q^\nu+q^\mu p^\nu\bigr)
  &=(\lambda-p\cdot q)q^\nu+(p\cdot q-\lambda)p^\nu \\
  &=-(\lambda-p\cdot q)(p-q)^\nu .
\end{aligned}
\]
On the other hand,
\[
  -(p-q)_\mu\,\eta^{\mu\nu}(p\cdot q-\lambda)
  =-(p-q)^\nu(p\cdot q-\lambda)
   =+(\lambda-p\cdot q)(p-q)^\nu ,
\]
so the two contributions cancel, proving (3.1). Equivalently, in abstract index notation,
\[
  (p-q)_\mu K_\lambda^{\mu\nu}
  =(\lambda-p\cdot q)(q^\nu-p^\nu)
   -(p\cdot q-\lambda)(p-q)^\nu=0.
\]

Now the distribution derivative of \(T^{\mu\nu}(x)\) multiplies the Fourier kernel by \(i(p-q)_\mu\). Precisely, integration by parts gives
\[
  \bigl(\partial_\mu T^{\mu\nu}\bigr)(h)
   =-T^{\mu\nu}(\partial_\mu h),
\]
and the kernel of \(T^{\mu\nu}(\partial_\mu h)\) is obtained from (2.4) by replacing \(\widetilde h(p-q)\) with \(-i(p-q)_\mu\widetilde h(p-q)\), which vanishes by (3.1). Therefore
\[
  \partial_\mu T^{\mu\nu}=0
\]
as an operator-valued distribution.

### 3.3 Poincaré covariance

For a proper orthochronous Lorentz transformation \(\Lambda\), the measure
\(d\mu_\lambda(p)\) is invariant and fixes \(\lambda=p^2\). From (2.1),
\[
  K_\lambda^{\mu\nu}(\Lambda p,\Lambda q)
  =\Lambda^\mu{}_\rho\Lambda^\nu{}_\sigma
    K_\lambda^{\rho\sigma}(p,q).
\tag{3.2}
\]
The mass measure \(d\nu(\lambda)\) is Lorentz scalar. Therefore the direct-integral family transforms as
\[
  U(\Lambda)^{-1}T^{\mu\nu}(x)U(\Lambda)
  =\Lambda^\mu{}_\rho\Lambda^\nu{}_\sigma
    T^{\rho\sigma}(\Lambda^{-1}x),
\tag{3.3}
\]
or equivalently \(T^{\mu\nu}\) is a covariantly transforming symmetric rank-two tensor distribution. Translation covariance follows because the Fourier kernel depends on \(p-q\) and because the one-particle representation is the direct integral of the positive-mass hyperboloid representations: translating \(h\) multiplies the kernel by \(e^{i(p-q)\cdot a}\), which agrees with the commutator action of the total momentum operator. The mass diagonal in (2.6) commutes with all Lorentz generators since \(\lambda\) is a Lorentz invariant.

### 3.4 Energy and momentum charges; positivity

Take \(h\) first independent of \(x^1\) with compact support in time, and then the spatial integral at fixed \(t=0\). The spatial integration produces
\[
  \int_{\mathbb R} dx\,e^{-i(p-q)x}=2\pi\,\delta(p-q).
\]
Using \(d\mu_\lambda(q)=dq/[(2\pi)2\omega_{\lambda,q}]\), we obtain on one-particle wavefunctions
\[
\begin{aligned}
  \bigl(B_\lambda^{00}(h_{\rm sp})\psi\bigr)(p)
  &=\int_{\mathbb R}d\mu_\lambda(q)\,2\pi\,\delta(p-q)\,
     K_\lambda^{00}(p,q)\,\psi(q)\\
  &=\frac{2\pi}{2\pi\,2\omega_{\lambda,p}}\,
    K_\lambda^{00}(p,p)\,\psi(p).
\end{aligned}
\]
From (2.1) with \(q=p\) and \(p\cdot p=\lambda\),
\[
  K_\lambda^{00}(p,p)
  =2(p^0)^2-(\lambda-\lambda)=2\omega_{\lambda,p}^2,
  \qquad
  K_\lambda^{01}(p,p)
  =p^0p^1+p^1p^0=2\omega_{\lambda,p}\,p .
\tag{3.4}
\]
Consequently
\[
\begin{aligned}
  \int dx\,T^{00}(t,x)
    &=\int_0^\infty d\nu(\lambda)\,
      \int_{\mathbb R}d\mu_\lambda(p)\,
      \omega_{\lambda,p}\,a_\lambda^*(p)a_\lambda(p)
      =d\Gamma(\omega_{\lambda,p}),\\
  \int dx\,T^{01}(t,x)
    &=\int_0^\infty d\nu(\lambda)\,
      \int_{\mathbb R}d\mu_\lambda(p)\,
      p\,a_\lambda^*(p)a_\lambda(p)
      =d\Gamma(p).
\end{aligned}
\tag{3.5}
\]
Thus the charges are independent of \(t\) (as also follows from conservation) and coincide with the Fock energy and momentum operators.

On the \(n\)-particle sector, if \(\Psi_n\in\mathcal K^{\otimes_s n}\),
\[
  \langle\Psi_n,d\Gamma(\omega)\Psi_n\rangle
  =\sum_{j=1}^n
    \int_{\lambda_1,\ldots,\lambda_n>0}
    \prod_{i=1}^n d\nu(\lambda_i)d\mu_{\lambda_i}(p_i)\,
    \Bigl(\sum_{j=1}^n\omega_{\lambda_j,p_j}\Bigr)
    |\Psi_n(\lambda_1,p_1;\ldots;\lambda_n,p_n)|^2 .
\tag{3.6}
\]
Every \(\omega_{\lambda,p}=\sqrt{(p^1)^2+\lambda}>0\) for \(\lambda>0\). Since \(d\nu\) has no atom at \(\lambda=0\) (it behaves as \(\lambda^s d\lambda\)), the integrand vanishes almost everywhere if and only if \(\Psi_n=0\) for \(n\ge1\). Summing over \(n\) proves
\[
  \langle\Psi,P^0\Psi\rangle\ge 0,
  \qquad
  \langle\Psi,P^0\Psi\rangle=0\iff \Psi\in\mathbb C\Omega .
\]
This proves (0.6).

### 3.5 Trace

Contracting (2.1) with \(\eta_{\mu\nu}\) in two dimensions,
\[
  \eta_{\mu\nu}K_\lambda^{\mu\nu}(p,q)
  =2p\cdot q-2(p\cdot q-\lambda)=2\lambda .
\tag{3.7}
\]
Thus the trace density has one-particle kernel \(2\lambda\), independent of momenta. This is also consistent with the canonical massive scalar identity \(T^\mu{}_\mu=2\lambda:\phi_\lambda^2:\) in \(d=2\) for the number-preserving sector.

### 3.6 Nonlocality and comparison with the spectral metric-variation kernel

The construction (2.6)--(2.7) is diagonal in the Källén--Lehmann mass variable: it acts as the direct integral of operators on \(\mathcal H_\lambda\) and has zero matrix elements between different mass shells. In contrast, a finite-order local Wick quadratic in the generalized free field \(\phi\) has, in the one-particle sector, a kernel that is a polynomial in \(p,q\) with no mass-diagonal delta distribution and is generally nonzero across \(\lambda\ne\lambda'\). Hence \(T^{\mu\nu}\) is genuinely nonlocal relative to \(\phi\); it is not a finite differential polynomial of \(\phi\). This is compatible with, and does not evade, the archived OPE/weight obstruction to a local weight-\((2,0)\) Virasoro field for \(0<s<1\).

It is also different from the archived spectral metric-variation kernel. In Euclidean momentum variables the archived null--null kernel is
\[
  \widehat T^{(s),\rm spec}_{\kappa\kappa}(p,q)
   =-(\kappa\cdot p)(\kappa\cdot q)\,
      L_s(p_E^2,q_E^2),
  \qquad
  L_s(a,b):=\frac{a^s-b^s}{a-b},
\tag{3.8}
\]
with \(L_s(a,a)=s a^{s-1}\). For \(0<s<1\), \(L_s(a,b)>0\) for all \(a,b>0\), so (3.8) has nonzero coupling between distinct mass shells. The present one-particle kernel (2.1) vanishes between distinct mass shells, and on a null vector \(\kappa\) it gives
\[
  K^{\mu\nu}_\lambda \kappa_\mu\kappa_\nu
   =2(\kappa\cdot p)(\kappa\cdot q)
\]
(no divided difference, no branch point, real and Hermitian for all \(0<s<1\)). Thus no scalar multiple or local improvement can identify the two tensors. The present construction bypasses the timelike-branch obstruction precisely because it is built directly from the Lorentzian Fock-space mass decomposition rather than by analytically continuing the Euclidean spectral-action variation. At \(s=1\), where \(d\nu\) becomes the single atom \(\delta_{\mu^2}\), the one-particle sector of (2.1) coincides with the number-preserving part of the standard free massive scalar stress tensor.

---

## 4. Optional full quadratic (pair-sector) completion

The canonical operator (2.7) annihilates the vacuum and preserves particle number. If one wants a full Hermitian quadratic field with a nonzero vacuum-to-two-particle matrix element, one may add a conserved pair sector as follows.

**Proposition 4.1.** Let \(\Sigma:=p+q\) and define
\[
  b(\lambda,\lambda')
   :=\frac{1}{(1+\lambda/\mu^2)(1+\lambda'/\mu^2)}>0,
\tag{4.1}
\]
\[
  C_{\lambda,\lambda'}^{\mu\nu}(p,q)
   :=\Bigl[\Sigma^2\eta^{\mu\nu}-\Sigma^\mu\Sigma^\nu\Bigr]\,
      b(\lambda,\lambda').
\tag{4.2}
\]
Then \(C^{\mu\nu}=C^{\nu\mu}\), is real, symmetric under
\((\lambda,p)\leftrightarrow(\lambda',q)\), Lorentz covariant, and obeys
\[
  \Sigma_\mu C^{\mu\nu}=0 .
\tag{4.3}
\]
Define the pair-creation operator
\[
  \Pi^{\mu\nu}(h)
   :=\frac12\int_0^\infty d\nu(\lambda)\int_0^\infty d\nu(\lambda')
    \int_{\mathbb R}d\mu_\lambda(p)
    \int_{\mathbb R}d\mu_{\lambda'}(q)\,
      \widetilde h(p+q)\,C_{\lambda,\lambda'}^{\mu\nu}(p,q)\,
      a_\lambda^*(p)a_{\lambda'}^*(q),
\tag{4.4}
\]
with the factor \(\tfrac12\) compensating the double integral over symmetric labels, and set
\[
  \mathcal T^{\mu\nu}(h)
   :=T^{\mu\nu}(h)+\Pi^{\mu\nu}(h)+\Pi^{\mu\nu}(h)^* .
\tag{4.5}
\]
Then \(\mathcal T^{\mu\nu}\) is a densely defined Hermitian symmetric conserved Poincaré-covariant quadratic operator-valued distribution, its integrated charges are still (3.5), and its energy remains nonnegative. For generic \(h\), \(\mathcal T^{\mu\nu}(h)\Omega\ne0\), so the vacuum-to-two-particle matrix element is nonzero.

**Proof.** Equation (4.3) is immediate:
\[
  \Sigma_\mu(\Sigma^2\eta^{\mu\nu}-\Sigma^\mu\Sigma^\nu)
   =\Sigma^2\Sigma^\nu-\Sigma^2\Sigma^\nu=0.
\]
The tensor is symmetric and Lorentz covariant by construction, and \(b\) is a Lorentz scalar. For \(h\in C_c^\infty\), the kernel is a symmetric two-particle vector because \(\widetilde h(\Sigma)\) is Schwartz and decays rapidly in the total energy
\(\Sigma^0=\omega_{\lambda,p}+\omega_{\lambda',q}\ge\sqrt\lambda+\sqrt{\lambda'}\); the spectral density satisfies \(\rho_{s,\mu}(\lambda)\sim
(\sin\pi s/\pi)\lambda^{-s}\) at infinity and \(\sim c\lambda^s\) at zero. Uniformly in the on-shell momenta,
\(1+|(\Sigma^0,\Sigma^1)|\ge c(1+|p|+|q|+\sqrt{\lambda}+\sqrt{\lambda'})\),
while \(|C|^{2}\le C_0(\Sigma^0)^4\); Schwartz decay of \(\widetilde h\), the bound \(b\le1\), and the integrability of \(\rho\) at zero and infinity make the two-particle norm finite. This defines the pair creation operator and its adjoint on the Fock domain. Conservation holds separately on the pair sector by (4.4). The integrated pair contribution to \(T^{0\nu}\) is zero: spatial integration imposes \(p+q=0\) for the spatial component, so \(\Sigma=(\Sigma^0,0)\) and
\[
  C^{00}=(\Sigma^0)^2-(\Sigma^0)^2=0,\qquad
  C^{01}=0 .
\]
Hence (3.5) is unchanged and positivity of \(P^0\) is unaffected. ∎

One should regard the choice of \(b\) in (4.1) as a convenient explicit decaying mass weight, not as a canonical part of the stress tensor; stress tensors are anyhow defined modulo conserved improvements. The canonical, cutoff-free object is the number-preserving tensor \(T^{\mu\nu}\) of Theorem 1.

---

## 5. What is proved, imported, and not claimed

**New in this report.**
1. The existence and explicit construction (2.1)--(2.7) of a Hermitian, symmetric, conserved, Poincaré-covariant KL-diagonal stress density for the OS-reconstructed spectral fractional generalized free field for all \(0<s<1\).
2. The exact kernel identities: symmetry, transversality (3.1), trace (3.7), and charge normalization (3.4)--(3.5).
3. The positive-energy theorem (3.6), including uniqueness of the vacuum as the zero-energy state.
4. The distinction from the archived spectral metric-variation kernel (3.8) and the optional full pair-sector completion (Proposition 4.1).

**Imported and not re-proved.**
- Existence and positivity of the OS generalized free field and the exact Källén--Lehmann density (0.1): archived Volume I, member `m1`.
- The absence of a local weight-\((2,0)\) stress tensor/Virasoro field for \(0<s<1\): archived Volume I, member `m4`.
- The spectral metric-variation null--null kernel (3.8), its divided difference, and the no-go for its real/Hermitian timelike continuation: archived Volume III member `m8` and Volume IV member `m8`.
- Standard Fock-space second quantization, direct integrals, and the invariant measure on a mass hyperboloid.

**Not claimed.**
- The stress distribution \(T^{\mu\nu}\) is nonlocal in the generalized free field \(\phi\); it is not a finite-order local differential polynomial and does not produce a local Virasoro algebra.
- We do not claim it is the metric variation of the spectral fractional action; it is an alternative nonlocal stress tensor adapted to the OS Fock-space decomposition.
- We do not prove a pointwise local quantum null-energy inequality or an averaged QNEI along null lines; the proved positivity is the integrated energy (Hamiltonian) positivity (0.6).
- The construction is stated in \(1+1\) dimensions for the same mass measure and kinematic regime of the archived worldsheet analysis. Higher-dimensional analogues are not treated here.
- No literature-priority claim is made.

---

## 6. Deterministic verification

`verify.py` uses `sympy` for exact tensor identities and `mpmath` at fixed precision for numerical checks. It verifies:

1. Positivity and small/large-\(\lambda\) asymptotics of the archived density \(\rho_{s,\mu}(\lambda)\) for rational test orders \(s\).
2. Exact symmetry, on-shell transversality \((p-q)_\mu K_\lambda^{\mu\nu}=0\), trace \(2\lambda\), null contraction, and diagonal charge identities \(K^{00}=2\omega^2\), \(K^{01}=2\omega p\).
3. Numerical on-shell and Lorentz-boost covariance checks of \(K_\lambda^{\mu\nu}\).
4. The spatial-integration factors \(K^{00}(p,p)/(2\omega)=\omega\), \(K^{01}(p,p)/(2\omega)=p\), and strict positivity of \(\omega_{\lambda,p}\).
5. The structural mismatch with the spectral divided difference \(L_s(a,b)\) for \(a\ne b\).
6. Exact conservation and vanishing integrated charges of the optional pair tensor \(C^{\mu\nu}\) in Proposition 4.1.

The saved output ends in `ALL CHECKS PASSED`.
