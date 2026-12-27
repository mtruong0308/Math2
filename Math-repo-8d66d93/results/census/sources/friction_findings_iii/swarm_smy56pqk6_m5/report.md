# Minimal and finite-dimensional lossless KYP/Herglotz realizations for positive-real friction kernels

**Swarm:** `smy56pqk6`, member `m5`, direction `d8`.  
**Prior input:** accepted report `smy54hzfw/m1` (discrete KYP storage and Herglotz realizations) and Part VIII of `results/friction_findings.tex`.  
**Scope.** One narrow theorem completing the *lossless* half of the archived "complete storage classification" open item: we classify all real linear lossless discrete KYP realizations of a real positive-real convolution kernel \(a=(a_n)_{n\ge0}\). Every such realization contains a canonical minimal Herglotz--Hardy model; the minimal state dimension is \(\dim_{\mathbb C}H^2(\mu)\), where \(\mu\) is the Herglotz measure of \(a\). This dimension equals the number \(N\) of atoms of \(\mu\) when \(\mu\) is finitely atomic, and equals \(\aleph_0\) otherwise. Hence \(a\) admits a finite-dimensional *lossless* linear KYP realization if and only if \(\mu\) is a finite sum of point masses, equivalently
\[
a_0=\sum_{j=1}^N m_j,\qquad a_n=2\sum_{j=1}^N m_j\cos(n\theta_j)\quad(n\ge1),
\]
with \(m_j>0\), distinct \(\theta_j\in[-\pi,\pi)\) and \(\mu=\sum_jm_j\delta_{\theta_j}\) symmetric. Explicit coordinates of the minimal finite-dimensional realizations are given, together with sharp contrasts: the finite-support positive-real kernel \(a=(6,8,2,0,\dots)\) of `smy54hzfw/m1` has a \(2\)-dimensional dissipative realization but no finite-dimensional lossless realization (minimal lossless dimension \(\aleph_0\)); the same holds for the fractional damper \(h^{(\beta)}\) and the zero-arc kernel \(a^*\) of `smy54hzfw/m1`.

No literature-priority claim is made. All numerical and symbolic checks are in `verify.py`; its output is in `verify_output.txt` and ends in `ALL CHECKS PASSED`.

---

## 0. What is classical, archived, and new

**Classical tools (not claimed as new).**
- Herglotz representation of analytic functions with nonnegative real part on the unit disc; uniqueness and symmetry of the representing measure for real coefficients.
- Elementary Hilbert-space facts: Riesz representation, isometry on a closed subspace, complexification of a real Hilbert space, countable dimension of a separable infinite-dimensional complex Hilbert space, Vandermonde interpolation.
- The elementary Parseval/Fourier computation for the examples.

**Archived / accepted inputs (not re-proved).**
- Theorem 2.1 of the archived Part VIII in `results/friction_findings.tex` and Theorem 1 of `smy54hzfw/m1`: for every real positive-real sequence \(a\), with Herglotz measure \(\mu\),
  \[
  a_0=\mu(\mathbb T),\qquad a_n=2\int_{\mathbb T}e^{-in\theta}\,d\mu(\theta)\quad(n\ge1),
  \]
  and the lossless storage on \(H_\mu^{\mathbb R}\) is given by \(x_n(\theta)=\sum_{j=0}^n e^{-i(n-j)\theta}w_j\).
- `smy54hzfw/m1`, Theorem 2 (causal \(\ell^2\) realization under Szegő's condition), Theorem 3 and Proposition 4.1 (the zero-arc kernel \(a^*\) has no scalar \(H^2\) spectral factor), and the finite-support example \(a=(6,8,2,0,\dots)\) with its two-dimensional dissipative realization of §5.3.
- The explicit fractional-damper symbol \(\rho_\beta(\theta)=[2\sin(\theta/2)]^{-\beta}\cos\!\big(\beta(\frac\pi2-\frac\theta2)\big)>0\) \((0<\theta<\pi)\) from `smy54hzfw/m1` (and the archived Part VIII).

The archived Part VIII open item 3 is titled **complete storage classification**: its text leaves open a general constructive internal storage for arbitrary positive-real kernels. Theorem 1 of `smy54hzfw/m1` settles the existence part. The **classification of all lossless realizations** (uniqueness/minimality, minimal state dimension, and the finite-dimensional criterion) is not addressed there and is settled here.

**New material proved here.**
1. **Theorem A (rigidity/minimality of lossless Herglotz--KYP realizations).** Any real linear lossless KYP realization of a positive-real sequence \(a\) has reachable subspace unitarily equivalent to the Hardy-space model \(H^2(\mu)\); in particular its dimension is at least \(\dim_{\mathbb C}H^2(\mu)\), with equality exactly for minimal realizations, which are unique up to unitary equivalence.
2. **Theorem B (dimension formula and finite-dimensional criterion).** \(\dim_{\mathbb C}H^2(\mu)\) equals the number of atoms of \(\mu\) if that number is finite, and \(\aleph_0\) otherwise; consequently finite-dimensional linear lossless KYP realizations exist exactly for finitely atomic Herglotz measures, with explicit cosine-sum criterion and minimal dimension \(N\).
3. **Proposition C (explicit finite-atomic real model)** and exact one-, two-, three-atom examples.
4. **Corollaries and examples (§4).** The fractional damper and the zero-arc kernel \(a^*\) have every lossless realization infinite-dimensional (§4.2). **Corollary D** states that any nonzero finite-support positive-real kernel has no finite-dimensional lossless realization; Examples E1 and E2 (\(a=(6,8,2,0,\dots)\) and the impulse kernel) are explicit contrasts with finite-dimensional dissipative realizations. §4.4 observes that the space \(H_\mu^{\mathbb R}\) used in `smy54hzfw/m1` is not minimal: for Lebesgue measure it strictly contains the reachable subspace.

---

## 1. Setting, notation and definitions

Let \(\mathbb T=\mathbb R/2\pi\mathbb Z\), identified with \([-\pi,\pi)\). For a real sequence \(a=(a_n)_{n\ge0}\) put \(A(z)=\sum_{n\ge0}a_nz^n\) when the series converges. We call \(a\) **positive-real** if \(A\) is analytic in the open unit disc \(\mathbb D=\{z:|z|<1\}\) and \(\Re A(z)\ge0\) for all \(z\in\mathbb D\) (as in `smy54hzfw/m1`, §1).

By the Herglotz representation theorem (classical; recalled in `smy54hzfw/m1`, Theorem 1), every real positive-real sequence \(a\) has a unique finite positive Borel measure \(\mu\) on \(\mathbb T\), symmetric under \(\theta\mapsto-\theta\), such that
\[
a_0=\mu(\mathbb T),\qquad a_n=2\int_{\mathbb T}e^{-in\theta}\,d\mu(\theta)\quad(n\ge1),\qquad
A(z)=\int_{\mathbb T}\frac{1+ze^{-i\theta}}{1-ze^{-i\theta}}\,d\mu(\theta).
\tag{1.1}
\]
We call \(\mu\) the **Herglotz measure** of \(a\). Put
\[
h_n:=\int_{\mathbb T}e^{-in\theta}\,d\mu(\theta)\quad(n\ge0),
\tag{1.2}
\]
so that \(h_0=a_0\), \(h_n=a_n/2\) for \(n\ge1\), and \(h_n\in\mathbb R\), \(h_{-n}=h_n\) by symmetry of \(\mu\).

Let \(L^2(\mu;\mathbb C)\) have its usual complex inner product \(\langle f,g\rangle=\int f\bar g\,d\mu\). Define the closed complex subspace
\[
H^2(\mu):=\overline{\operatorname{span}_{\mathbb C}\{e^{-in\theta}:n=0,1,2,\dots\}}^{\,L^2(\mu)}.
\tag{1.3}
\]
Let \(\mathcal H_\mu^{\mathbb R}=\{x\in L^2(\mu;\mathbb C):x(-\theta)=\overline{x(\theta)}\ \mu\text{-a.e.}\}\) be the real Hilbert space of `smy54hzfw/m1` with inner product \(\langle x,y\rangle_{\mathbb R}=\Re\int x\bar y\,d\mu\), and define the closed real subspace
\[
M_\mu:=\overline{\operatorname{span}_{\mathbb R}\{e^{-in\theta}:n=0,1,2,\dots\}}^{\,\mathcal H_\mu^{\mathbb R}}\subset \mathcal H_\mu^{\mathbb R}.
\tag{1.4}
\]
The complexification of \(M_\mu\) is \(H^2(\mu)\); hence \(\dim_{\mathbb R}M_\mu=\dim_{\mathbb C}H^2(\mu)\) as cardinal numbers.

**Definition 1.1 (real linear lossless KYP realization).** Let \(a=(a_n)_{n\ge0}\) be a real sequence. A quadruple \((H,S,b,c,d)\), where \(H\) is a real Hilbert space, \(S\in\mathcal L(H)\) is bounded linear, \(b,c\in H\), \(d\in\mathbb R\), is a **real linear lossless KYP realization of \(a\)** if for every \(N\ge0\) and every input \(w=(w_0,\dots,w_N)\in\mathbb R^{N+1}\), the recursion
\[
x_{-1}=0,\qquad x_n=Sx_{n-1}+bw_n,\qquad
f_n=dw_n+\langle c,x_{n-1}\rangle\quad(0\le n\le N)
\tag{1.5}
\]
(where \(x_{-1}=0\) makes the second term vanish at \(n=0\)) satisfies
\[
f_n=(a*w)_n:=\sum_{j=0}^n a_{n-j}w_j\quad\text{and}\quad
w_nf_n=\|x_n\|^2-\|x_{n-1}\|^2\quad(0\le n\le N),
\tag{1.6}
\]
with \(\|x_{-1}\|=0\). The **reachable subspace** of the realization is
\[
R:=\overline{\operatorname{span}\{S^kb:k\ge0\}}\subset H.
\tag{1.7}
\]
The realization is **minimal** if \(R=H\). We write \(E_n:=\|x_n\|^2\ge0\).

**Remark 1.2.** In (1.5)--(1.6) the output is required to be linear in the input and state, and the storage to be the squared Hilbert norm; no dissipation term is allowed in (1.6). This is the lossless case of the KYP storage identity of `smy54hzfw/m1`, §1. Realizations with \(w_nf_n=E_n-E_{n-1}+d_n\), \(d_n\ge0\), are called dissipative there and are not classified here. Restricting to \(E_n=\|x_n\|^2\) loses no generality for a positive semidefinite quadratic storage \(E_n=\langle Qx_n,x_n\rangle\): quotienting by \(\ker Q\) and completing in the seminorm \(\langle Q\cdot,\cdot\rangle^{1/2}\) produces a Hilbert space on which (1.6) is again the squared-norm identity, with the same reachable-moment argument below. Constants are explicit throughout: for example \(\|c\|\le 2\sqrt{a_0}\) in the canonical model (Theorem A(d)).

---

## 2. Theorem A: rigidity and minimality of lossless Herglotz--KYP realizations

**Theorem A.** Let \(a=(a_n)_{n\ge0}\) be a real positive-real sequence with Herglotz measure \(\mu\) and moments \(h_n\) as in (1.1)--(1.2). Let \((H,S,b,c,d)\) be a real linear lossless KYP realization of \(a\), with reachable subspace \(R\) as in (1.7). Then:

**(a)** \(d=a_0=\|b\|^2\); \(S|_R\) is an isometry; \(\langle c,x\rangle=2\langle Sx,b\rangle\) for every \(x\in R\); and
\[
a_0=\|b\|^2,\qquad a_n=2\langle S^n b,b\rangle\quad(n\ge1).
\tag{2.1}
\]

**(b)** The assignment \(S^kb\mapsto e^{-ik\theta}\) extends uniquely to a complex-linear unitary operator from the complexification \(R_{\mathbb C}\) onto \(H^2(\mu)\), intertwining \(S\) with multiplication by \(e^{-i\theta}\):
\[
\Phi(Sx)=e^{-i\theta}\Phi(x)\qquad(x\in R_{\mathbb C}).
\tag{2.2}
\]
Moreover \(\Phi(b)=1\). Consequently
\[
\dim_{\mathbb R}H\ge\dim_{\mathbb R}R=\dim_{\mathbb C}H^2(\mu).
\tag{2.3}
\]

**(c)** If the realization is minimal (\(R=H\)), it is unitarily equivalent to the canonical model of part (d). More precisely, if \((H_i,S_i,b_i,c_i,d_i)\), \(i=1,2\), are two minimal realizations of the same \(a\), there is a real unitary \(U:H_1\to H_2\) with
\[
US_1=S_2U,\qquad Ub_1=b_2,\qquad Uc_1=c_2.
\tag{2.4}
\]

**(d)** Conversely, the **canonical minimal model**
\[
H=M_\mu,\qquad S_\mu x=e^{-i\theta}x,\qquad b_\mu=\mathbf 1,\qquad
c_\mu:=2S_\mu^*\mathbf 1,\qquad d_\mu=a_0
\tag{2.5}
\]
is a real linear lossless KYP realization of \(a\), is minimal, and satisfies
\[
\|c_\mu\|\le 2\sqrt{a_0}.
\tag{2.6}
\]
Equivalently, on \(M_\mu\) the output functional is \(\langle c_\mu,x\rangle=2\Re\int_{\mathbb T}e^{-i\theta}x\,d\mu(\theta)\).

**(e)** Let \(N_\mu\in\mathbb N\cup\{\infty\}\) be the number of atoms of \(\mu\), i.e. the number of points \(\theta\in[-\pi,\pi)\) with \(\mu(\{\theta\})>0\). Then
\[
\dim_{\mathbb C}H^2(\mu)=
\begin{cases}
N_\mu,& N_\mu<\infty,\\[2mm]
\aleph_0,& N_\mu=\infty.
\end{cases}
\tag{2.7}
\]
In particular, if \(\mu\) has infinitely many atoms or a non-atomic part, every real linear lossless KYP realization of \(a\) has infinite-dimensional reachable subspace and hence \(\dim_{\mathbb R}H\ge\aleph_0\).

### Proof of Theorem A

**Step 1: consequences of the lossless identity.** Fix \(N\ge0\) and a reachable state \(x\in\operatorname{span}\{S^kb:0\le k\le N-1\}\) together with an arbitrary \(w\in\mathbb R\). Such an \(x\) can be produced as \(x_{N-1}\) by a suitable input on steps \(0,\dots,N-1\) (because \(x_{N-1}=\sum_{j=0}^{N-1}w_jS^{N-1-j}b\)), and then \(w_N=w\). For \(n=N\), (1.5)--(1.6) give
\[
w\bigl(dw+\langle c,x\rangle\bigr)
=\|Sx+bw\|^2-\|x\|^2
=\bigl(\|Sx\|^2-\|x\|^2\bigr)+2w\langle Sx,b\rangle+w^2\|b\|^2.
\]
This holds for all \(w\in\mathbb R\) and all \(x\) in the dense union \(\bigcup_N\operatorname{span}\{S^kb:k<N\}\subset R\). Comparing the coefficients of \(w^2\), \(w\), and \(w^0\) yields, first for each such \(x\) and then by continuity on \(R\),
\[
d=\|b\|^2,\qquad \|Sx\|=\|x\|\quad(x\in R),\qquad \langle c,x\rangle=2\langle Sx,b\rangle\quad(x\in R).
\tag{2.8}
\]
In particular \(S|_R\) is an isometry and \(S(R)\subset R\) (since \(S(S^kb)=S^{k+1}b\in R\)).

For the impulse \(w_0=1\), \(w_n=0\) \((n\ge1)\), the recursion gives \(x_n=S^nb\), hence by (1.6) and (2.8)
\[
a_0=f_0=d=\|b\|^2,\qquad
a_n=f_n=\langle c,S^{n-1}b\rangle=2\langle S^nb,b\rangle\quad(n\ge1).
\tag{2.9}
\]
This proves (2.1).

**Step 2: identification of the moments.** Put \(h^{(R)}_n:=\langle S^nb,b\rangle\) for \(n\ge0\). Since \(S|_R\) is an isometry, \(S^kb\) and \(S^lb\) satisfy
\[
\langle S^kb,S^lb\rangle=h^{(R)}_{|k-l|}\qquad(k,l\ge0)
\tag{2.10}
\]
(indeed for \(l\ge k\), \(S^k\) is isometric and \(\langle S^kb,S^lb\rangle=\langle b,S^{l-k}b\rangle=h^{(R)}_{l-k}\), and the case \(k\ge l\) is symmetric). By (2.9), \(h^{(R)}_0=\|b\|^2=a_0=\mu(\mathbb T)=h_0\), while for \(n\ge1\),
\[
h^{(R)}_n=\tfrac12a_n=\int_{\mathbb T}e^{-in\theta}\,d\mu(\theta)=h_n,
\tag{2.11}
\]
by (1.1)--(1.2). Thus \(h^{(R)}_n=h_n\) for all \(n\ge0\), and (2.10) reads
\[
\langle S^kb,S^lb\rangle=h_{|k-l|}=\int_{\mathbb T}e^{-i(k-l)\theta}\,d\mu(\theta),\qquad k,l\ge0.
\tag{2.12}
\]

**Step 3: the isometry \(\Phi\).** On the algebraic complex span of \(\{S^kb:k\ge0\}\) in the complexification \(R_{\mathbb C}\), define
\[
\Phi_0\Bigl(\sum_k c_kS^kb\Bigr):=\sum_k c_ke^{-ik\theta}\in H^2(\mu),\qquad c_k\in\mathbb C.
\]
If \(\sum_kc_kS^kb=0\), then taking inner products with \(S^lb\) and using (2.12) shows that \(\sum_kc_ke^{-ik\theta}\) is orthogonal in \(L^2(\mu)\) to every \(e^{-il\theta}\) \((l\ge0)\); since these functions span a dense subspace of \(H^2(\mu)\) and the function itself belongs to \(H^2(\mu)\), it is \(0\). Thus \(\Phi_0\) is well-defined. Moreover, using (2.12) and the symmetry \(h_{-m}=h_m\),
\[
\Bigl\|\sum_k c_kS^kb\Bigr\|^2
=\sum_{k,l}c_k\bar c_l\,h_{|k-l|}
=\sum_{k,l}c_k\bar c_l\int_{\mathbb T}e^{-i(k-l)\theta}\,d\mu(\theta)
=\Bigl\|\sum_kc_ke^{-ik\theta}\Bigr\|_{L^2(\mu)}^2.
\tag{2.13}
\]
Hence \(\Phi_0\) extends by continuity and complex linearity to an isometry \(\Phi:R_{\mathbb C}\to L^2(\mu)\). Its range is closed (the domain \(R_{\mathbb C}\) is complete), is contained in \(H^2(\mu)\) (each finite sum belongs to \(H^2(\mu)\)), and contains every \(e^{-ik\theta}\); therefore its range contains the closed span of these functions and equals \(H^2(\mu)\). So \(\Phi\) is unitary onto \(H^2(\mu)\). It intertwines \(S\) with multiplication by \(e^{-i\theta}\) on the spanning vectors \(S^kb\), and hence on all of \(R_{\mathbb C}\):
\(\Phi(S(S^kb))=\Phi(S^{k+1}b)=e^{-i(k+1)\theta}=e^{-i\theta}\Phi(S^kb)\). Also \(\Phi(b)=1\). This proves (2.2) and (2.3): \(\dim_{\mathbb R}R=\dim_{\mathbb R}R_{\mathbb C}=\dim_{\mathbb C}H^2(\mu)\).

**Step 4: uniqueness.** Suppose both realizations are minimal. Restrict \(\Phi_i:R_i\to H^2(\mu)\) \((i=1,2)\) to real subspaces; each is a real unitary onto \(M_\mu\). Then \(U:=\Phi_2^{-1}\Phi_1:H_1\to H_2\) is real unitary and satisfies \(US_1=S_2U\) by (2.2), \(Ub_1=b_2\) because \(\Phi_i(b_i)=1\), and \(Uc_1=c_2\) because \(c_i\) is determined on \(H_i=R_i\) by \(\langle c_i,x\rangle=2\langle S_ix,b_i\rangle\) from (2.8). This is (2.4).

**Step 5: the canonical model.** The constant function \(\mathbf 1\) belongs to \(M_\mu\), with \(\|\mathbf 1\|^2=\mu(\mathbb T)=a_0\). The operator \(S_\mu x=e^{-i\theta}x\) maps \(M_\mu\) into \(M_\mu\) because it maps \(e^{-ik\theta}\) to \(e^{-i(k+1)\theta}\), and \(|e^{-i\theta}|=1\) gives \(\|S_\mu x\|=\|x\|\): \(S_\mu\) is an isometry. Define the real-linear functional
\[
L(x):=2\Re\int_{\mathbb T}e^{-i\theta}x(\theta)\,d\mu(\theta),\qquad x\in M_\mu.
\]
By Cauchy--Schwarz, \(|L(x)|\le 2\mu(\mathbb T)^{1/2}\|x\|=2\sqrt{a_0}\,\|x\|\). By Riesz representation on the real Hilbert space \(M_\mu\) there is a unique \(c_\mu\in M_\mu\) with \(L(x)=\langle c_\mu,x\rangle\), satisfying \(\|c_\mu\|\le2\sqrt{a_0}\). Since \(\langle S_\mu x,\mathbf 1\rangle_{\mathbb R}=\Re\int e^{-i\theta}x\,d\mu\), we have \(c_\mu=2S_\mu^*\mathbf 1\), and (2.5) is a real linear KYP system.

For an impulse \(w_0=1\), \(w_{n>0}=0\), we get \(x_n=S_\mu^n\mathbf 1=e^{-in\theta}\) and
\[
f_0=a_0,\qquad f_n=L(e^{-i(n-1)\theta})=2\Re\int_{\mathbb T}e^{-in\theta}\,d\mu=a_n\quad(n\ge1).
\]
Hence \(f=a*w\) on impulses, and by linearity and shift invariance of (1.5) it holds for every finite input. Finally, for every \(n\),
\[
\|x_n\|^2-\|x_{n-1}\|^2
=\|S_\mu x_{n-1}\|^2-\|x_{n-1}\|^2+2w_n\langle S_\mu x_{n-1},\mathbf 1\rangle+w_n^2\|\mathbf 1\|^2
=0+w_nL(x_{n-1})+a_0w_n^2
=w_nf_n.
\]
Thus (2.5) is lossless. Its reachable subspace is, by definition of \(M_\mu\), all of \(M_\mu\); it is minimal. This proves (d), and (c) follows from Step 4.

**Step 6: dimension formula.** If \(\mu=\sum_{j=1}^N m_j\delta_{\theta_j}\) with \(N<\infty\) distinct \(\theta_j\in[-\pi,\pi)\) and \(m_j>0\), then \(H^2(\mu)\) is the space of restrictions to the \(N\)-point set \(\{e^{-i\theta_j}\}\) of functions \(p(e^{-i\theta})\), \(p\) polynomial. Given arbitrary values \(y_j\in\mathbb C\), Vandermonde interpolation provides a polynomial \(p\) with \(p(e^{-i\theta_j})=y_j\); hence evaluation identifies \(H^2(\mu)\cong\mathbb C^N\) and \(\dim_{\mathbb C}H^2(\mu)=N\). (The symmetry of \(\mu\) implies that atoms at \(-\theta\) have the same weight as those at \(\theta\), which is consistent with the real form.)

If \(\mu\) is not finitely atomic, its support is infinite. If \(\sum_{k=0}^Kc_ke^{-ik\theta}=0\) \(\mu\)-a.e., the continuous trigonometric polynomial vanishes on the support of \(\mu\) (a point of the support has every neighborhood of positive measure), hence has infinitely many zeros on \(\mathbb T\), so \(p(z)=\sum c_kz^k\equiv0\). Thus \(\{e^{-ik\theta}:k\ge0\}\) is a countably infinite linearly independent set in \(H^2(\mu)\), and \(L^2(\mu)\) is separable; hence \(\dim_{\mathbb C}H^2(\mu)=\aleph_0\). This proves (2.7) and completes the proof of Theorem A. \(\square\)

---

## 3. Finite-dimensional lossless realizability

**Theorem B (finite-dimensional criterion).** For a real positive-real sequence \(a=(a_n)_{n\ge0}\) with Herglotz measure \(\mu\), the following are equivalent:

1. \(a\) admits a finite-dimensional real linear lossless KYP realization in the sense of Definition 1.1.
2. \(\mu\) is finitely atomic: there exist \(N\ge1\), distinct \(\theta_1,\dots,\theta_N\in[-\pi,\pi)\) and \(m_1,\dots,m_N>0\) such that \(\mu=\sum_{j=1}^Nm_j\delta_{\theta_j}\) (and symmetry forces \(m_j=m_{j'}\) whenever \(\theta_j\equiv-\theta_{j'}\pmod{2\pi}\)).
3. There exist \(N\ge1\), positive weights \(m_j\) and distinct \(\theta_j\in[-\pi,\pi)\) with the symmetry above such that
   \[
   a_0=\sum_{j=1}^Nm_j,\qquad
   a_n=2\sum_{j=1}^Nm_j\cos(n\theta_j)\quad(n\ge1).
   \tag{3.1}
   \]
4. There exist \(N\ge1\), \(m_j>0\), distinct \(\theta_j\in[-\pi,\pi)\) with the same symmetry such that
   \[
   A(z)=\sum_{j=1}^N m_j\,\frac{1+ze^{-i\theta_j}}{1-ze^{-i\theta_j}},
   \qquad |z|<1.
   \tag{3.2}
   \]
   (The zero sequence \(a\equiv0\) corresponds to \(N=0\), \(\mu=0\), dimension \(0\).)

When these conditions hold, every real linear lossless KYP realization has \(\dim_{\mathbb R}H\ge N\), and the minimal dimension is exactly \(N\). Equality holds if and only if the realization is minimal, in which case it is unitarily equivalent (via (2.4)) to the explicit \(N\)-dimensional model of Proposition C below.

**Proof.** (1)\(\Rightarrow\)(2): If \(\dim H<\infty\), then by (2.3) \(\dim_{\mathbb C}H^2(\mu)<\infty\); by the dimension formula (2.7), \(\mu\) has finitely many atoms. (2)\(\Rightarrow\)(3): evaluating (1.1) on \(\mu=\sum m_j\delta_{\theta_j}\), using symmetry so that \(a_n\in\mathbb R\), gives (3.1). (3)\(\Rightarrow\)(4): summing the geometric series,
\[
\sum_{n\ge0}a_nz^n
=\sum_jm_j\Bigl(1+2\sum_{n\ge1}\cos(n\theta_j)z^n\Bigr)
=\sum_jm_j\frac{1+ze^{-i\theta_j}}{1-ze^{-i\theta_j}},
\]
valid for \(|z|<1\). (4)\(\Rightarrow\)(3) is the same identity, and (3)\(\Rightarrow\)(2) by uniqueness of the Herglotz measure (or direct evaluation of \(\mu=\sum m_j\delta_{\theta_j}\)). (2) implies existence of a finite-dimensional lossless realization by the canonical model of Theorem A(d), since \(M_\mu\) then has real dimension \(N\) by (2.7); and the lower bound \(\dim_{\mathbb R}H\ge N\), with equality iff minimal, follows from (2.3) and (2.7). \(\square\)

### Proposition C (explicit coordinates of the finite-atomic minimal model)

Assume \(\mu=\sum_{\theta\in\Theta}m_\theta\delta_\theta\), where \(\Theta\subset[-\pi,\pi)\) is a finite symmetric set of \(N\) distinct angles and \(m_\theta>0\), \(m_{-\theta}=m_\theta\). Split \(\Theta\) into the self-conjugate atoms \(\Theta_0=\Theta\cap\{0,-\pi\}\) (the point \(-\pi\in[-\pi,\pi)\) represents the angle \(\pi\) on \(\mathbb T\)) and conjugate pairs \(\{\theta,-\theta\}\) with \(\theta\in(0,\pi)\). Define the real vector space
\[
\mathcal E_\Theta:=\mathbb R^{|\Theta_0|}\oplus\bigoplus_{\{\pm\theta\}\subset\Theta\setminus\Theta_0}\mathbb C,
\qquad
\text{with }
\langle x,y\rangle_{W}:=
\sum_{\theta\in\Theta_0}m_\theta x_\theta y_\theta
+\sum_{\{\pm\theta\}}2m_\theta\Re(u_\theta\overline{v_\theta}).
\tag{3.3}
\]
Its real dimension is \(|\Theta_0|+2|\{\pm\theta\}|=N\). Put \(b=(\mathbf 1_\theta,1)\) (the constant function \(1\)) and let \(S\) act by multiplication by \(e^{-i\theta}\):
\[
(Sx)_0=x_0,\qquad (Sx)_{-\pi}=-x_{-\pi},\qquad (Su)_\theta=e^{-i\theta}u_\theta\quad(\text{on a pair }\{\pm\theta\}).
\tag{3.4}
\]
Then \(S\) is \(\langle\cdot,\cdot\rangle_W\)-orthogonal, \(\|b\|_W^2=\sum_{\theta\in\Theta}m_\theta=a_0\),
\[
a_n=2\langle S^nb,b\rangle_W=2\sum_{\theta\in\Theta}m_\theta\cos(n\theta)\quad(n\ge1),
\tag{3.5}
\]
and
\[
\bigl(\mathcal E_\Theta,\;S,\;b,\;c\bigr),\qquad
\langle c,x\rangle_W=2\Re\sum_{\theta\in\Theta}m_\theta e^{-i\theta}x_\theta,
\qquad d=a_0,
\tag{3.6}
\]
is a minimal \(N\)-dimensional real linear lossless KYP realization of \(a\). In coordinates, \(c\) has scalar entries \(2\) at \(\theta=0\) and \(-2\) at \(\theta=-\pi\) (the angle \(\pi\) on \(\mathbb T\)), and complex entry \(2e^{i\theta}\) on a conjugate pair \(\{\pm\theta\}\).

**Proof.** The weighted inner product (3.3) is positive definite and makes \(S\) orthogonal because multiplication by \(e^{-i\theta}\) has modulus \(1\) on self-atoms and on each pair, where it is a rotation. The recurrence \(x_n=Sx_{n-1}+bw_n\) with \(x_{-1}=0\) gives (1.5). Since \(S\) is orthogonal, the same expansion as in Step 5 of Theorem A gives the lossless identity \(w_nf_n=\|x_n\|_W^2-\|x_{n-1}\|_W^2\). The impulse response is \(x_n=S^nb=e^{-in\theta}\) evaluated at the atoms, and
\[
2\langle S^nb,b\rangle_W=2\sum_{\theta\in\Theta}m_\theta\Re(e^{-in\theta})=2\sum_{\theta\in\Theta}m_\theta\cos(n\theta)=a_n,
\]
for \(n\ge1\), while \(\|b\|_W^2=\sum_\theta m_\theta=a_0\). Thus \(f=a*w\). Minimality follows because the \(N\) vectors \(b,Sb,\dots,S^{N-1}b\) are linearly independent in \(\mathcal E_\Theta\) (their images under evaluation at the \(N\) distinct atoms \(e^{-i\theta}\) form a Vandermonde matrix), or directly from Theorem A. \(\square\)

---

## 4. Examples, counterexamples, and contrasts

### 4.1 One-, two- and three-atom exact realizations

**(i) \(N=1\), \(\mu=\delta_0\).** Then \(a_0=1\), \(a_n=2\) \((n\ge1)\), so \(a=(1,2,2,2,\dots)\) and \(A(z)=(1+z)/(1-z)\). By Theorem B \(a\) has a \(1\)-dimensional lossless realization: \(H=\mathbb R\), \(S=1\), \(b=1\), \(c=2\), \(d=1\); that is,
\[
x_n=x_{n-1}+w_n,\qquad f_n=w_n+2x_{n-1},\qquad E_n=x_n^2,
\]
and \(w_nf_n=x_n^2-x_{n-1}^2\) identically. (Similarly \(\mu=\delta_\pi\) gives \(a=(1,-2,2,-2,\dots)\) with \(S=-1\), \(c=-2\).)

**(ii) \(N=2\), \(\mu=\frac12\delta_0+\frac12\delta_\pi\).** Then \(a_0=1\) and \(a_n=2\cdot\frac12(1+(-1)^n)=1+(-1)^n\), so \(a=(1,0,2,0,2,0,\dots)\) and \(A(z)=(1+z^2)/(1-z^2)\). On \(H=\mathbb R^2\) with inner product \(\langle x,y\rangle_W=\frac12(x_0y_0+x_\pi y_\pi)\), take \(b=(1,1)\), \(S=\operatorname{diag}(1,-1)\), \(c=(2,2)\). Then \(a_n=2\langle S^nb,b\rangle_W\) for \(n\ge1\), and
\[
f_n=w_n+x_{0,n-1}+x_{\pi,n-1},\qquad E_n=\tfrac12(x_{0,n}^2+x_{\pi,n}^2).
\]
This is a minimal \(2\)-dimensional lossless realization.

**(iii) \(N=2\), \(\mu=\frac12\delta_{\pi/2}+\frac12\delta_{-\pi/2}\).** Then \(a_0=1\), \(a_n=2\cos(n\pi/2)\), so \(a=(1,0,-2,0,2,0,-2,\dots)\) and \(A(z)=(1-z^2)/(1+z^2)\). On \(H=\mathbb C\cong\mathbb R^2\) with the real inner product \(\langle u,v\rangle=\Re(u\bar v)\), take \(b=1\), \(S u=e^{-i\pi/2}u=-iu\), \(c=2i\); then \(a_n=2\Re(e^{-in\pi/2})=2\cos(n\pi/2)\) for \(n\ge1\). This is the minimal \(2\)-dimensional real realization of \(a\).

**(iv) A three-atom example.** Let \(m_0=\frac25\), \(m_\theta=m_{-\theta}=\frac3{10}\) with \(\theta=11/10\) rad, and \(\mu=m_0\delta_0+m_\theta\delta_\theta+m_{-\theta}\delta_{-\theta}\). Then \(a_0=1\) and
\[
a_n=2\Bigl(\frac25+\frac3{10}\cdot2\cos(n\theta)\Bigr)=\frac45+\frac65\cos(n\theta)\quad(n\ge1).
\]
The model of Proposition C on \(\mathbb R^3\) with \(W=\operatorname{diag}(\frac25,\frac35,\frac35)\) (in the coordinates \((x_0,\Re u,\Im u)\)) gives a minimal \(3\)-dimensional lossless realization. These three models are verified exactly (to machine precision) in `verify.py`.

### 4.2 Fractional damper and zero-arc kernel: all lossless realizations are infinite-dimensional

**(i) Fractional damper.** Let \(0<\beta<1\) and \(a_n=h_n^{(\beta)}=\Gamma(n+\beta)/(\Gamma(\beta)\Gamma(n+1))\), \(A_\beta(z)=(1-z)^{-\beta}\). By `smy54hzfw/m1` (and the archived Part VIII), its Herglotz measure has the density
\[
d\mu_\beta(\theta)=\rho_\beta(\theta)\,\frac{d\theta}{2\pi},\qquad
\rho_\beta(\theta)=[2\sin(|\theta|/2)]^{-\beta}\cos\!\Bigl(\beta\bigl(\frac\pi2-\frac{|\theta|}{2}\bigr)\Bigr)>0
\quad(0<|\theta|<\pi)
\]
(with an integrable singularity at \(\theta=0\)). Hence \(\mu_\beta\) has no atoms, so by (2.7) \(\dim_{\mathbb C}H^2(\mu_\beta)=\aleph_0\). Therefore every real linear lossless KYP realization of the fractional damper has infinite-dimensional reachable subspace (Theorem A(e)). The canonical minimal model lives on \(M_{\mu_\beta}\subset H_{\mu_\beta}^{\mathbb R}\). Explicitly \(h_0^{(\beta)}=1\), and the moments in (1.2) are
\[
h_n=\frac{a_n}{2}=\frac{\Gamma(n+\beta)}{2\Gamma(\beta)\Gamma(n+1)}\quad(n\ge1),\qquad h_0=1.
\tag{4.1}
\]

**(ii) The zero-arc kernel \(a^*\) of `smy54hzfw/m1`.** With \(\delta=\pi/2\), \(\rho_*(\theta)=\max(0,1-|\theta|/\delta)\),
\[
a^*_0=\frac14,\qquad a^*_n=\frac{4(1-\cos(n\pi/2))}{\pi^2n^2}\quad(n\ge1),
\]
the Herglotz measure is \(d\mu_*=\rho_*(\theta)d\theta/(2\pi)\) with support \([-\pi/2,\pi/2]\), which is infinite. Hence by Theorem A(e) every real linear lossless KYP realization of \(a^*\) is infinite-dimensional; the minimal dimension is \(\aleph_0\). (This is independent of the Szegő/scalar-\(H^2\)-factor obstruction proved in `smy54hzfw/m1`, Theorem 3: even allowing an arbitrary Hilbert state space and an arbitrary lossless linear state recursion, finite dimension is impossible.)

### 4.3 Finite-support kernels: finite-dimensional dissipative, but never finite-dimensional lossless

**Corollary D.** Let \(a\not\equiv0\) be a real positive-real sequence with finite support, i.e. \(a_n=0\) for all \(n\ge K\) for some finite \(K\). Then \(a\) has no finite-dimensional real linear lossless KYP realization. Its minimal lossless dimension is \(\aleph_0\).

**Proof.** If \(a\) had a finite-dimensional lossless realization, Theorem B would give a finitely atomic measure \(\mu=\sum_{j=1}^Nm_j\delta_{\theta_j}\) with (3.2). But the right-hand side of (3.2) is a nonconstant rational function with simple poles at \(z=e^{i\theta_j}\in\mathbb T\) and nonzero residues (if \(\mu\ne0\)), whereas \(A(z)=\sum_{n=0}^{K-1}a_nz^n\) is a polynomial, which has no poles. Contradiction. Hence \(\mu\) is not finitely atomic; (2.7) gives minimal lossless dimension \(\aleph_0\). \(\square\)

**Example E1 (the `smy54hzfw/m1` kernel \(a=(6,8,2,0,\dots)\)).** Here \(A(z)=6+8z+2z^2\), and
\[
\Re A(e^{-i\theta})=6+8\cos\theta+2\cos(2\theta)=16\cos^4(\theta/2)\ge0.
\]
Its Herglotz measure is the absolutely continuous measure \(d\mu(\theta)=16\cos^4(\theta/2)\,d\theta/(2\pi)\) with moments \(h_0=6\), \(h_1=4\), \(h_2=1\), \(h_n=0\) \((n\ge3)\). It has no atoms, so Corollary D (or (2.7)) implies minimal lossless dimension \(\aleph_0\). Nevertheless `smy54hzfw/m1`, §5.3 gives the explicit **two-dimensional dissipative** realization
\[
\eta_{n,1}=\eta_{n-1,2}+2w_n,\qquad \eta_{n,2}=w_n,
\]
\[
f_n=6w_n+2\eta_{n-1,1}+4\eta_{n-1,2},\qquad
y_n=w_n+\eta_{n-1,1},
\]
\[
E_n=\eta_{n,1}^2+\eta_{n,2}^2,\qquad
w_nf_n=E_n-E_{n-1}+y_n^2\ge E_n-E_{n-1}.
\]
Thus finite-dimensional *dissipative* storage is possible while finite-dimensional *lossless* storage is not; the gap is real, not an artifact of the construction. (The state \((\eta_{n,1},\eta_{n,2})\) reaches \(\mathbb R^2\), e.g. from \(\eta_{-1}=0\), \(w_0=1\) one gets \((2,1)\) and from \(w_1=0\) then \((1,0)\).)

**Example E2 (impulse kernel \(a=(1,0,0,\dots)\)).** Here \(A\equiv1\), \(\mu=d\theta/(2\pi)\), and \(h_0=1\), \(h_n=0\) \((n\ge1)\). The one-dimensional dissipative realization \(\eta_n=w_n\), \(f_n=w_n\), \(E_n=w_n^2\) satisfies
\[
w_nf_n=w_n^2=E_n-E_{n-1}+w_{n-1}^2
\]
(with \(w_{-1}=0\)), with dissipation \(w_{n-1}^2\). Yet by Theorem A(e) every lossless realization is infinite-dimensional: the minimal one is the unilateral shift \(S e_k=e_{k+1}\) on \(\ell^2(\mathbb N_0)\) with \(b=e_0\), \(x_n=\sum_{j=0}^n w_j e_{n-j}\), \(f_n=w_n\), \(E_n=\sum_{j=0}^n w_j^2\), which is unitarily equivalent (via \(e_k\mapsto e^{-ik\theta}\)) to the canonical model on \(M_{d\theta/2\pi}=\) real Hardy space.

### 4.4 The space \(\mathcal H_\mu^{\mathbb R}\) of `smy54hzfw/m1` is generally not minimal

For \(\mu=d\theta/(2\pi)\) (the impulse kernel of Example E2), the element \(x(\theta)=e^{i\theta}\) belongs to \(\mathcal H_\mu^{\mathbb R}\) because \(x(-\theta)=e^{-i\theta}=\overline{x(\theta)}\), and \(\|x\|^2=1\). However, for every \(k\ge0\),
\[
\langle e^{-ik\theta},x\rangle_{\mathbb R}
=\Re\int_{\mathbb T}e^{-ik\theta}\,e^{-i\theta}\,\frac{d\theta}{2\pi}=0,
\]
so \(x\perp M_\mu\). Thus the state space \(\mathcal H_\mu^{\mathbb R}\) used in Theorem 1 of `smy54hzfw/m1` is a strict superset of the reachable subspace \(M_\mu\); it has the same Hilbert dimension \(\aleph_0\) but is not cyclic. The canonical model (2.5) is obtained simply by restricting that realization to the cyclic subspace \(M_\mu\), and Theorem A shows that no lossless realization can have smaller reachable dimension.

---

## 5. What is not claimed

- We classify **linear lossless** discrete KYP realizations (\(x_n=Sx_{n-1}+bw_n\), \(f_n=dw_n+\langle c,x_{n-1}\rangle\), \(E_n=\|x_n\|^2\), exact balance (1.6)). Nonlinear state updates, non-quadratic storages, and time-varying systems are not treated.
- We do **not** classify dissipative realizations (\(w_nf_n=E_n-E_{n-1}+d_n\), \(d_n\ge0\)), nor determine their minimal dimension. Examples E1 and E2 show that finite-dimensional dissipative realizations can coexist with infinite-dimensional lossless ones; no statement is made about whether every positive-real kernel has a dissipative realization of finite or infinite dimension. In particular, we do not claim to settle the question of a general dissipative realization for the non-Szegő kernel \(a^*\) beyond the scalar \(H^2\)-factor obstruction proved in `smy54hzfw/m1`.
- We do not re-prove the existence theorem of `smy54hzfw/m1` (Theorem 1), its Szegő-factor realization (Theorem 2), or the zero-arc obstruction (Theorem 3); they are cited as accepted inputs and used only for examples/contrasts.
- We make no claim about other open items of Part VIII: convergence of the nonlinear scheme, long-time decay of the discrete energy, nonmonotone friction laws, orders \(\alpha>1\), or sharp finite-memory approximation. No literature-priority claim is made.
- The finite-dimensional criterion is for **lossless** realizations. A rational positive-real sequence can of course have a finite-dimensional dissipative realization (e.g. Example E1); we do not claim otherwise.

---

## 6. Verification

`verify.py` performs deterministic checks with fixed data and printed tolerances:

1. Herglotz moments \(h_n\) and cosine-sum coefficients for atomic measures \(N=1,2,3\); exact weighted-orthogonality \(S^{\mathsf T}WS=W\), impulse and general-input convolution, lossless identity \(w_nf_n=E_n-E_{n-1}\), and positivity of the reachable Krylov Gram determinant (minimal dimension \(N\)).
2. Rank of the truncated Toeplitz Gram matrices \((\langle e^{-ij\theta},e^{-ik\theta}\rangle)_{0\le j,k<M}=(h_{|j-k|})\): rank \(N\) for finite atomic measures with \(M>N\), and full rank \(M\) for the continuous examples (fractional damper \(h^{(\beta)}\), zero-arc kernel \(a^*\), and \(a=(6,8,2,0,\dots)\)), confirming the dimension dichotomy numerically.
3. Fractional damper: moment quadrature against exact Gamma formulas for \(\beta=1/2\), positivity of \(\rho_\beta\), and positive definiteness of the \(M\times M\) Toeplitz Gram matrix (\(\beta=0.25,0.5,0.75\)); zero-arc kernel \(a^*\): Fourier moments, positive leading principal minors (in high-precision `mpmath`), and positivity of the \(M=10\) Gram matrix.
4. Finite-support kernel \(a=(6,8,2,0,\dots)\): symbolic check of \(\Re A(e^{-i\theta})=16\cos^4(\theta/2)\), Herglotz moments \(h=(6,4,1,0,\dots)\) by exact symbolic integration, full rank of the \(8\times8\) Toeplitz Gram matrix, and exact verification of the two-dimensional dissipative identity of `smy54hzfw/m1` with \(y_n^2\ge0\) (not lossless).
5. Impulse kernel \(a=(1,0,0,\dots)\): moments, one-dimensional dissipative identity, full rank of the Toeplitz Gram matrix, and the strict non-minimality check \(e^{i\theta}\in\mathcal H_\mu^{\mathbb R}\), \(e^{i\theta}\perp M_\mu\) by quadrature.
6. Direct check of the isometry \(\Phi\) of Theorem A(b) on the three-atom model for fixed complex coefficients.
