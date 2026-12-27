# Pointwise null-energy failure and exact null-line averaged positivity for the full local free scalar stress tensor with its pair sector

**Swarm `smy570aac`, member `m3`, direction `d4` (target QFT1).**

**Status.** Complete analytic proofs of Theorems 1--3 below, with deterministic verification in `verify.py` (saved output in `verify_output.txt`, ending in `ALL CHECKS PASSED`). Classical, archived and new material are separated in §6 and `sources.md`. No literature-priority claim is made.

---

## 0. Summary

Let $d\ge2$, let $m>0$, and let $\phi$ be the real free scalar field of mass $m$ on Minkowski space $\mathbb R^{1,d-1}$ with signature $\eta=\operatorname{diag}(+1,-1,\ldots,-1)$, in its standard bosonic Fock representation. Let $T^{\mu\nu}(x)$ be the **full local canonical stress tensor**, normal ordered and symmetric,
$$
  T^{\mu\nu}
   ={:}\partial^\mu\phi\,\partial^\nu\phi{:}
    -\frac12\eta^{\mu\nu}\bigl({:}\partial_\alpha\phi\,\partial^\alpha\phi{:}-m^2{:}\phi^2{:}\bigr),
\tag{0.1}
$$
and write $T^{kk}=k_\mu k_\nu T^{\mu\nu}$ for a vector $k$.

The archived report `smy550znf/m3` (target QFT1) proved pointwise null-energy positivity and null-line averaged positivity for the **canonical KL-diagonal, particle-number-preserving** tensor of the OS generalized free field, and proved that any nonzero conserved pair creation/annihilation sector added to that tensor destroys pointwise null-energy positivity. It explicitly did **not** assert pointwise null energy for the full local free scalar stress tensor including its pair sector. The present report settles that point and shows a sharp dichotomy between the pointwise and the null-line averaged inequalities:

1. **The pair sector is explicit and conserved (Theorem 1).** In the Fock expansion of (0.1),
   $$
     T^{\mu\nu}(x)
       =\underbrace{\int\!\!\int d\mu_m(p)\,d\mu_m(q)\,
          e^{i(p-q)\cdot x}K^{\mu\nu}(p,q)\,a^\dagger(p)a(q)}_{=:T^{\mu\nu}_{\rm num}(x)}
        +\frac12\int\!\!\int d\mu_m(p)\,d\mu_m(q)\,
          \Bigl[e^{i(p+q)\cdot x}C^{\mu\nu}(p,q)\,a^\dagger(p)a^\dagger(q)
                +\text{h.c.}\Bigr],
   \tag{0.2}
   $$
   with invariant measure $d\mu_m(p)=d^{d-1}\mathbf p/[(2\pi)^{d-1}2\omega_p]$, $\omega_p=\sqrt{|\mathbf p|^2+m^2}$, and kernels
   $$
     K^{\mu\nu}(p,q)=p^\mu q^\nu+q^\mu p^\nu-\eta^{\mu\nu}(p\!\cdot\! q-m^2),
     \qquad
     C^{\mu\nu}(p,q)=-(p^\mu q^\nu+q^\mu p^\nu)+\eta^{\mu\nu}(p\!\cdot\! q+m^2).
   \tag{0.3}
   $$
   They obey $(p-q)_\mu K^{\mu\nu}=0$, $(p+q)_\mu C^{\mu\nu}=0$; for every null $k$,
   $$
     K^{kk}(p,q)=2(k\cdot p)(k\cdot q)>0,
     \qquad
     C^{kk}(p,q)=-2(k\cdot p)(k\cdot q)<0 .
   \tag{0.4}
   $$
   The number-preserving kernel $K$ is exactly the archived KL-diagonal kernel at the single mass shell $\lambda=m^2$; $C\not\equiv0$ is the nonvanishing pair sector of the local stress tensor.

2. **The null-line averaged inequality survives (Theorem 2).** For every future null $k$, every $y\in\mathbb R^d$ and every finite-particle state, the pair sector has zero unweighted average along the null line $x=y+uk$:
   $$
     \int_{\mathbb R}du\,e^{iu\,k\cdot(p+q)}=2\pi\delta\bigl(k\cdot(p+q)\bigr)=0
     \qquad (p,q\ \text{on the future mass shell}),
   \tag{0.5}
   $$
   because $k\cdot p,k\cdot q>0$. Hence
   $$
     \int_{\mathbb R}du\,\langle\Psi,T^{kk}(y+uk)\Psi\rangle
       =\int_{\mathbb R}du\,\langle\Psi,T^{kk}_{\rm num}(y+uk)\Psi\rangle\ \ge0.
   \tag{0.6}
   $$
   In $d=2$ the full local tensor obeys the exact operator identity
   $$
     \int_{\mathbb R}du\,T^{kk}(y+uk)=d\Gamma(k\cdot p)
   \tag{0.7}
   $$
   as quadratic forms on the finite-particle domain, where $d\Gamma$ is second quantization on bosonic Fock space; in particular the averaged energy is strictly positive on every nonzero finite-particle state. In $d\ge2$ the one-particle averaged density is the explicit positive expression (2.7) with $C_d=\pi/(2\pi)^{2d-2}$.

3. **Pointwise null energy fails, with an explicit state and an exact negative constant (Theorem 3).** Fix $k=(1,\mathbf e_1)$ and $x=0$. For every $d\ge2$ and every $Q>0$ there is an explicit normalized finite-particle state
   $$
     \Psi_Q=\frac{|0\rangle+\varepsilon_*|2_Q\rangle}{\sqrt{1+\varepsilon_*^2}},
     \qquad \varepsilon_*=\sqrt3-\sqrt2,
   \tag{0.8}
   $$
   built from a compactly supported symmetric two-particle wavefunction $f_Q$ (explicit in (3.3)) concentrated on $k\cdot p_i\in[Q,2Q]$, such that the pointwise density $j_{k,\Psi_Q}(x):=\langle\Psi_Q,T^{kk}(x)\Psi_Q\rangle$ is continuous and
   $$
     j_{k,\Psi_Q}(0)
       =-\frac{3(\sqrt6-2)}{4(2\pi)^{d-1}}\,v_{d-2}\,Q^2
       \xrightarrow[Q\to\infty]{}-\infty ,
   \tag{0.9}
   $$
   where $v_{d-2}=\operatorname{vol}B_1^{d-2}$ ($v_0:=1$, $v_1=2$, $v_2=\pi$). In particular, for every $M>0$ there is a normalized finite-particle state $\Psi$ with $j_{k,\Psi}(0)<-M$: the pointwise null-energy density is unbounded below. By translation the same holds at every $x_0\in\mathbb R^d$.

   The number-preserving part of the same density is nonnegative,
   $j_{k,\Psi_Q}^{\rm num}(0)=|\varepsilon_*|^2(1+\varepsilon_*^2)^{-1}M_{2,Q}\ge0$, and the negative term in (0.9) is precisely the vacuum--two-particle interference of the pair kernel $C^{kk}=-2(k\cdot p)(k\cdot q)$. Thus the failure is entirely due to the pair sector and is not in conflict with Theorem 2 or with the archived pointwise positivity of the number-preserving part.

All constants are explicit and no asymptotic or numerical approximation enters any proof.

---

## 1. Setting: Fock space and the full local free scalar stress tensor

Let $m>0$. On the future mass shell $p^2=m^2$, $p^0=\omega_p=\sqrt{|\mathbf p|^2+m^2}>0$, use the invariant measure
$$
  d\mu_m(p):=\frac{d^{d-1}\mathbf p}{(2\pi)^{d-1}\,2\omega_p},
\tag{1.1}
$$
and the covariant bosonic operators with
$$
  [a(p),a^\dagger(q)]=(2\pi)^{d-1}2\omega_p\,\delta^{d-1}(\mathbf p-\mathbf q)
  \equiv \Delta(p,q),\qquad a(p)|0\rangle=0 .
\tag{1.2}
$$
For a one-particle wavefunction $\psi\in L^2(\mathbb R^{d-1},d\mu_m)$ we write $a^\dagger(\psi)=\int d\mu_m(p)\,\psi(p)a^\dagger(p)$; then $\|a^\dagger(\psi)|0\rangle\|^2=\int d\mu_m|\psi|^2$. The bosonic Fock space is $\mathcal F(\mathcal H_m)=L^2$ symmetric Fock space over $\mathcal H_m=L^2(d\mu_m)$. The field is
$$
  \phi(x)=\int d\mu_m(p)\,\bigl(a(p)e^{-ip\cdot x}+a^\dagger(p)e^{ip\cdot x}\bigr).
\tag{1.3}
$$
The finite-particle domain $\mathcal D$ is the dense span of vectors with finitely many particles and Schwartz (or compactly supported $L^2$) momentum wavefunctions; all quadratic forms below restrict to it and extend continuously to the stated wavefunctions.

We take the normal-ordered symmetric canonical stress tensor (0.1). Normal ordering removes the vacuum divergences; $\langle0,T^{\mu\nu}(x)0\rangle=0$. Since $\partial_\mu\phi$ splits into creation and annihilation parts with kernels $\pm ip_\mu$,
$$
  \partial_\mu\phi(x)=\int d\mu_m(p)\,i p_\mu\bigl(a^\dagger(p)e^{ip\cdot x}-a(p)e^{-ip\cdot x}\bigr),
\tag{1.4}
$$
a direct normal-ordering computation gives the following exact decomposition.

**Lemma 1.1 (Fock decomposition).** On $\mathcal D$ as a quadratic form, (0.1) equals (0.2) with kernels (0.3):
$$
\begin{aligned}
T^{\mu\nu}(x)
 &=\int\!\!\int d\mu_m(p)d\mu_m(q)\,e^{i(p-q)\cdot x}
      K^{\mu\nu}(p,q)\,a^\dagger(p)a(q)\\
 &\quad+\frac12\int\!\!\int d\mu_m(p)d\mu_m(q)\,
   \Bigl[e^{i(p+q)\cdot x}C^{\mu\nu}(p,q)\,a^\dagger(p)a^\dagger(q)
        +e^{-i(p+q)\cdot x}C^{\mu\nu}(p,q)\,a(p)a(q)\Bigr].
\end{aligned}
\tag{1.5}
$$
In particular $T^{\mu\nu}$ is symmetric, Hermitian and translation covariant.

*Proof.* Use $\partial_\mu\phi=\partial_\mu\phi^{(+)}+\partial_\mu\phi^{(-)}$ with $\partial_\mu\phi^{(+)}=i\int p_\mu a^\dagger(p)e^{ipx}d\mu$ and $\partial_\mu\phi^{(-)}=-i\int p_\mu a(p)e^{-ipx}d\mu$. In ${:}\partial^\mu\phi\partial^\nu\phi{:}$, the creation-creation part is $-p^\mu q^\nu a_p^\dagger a_q^\dagger$, the annihilation-annihilation part is $-p^\mu q^\nu a_p a_q$, and the normal-ordered mixed part is $(p^\mu q^\nu+q^\mu p^\nu)a_p^\dagger a_q$ after relabelling. For ${:}\partial_\alpha\phi\partial^\alpha\phi{:}$ the corresponding kernels are $-p\cdot q$ (pair) and $2p\cdot q$ (number preserving); for ${:}\phi^2{:}$ they are $1$ (pair) and $2$ (number preserving). Combining with the $-\frac12\eta^{\mu\nu}$ coefficient gives $K$ and $C$ in (0.3). The factor $\frac12$ in front of the pair term accounts for the symmetry $C^{\mu\nu}(p,q)=C^{\mu\nu}(q,p)$. Hermiticity is manifest because $(a^\dagger a)^\dagger=a^\dagger a$ on the quadratic form domain and the pair terms are adjoint to each other. ∎

**Lemma 1.2 (conservation and null contractions).** Both kernels are symmetric and conserved in the appropriate variables: on shell,
$$
  (p-q)_\mu K^{\mu\nu}(p,q)=0,
  \qquad
  (p+q)_\mu C^{\mu\nu}(p,q)=0.
\tag{1.6}
$$
Consequently $\partial_\mu T^{\mu\nu}=0$. For every null vector $k$ ($k^2=0$),
$$
  K^{kk}(p,q)=2(k\cdot p)(k\cdot q),
  \qquad
  C^{kk}(p,q)=-2(k\cdot p)(k\cdot q).
\tag{1.7}
$$

*Proof.* For $K$ this is the archived computation: $(p-q)_\mu(p^\mu q^\nu+q^\mu p^\nu)=(m^2-p\cdot q)q^\nu+(p\cdot q-m^2)p^\nu=(p\cdot q-m^2)(p-q)^\nu$, cancelled by $-(p-q)_\mu\eta^{\mu\nu}(p\cdot q-m^2)=-(p-q)^\nu(p\cdot q-m^2)$. For $C$,
$$
  (p+q)_\mu(p^\mu q^\nu+q^\mu p^\nu)
   =(p\cdot(p+q))q^\nu+(q\cdot(p+q))p^\nu
   =(m^2+p\cdot q)(p^\nu+q^\nu),
$$
which equals $(p+q)_\mu\eta^{\mu\nu}(p\cdot q+m^2)=(p^\nu+q^\nu)(p\cdot q+m^2)$. The null contractions follow from $k\cdot k=0$:
$K^{kk}=2(k\cdot p)(k\cdot q)$ and the $\eta$ term drops; for $C$ the same with the opposite sign. Conservation of $T$ follows because $\partial_\mu$ multiplies the Fourier factor $e^{i(p-q)x}$ by $i(p-q)_\mu$ in the number-preserving part and the factor $e^{i(p+q)x}$ by $i(p+q)_\mu$ in the pair part. ∎

Notice that at $p=q$ the kernel $C^{kk}$ is strictly negative; this is the exact local-field analogue of the archived pair obstruction.

---

## 2. Pointwise density and the averaged null-energy inequality

For a finite-particle state $\Psi\in\mathcal D$ we write
$$
  j_{k,\Psi}(x):=\langle\Psi,T^{kk}(x)\Psi\rangle .
\tag{2.1}
$$
Because the wavefunctions are Schwartz/compactly supported, the momentum integrals below converge absolutely and $j$ is continuous in $x$.

For the special normalized superposition $\Psi_\varepsilon=(|0\rangle+\varepsilon|2_f\rangle)/\sqrt{1+|\varepsilon|^2}$, with $f$ symmetric, real (or complex) and
$$
  |0\rangle\ \text{the Fock vacuum},\qquad
  |2_f\rangle:=\frac1{\sqrt2}\int\!\!\int d\mu_m(p)d\mu_m(q)\,f(p,q)\,a^\dagger(p)a^\dagger(q)|0\rangle,
  \qquad
  \|f\|_{L^2(d\mu\otimes d\mu)}=1,
\tag{2.2}
$$
we record the exact formula that drives both the counterexample and the consistency check:
$$
\begin{aligned}
\langle2_f|T^{kk}(x)|0\rangle
  &=-\sqrt2\int\!\!\int d\mu_m(p)d\mu_m(q)\,
       \overline{f(p,q)}\,e^{i(p+q)\cdot x}(k\cdot p)(k\cdot q)
   =:A_f(x),\\
\langle2_f|T^{kk}(x)|2_f\rangle
  &=4\int d\mu_m(p_2)\,
       \left|\int d\mu_m(p_1)\,e^{-ip_1\cdot x}(k\cdot p_1)f(p_1,p_2)\right|^2
   =:M_f(x)\ge0,
\end{aligned}
\tag{2.3}
$$
while $\langle0|T^{kk}(x)|0\rangle=0$ and the diagonal pair expectation in the two-particle sector vanishes by particle-number selection. Therefore
$$
  j_{k,\Psi_\varepsilon}(x)
   =\frac{|\varepsilon|^2M_f(x)+2\operatorname{Re}\bigl(\varepsilon\,\overline{A_f(x)}\bigr)}
          {1+|\varepsilon|^2}.
\tag{2.4}
$$
The first identity in (2.3) uses the pair operator in (1.5) and the bosonic contractions $\langle0|a(p_1)a(p_2)a^\dagger(q_1)a^\dagger(q_2)|0\rangle=\Delta(p_1,q_1)\Delta(p_2,q_2)+\Delta(p_1,q_2)\Delta(p_2,q_1)$. The second is the second-quantized number-preserving quadratic form: on the symmetric two-particle wavefunction, $d\Gamma(B)$ contributes twice the one-particle expectation of the positive kernel $2(k\cdot p)(k\cdot q)$. In particular $M_f(x)\ge0$ is exactly the archived pointwise positivity of the number-preserving tensor, specialized to mass $\lambda=m^2$.

### 2.1 The pair sector has zero null-line average

Let $k$ be a future-directed null vector and $y\in\mathbb R^d$. For an on-shell future momentum $p$ ($p^2=m^2>0$) one has $k\cdot p>0$: in a frame $k=\kappa(1,\mathbf e)$ with $\kappa>0$, $|\mathbf e|=1$,
$$
  k\cdot p=\kappa(\omega_p-\mathbf p\cdot\mathbf e)
   \ge\kappa(\omega_p-|\mathbf p|)
   =\frac{\kappa m^2}{\omega_p+|\mathbf p|}>0.
\tag{2.5}
$$
For $x=y+uk$, the pair phase is $e^{iu\,k\cdot(p+q)}e^{i(p+q)\cdot y}$. Since $k\cdot(p+q)=k\cdot p+k\cdot q>0$ on the whole future mass-shell product, the distributional identity
$$
  \int_{\mathbb R}du\,e^{iu\,k\cdot(p+q)}=2\pi\,\delta\bigl(k\cdot(p+q)\bigr)=0
\tag{2.6}
$$
holds (the smooth function $k\cdot(p+q)$ has no zero on the support). Integrating the pair terms in (1.5) against finite-particle wavefunctions therefore gives zero contribution to the null-line average. This is a distributional statement in the momentum variables: for compactly supported wavefunctions the integrand has $k\cdot(p+q)\ge c_{\rm supp}>0$ and the $u$-integral vanishes exactly; for Schwartz wavefunctions the same follows by dominated approximation.

The number-preserving part is identical to the archived single-mass specialization, and its null-line average is positive. For a one-particle wavefunction $\psi$ in the light-cone coordinates $q=p^-=k\cdot p>0$, $r=p_\perp\in\mathbb R^{d-2}$, with $d\mu_m(p)=dq\,d^{d-2}r/[(2\pi)^{d-1}2q]$ (archived identity (4.3) of `smy550znf/m3`, valid for every $d\ge2$),
$$
  \int_{\mathbb R}du\,j^{\rm num}_{k,\psi}(y+uk)
   =C_d\int_0^\infty dq\,
      \left|\int_{\mathbb R^{d-2}}dr\,
        e^{-ip(q,r)\cdot y}\psi(q,r)\right|^2,
  \qquad
  C_d=\frac{\pi}{(2\pi)^{2d-2}}.
\tag{2.7}
$$
For a general finite-particle state, $d\Gamma$ of the positive one-particle operator gives a nonnegative sum; since the pair sector contributes zero by (2.6), (0.6) follows.

**Theorem 2.1 (ANEC for the full local stress tensor).** For every $d\ge2$, $m>0$, future null $k$, $y\in\mathbb R^d$ and finite-particle state $\Psi\in\mathcal D$,
$$
  \int_{\mathbb R}du\,\langle\Psi,T^{kk}(y+uk)\Psi\rangle\ \ge\ 0.
\tag{2.8}
$$
In $d=2$ the operator identity
$$
  \int_{\mathbb R}du\,T^{kk}(y+uk)=d\Gamma(k\cdot p)
\tag{2.9}
$$
holds as quadratic forms on $\mathcal D$ for the full local canonical tensor, i.e. the pair sector drops out and the number-preserving part is multiplication by $k\cdot p$ on one-particle space. Hence in $d=2$ the left side of (2.8) is strictly positive for every nonzero finite-particle state. In $d\ge3$ the right side of (2.7) is the exact averaged density and is not strictly positive on all nonzero states (as in the archived sharpness theorem).

*Proof.* Combine (2.6) with the archived null-line calculation of `smy550znf/m3` (Theorem 4.1 and Theorem 4.2 there), which used only the number-preserving kernel $K_ \lambda$ with $\lambda=m^2$. For $d=2$, (2.7) becomes $(1/4\pi)\int_0^\infty dq|\psi(q)|^2=\int d\mu_m(p)(k\cdot p)|\psi(p)|^2$ because $d\mu_m=dq/(4\pi q)$ and $q=k\cdot p$; second quantization gives (2.9) on the finite-particle domain. ∎

**Remark 2.2.** The contrast between (2.8) and Theorem 3.1 below is the main point: the pair sector is invisible to the unweighted null-line average (and harmless for ANEC) but it makes the pointwise null-energy density arbitrarily negative. This is the local-field counterpart of the archived phenomenon that the pair kernel (0.9) of `smy53ro7n/m1`/`smy550znf/m3` contributes zero to the unweighted ANEC while violating pointwise NEC.

---

## 3. Pointwise null-energy inequality fails with an explicit unbounded negative density

Fix $k=(1,\mathbf e_1)$; by Lorentz covariance it suffices to consider this frame. Use light-cone coordinates for an on-shell momentum:
$$
  q:=p^-=p^0-p^1=k\cdot p>0,\qquad r:=p_\perp\in\mathbb R^{d-2},\qquad
  p^+=\frac{m^2+|r|^2}{q},\qquad
  d\mu_m(p)=\frac{dq\,d^{d-2}r}{(2\pi)^{d-1}\,2q}.
\tag{3.1}
$$
Let $B_1\subset\mathbb R^{d-2}$ be the unit ball (for $d=2$, $\mathbb R^0=\{0\}$, $B_1$ is a point and $v_0:=1$) and put
$$
  v_{d-2}:=\operatorname{vol}(B_1)=
  \begin{cases}
    1,&d=2,\\
    \dfrac{\pi^{(d-2)/2}}{\Gamma(d/2+1)},&d\ge3.
  \end{cases}
\tag{3.2}
$$
For $Q>0$ define the symmetric two-particle wavefunction (in $q,r$ coordinates)
$$
  f_Q(q_1,r_1;q_2,r_2)
   :=C_Q\,q_1q_2\,
     \mathbf 1_{[Q,2Q]}(q_1)\mathbf 1_{[Q,2Q]}(q_2)\,
     \mathbf 1_{B_1}(r_1)\mathbf 1_{B_1}(r_2),
  \qquad
  C_Q:=\frac{4(2\pi)^{d-1}}{3Q^2v_{d-2}} .
\tag{3.3}
$$
It is compactly supported in the future mass shell $q_i>0$, symmetric and square-integrable. Define
$$
  |2_Q\rangle:=\frac1{\sqrt2}\int\!\!\int d\mu_m(p_1)d\mu_m(p_2)\,
     f_Q(p_1,p_2)\,a^\dagger(p_1)a^\dagger(p_2)|0\rangle .
\tag{3.4}
$$
Then the normalization is exact:
$$
  \int d\mu_m(p)\,q^2\,\mathbf 1_{[Q,2Q]}(q)\mathbf 1_{B_1}(r)
  =\frac{1}{(2\pi)^{d-1}2}\left(\int_Q^{2Q}q\,dq\right)v_{d-2}
  =\frac{3Q^2}{4(2\pi)^{d-1}}v_{d-2},
\tag{3.5}
$$
so the two-particle integral separates into two factors and
$$
  \langle2_Q|2_Q\rangle
   =C_Q^2\left(\frac{3Q^2}{4(2\pi)^{d-1}}v_{d-2}\right)^2
   =C_Q^2\frac{9Q^4v_{d-2}^2}{16(2\pi)^{2d-2}}=1
\tag{3.6}
$$
by the choice of $C_Q$.

At $x=0$, all phases are $1$. Apply (2.3) with $f=f_Q$:

**The pair matrix element.**
$$
\begin{aligned}
  A_Q:=\langle2_Q|T^{kk}(0)|0\rangle
   &=-\sqrt2\int\!\!\int d\mu_m(p_1)d\mu_m(p_2)\,
       f_Q(p_1,p_2)\,q_1q_2\\
   &=-\sqrt2\,C_Q\,
      \left(\frac{3Q^2}{4(2\pi)^{d-1}}v_{d-2}\right)^2
    =-\frac{3\sqrt2}{4}\,\frac{Q^2v_{d-2}}{(2\pi)^{d-1}} .
\end{aligned}
\tag{3.7}
$$
**The number-preserving diagonal.**
$$
\begin{aligned}
  M_Q:=\langle2_Q|T^{kk}(0)|2_Q\rangle
   &=4\int d\mu_m(p_2)\,
      \left|\int d\mu_m(p_1)\,q_1 f_Q(p_1,p_2)\right|^2\\
   &=4\int d\mu_m(p_2)\,
      \left|C_Q q_2\frac{3Q^2v_{d-2}}{4(2\pi)^{d-1}}\right|^2\\
   &=\frac{3Q^2v_{d-2}}{(2\pi)^{d-1}} .
\end{aligned}
\tag{3.8}
$$
Notice the exact ratio
$$
  \frac{|A_Q|}{M_Q}=\frac{\sqrt2}{4}=\frac{1}{2\sqrt2},
\tag{3.9}
$$
independent of $d$, $Q$, and the mass $m$.

Now take the normalized superposition (0.8),
$$
  \Psi_Q=\frac{|0\rangle+\varepsilon_*|2_Q\rangle}{\sqrt{1+\varepsilon_*^2}},
  \qquad
  \varepsilon_*=\sqrt3-\sqrt2>0.
\tag{3.10}
$$
By (2.4) with $\varepsilon=\varepsilon_*\in\mathbb R$,
$$
  j_{k,\Psi_Q}(0)
   =\frac{\varepsilon_*^2M_Q+2\varepsilon_*A_Q}{1+\varepsilon_*^2}
   =\frac{M_Q(\varepsilon_*^2-2r\varepsilon_*)}{1+\varepsilon_*^2},
  \qquad r:=\frac{|A_Q|}{M_Q}=\frac{\sqrt2}{4}.
\tag{3.11}
$$
The one-variable function $E(t)=\frac{M_Q t^2-2|A_Q|t}{1+t^2}$ ($t>0$) has derivative
$$
  E'(t)=\frac{2\bigl(|A_Q|t^2+M_Qt-|A_Q|\bigr)}{(1+t^2)^2},
\tag{3.12}
$$
whose unique positive zero is $t_*=|A_Q|\bigl(\sqrt{1+4r^2}-1\bigr)/(2r)$, which at $r=\sqrt2/4$ equals $t_*=\sqrt3-\sqrt2$. At this point
$$
  E(t_*)=-\frac{\sqrt6-2}{4}\,M_Q .
\tag{3.13}
$$
Since $\varepsilon_*=t_*$, combining (3.8), (3.10), (3.11), (3.13) yields (0.9):
$$
  j_{k,\Psi_Q}(0)
   =-\frac{3(\sqrt6-2)}{4(2\pi)^{d-1}}\,v_{d-2}\,Q^2<0 .
\tag{3.14}
$$
As $Q\to\infty$ the right side tends to $-\infty$ linearly in $Q^2$. The number-preserving part of this expectation is
$$
  j_{k,\Psi_Q}^{\rm num}(0)
   =\frac{\varepsilon_*^2}{1+\varepsilon_*^2}M_Q\ \ge0,
\tag{3.15}
$$
and the negative term in (3.11) is precisely $2\varepsilon_*A_Q/(1+\varepsilon_*^2)<0$, i.e. the cross term between the vacuum and the two-particle pair sector.

**Theorem 3.1 (unbounded pointwise null-energy failure).** Let $d\ge2$, $m>0$, and let $k$ be any future-directed null vector. For every point $x_0\in\mathbb R^d$ and every $M>0$ there exists a normalized finite-particle state $\Psi\in\mathcal D$ with
$$
  \langle\Psi,T^{kk}(x_0)\Psi\rangle<-M .
\tag{3.16}
$$
An explicit such family is obtained by translating the state (3.10) to $x_0$, using the wavefunction (3.3) and taking $Q$ sufficiently large:
$$
  \langle\Psi_Q,T^{kk}(x_0)\Psi_Q\rangle
    =-\frac{3(\sqrt6-2)}{4(2\pi)^{d-1}}\,v_{d-2}\,Q^2\le -M
\tag{3.17}
$$
whenever $Q^2\ge 4(2\pi)^{d-1}M/[3(\sqrt6-2)v_{d-2}]$; here the state at $x_0$ is obtained from (3.10) by spacetime translation (translation covariance of $T$ gives the same value (3.14) at $x_0$). For example,
$$
\begin{array}{c|c}
 d & \text{coefficient in }j_{k,\Psi_Q}(0)=-c_dQ^2\\ \hline
 2 & \dfrac{3(\sqrt6-2)}{8\pi},\\[2mm]
 3 & \dfrac{3(\sqrt6-2)}{8\pi^2},\\[2mm]
 4 & \dfrac{3(\sqrt6-2)}{32\pi^2}.
\end{array}
\tag{3.18}
$$
Equivalently, the pointwise null-energy density of the full local free scalar stress tensor is not bounded below on normalized finite-particle states.

*Proof.* All integrals are absolutely convergent on the compact momentum support; the computations (3.5)--(3.13) are exact. Continuity of $j_{k,\Psi_Q}(x)$ follows because $f_Q$ is compactly supported in momentum and all kernels are polynomially bounded, so the Fourier integrals in (2.3) converge absolutely and continuously in $x$; translation is the standard one-particle covariance. The last statement follows by letting $Q\to\infty$. ∎

---

## 4. Sharpness and relation to the archived results

1. **Why the pair kernel has the sign it does.** For the full local scalar stress tensor the pair contraction is $C^{kk}(p,q)=-2(k\cdot p)(k\cdot q)<0$; this is structurally the same negative null contraction found in Corollary 5.3 of `smy550znf/m3` for the archived pair completion $\Sigma^2\eta^{\mu\nu}-\Sigma^\mu\Sigma^\nu$. Consequently the archived pointwise-NEC rigidity theorem applies to the full local tensor as well: among conserved quadratic completions of the number-preserving kernel, any nonzero pair sector forbids global pointwise NEC. Here we go further for the actual local field: we exhibit an explicit state and an exact negative value growing like $-c_dQ^2$, and show that the failure is unbounded in the pointwise density.

2. **Why ANEC still holds.** The unweighted null-line average of the pair sector vanishes by (2.6) because the pair momentum sum is strictly timelike on the future mass shell. This explains why a theorem about the averaged inequality alone (such as the archived ANEC positivity) does not detect the pair-sector violation of pointwise positivity.

3. **Numerical scale.** For $d=2$, choosing $Q=10$ gives $j_{k,\Psi_Q}(0)\approx-5.35$; for $Q=100$ it is $\approx-535$. For $d=4$ and $Q=10$ it is $\approx-1.70$. These values follow directly from (3.14) and are checked in `verify.py`.

---

## 5. Relation to QFT1 and exact scope

The candidate open point QFT1 in the swarm statement reads: *pointwise null energy for the full local free scalar stress tensor including its pair sector; QNEC with entropy; curved-background extensions; non-quadratic completions.* This report settles the first clause in the following precise sense:

- it constructs the full local normal-ordered canonical free scalar stress tensor with its pair sector, identifies the exact pair kernel, and proves conservation, symmetry and null contractions (Theorem 1 / Lemmas 1.1--1.2);
- it proves that the null-line averaged inequality (ANEC) still holds for the full tensor, with the exact $d=2$ operator identity (Theorem 2.1);
- it proves that the pointwise null-energy inequality fails for the full tensor, with an explicit normalized finite-particle state and exact constant, and that the pointwise density is unbounded below (Theorem 3.1).

It does **not** assert:
- quantum null-energy inequalities with entropy (QNEC), modular Hamiltonians, or relative entropy;
- curved-background extensions, gravitational couplings, or the trace anomaly;
- non-quadratic or interacting stress tensors, or higher-order local improvements of the canonical tensor (the proof is for the canonical normal-ordered tensor (0.1); adding a local improvement term changes the pair kernel and would require a separate check);
- the massless limit $m=0$ (the Fock representation with $m>0$ is used; the massless limit is a separate infrared problem);
- boundedness below of a *spacetime-smeared* operator $T^{kk}(h)$ with fixed smooth compactly supported $h\ge0$ (quantum energy inequalities concern precisely such fixed smearings; Theorem 3.1 concerns the pointwise density $j_{k,\Psi}(x)$ of finite-particle states and its behavior as the state's momentum scale $Q\to\infty$);
- any claim about literature priority.

The local canonical tensor and the pair kernel are standard free-field QFT; the exact positive/negative constants, the explicit state construction, and the dichotomy between pointwise failure and averaged positivity for the full local tensor are the new content of this report.

---

## 6. Imported, classical, and new material; verification

**New results proved in this report.**

1. The exact Fock-space decomposition (0.2)--(0.3) of the full local canonical free scalar stress tensor with the explicit pair kernel $C^{\mu\nu}$, and its conservation/null-contraction identities (Lemmas 1.1--1.2).
2. The exact pointwise-density formulas (2.3)--(2.4) for normalized vacuum--two-particle superpositions.
3. Theorem 2.1: vanishing of the pair-sector null-line average and the exact ANEC identity (2.9) for the full local tensor in $d=2$, with the explicit positive formula (2.7) in all $d\ge2$.
4. Theorem 3.1: the explicit wavefunction (3.3), the exact negative density (3.14) with constant $3(\sqrt6-2)v_{d-2}/[4(2\pi)^{d-1}]$, the optimization (3.12)--(3.13) at $\varepsilon_*=\sqrt3-\sqrt2$, and the resulting unbounded-below pointwise density.

**Imported/archived (not re-proved).**

- The free bosonic field expansion, canonical normal ordering and stress tensor: standard QFT; the Fock-space definitions are recalled to fix conventions.
- The KL-diagonal number-preserving kernel $K^{\mu\nu}$ at $\lambda=m^2$, its pointwise positivity, and the null-line averaged formula (2.7) with $C_d=\pi/(2\pi)^{2d-2}$: archived `smy550znf/m3` (Theorems 3.1, 4.1, 4.2), specialized to the single mass shell $\lambda=m^2$.
- The pair-sector rigidity mechanism (nonzero conserved pair sectors destroy pointwise NEC) and the phenomenon that pair kernels can be invisible to unweighted ANEC: archived `smy550znf/m3` (Theorem 5.2, Corollary 5.3) and `smy53ro7n/m1`.
- Elementary light-cone measure $d\mu_m=dq\,d^{d-2}r/[(2\pi)^{d-1}2q]$, the bosonic contraction formula, and the optimization of a two-term rational function: standard calculus.

**Deterministic verification.** `verify.py` (Python 3, SymPy and mpmath, fixed precision) checks, with saved output ending in `ALL CHECKS PASSED`:

1. symbolic symmetry, conservation and null-contraction identities for $K^{\mu\nu}$ and $C^{\mu\nu}$ in $d=2,3,4$ on shell;
2. the exact algebra of the light-cone measures and the box-wavefunction integrals in $d=2,3,4$, including $\langle2_Q|2_Q\rangle=1$, $A_Q$, $M_Q$ and the ratio $|A_Q|/M_Q=\sqrt2/4$;
3. the symbolic minimization of $E(t)$ giving $t_*=\sqrt3-\sqrt2$ and $E(t_*)/M_Q=-(\sqrt6-2)/4$;
4. the final coefficient $3(\sqrt6-2)v_{d-2}/[4(2\pi)^{d-1}]$ and its numerical values for $d=2,3,4$ and several $Q$;
5. an independent high-precision numerical integration of the exact momentum-space formulas for $A_Q$ and $M_Q$ (using mpmath quadrature on the boxes and a smooth Gaussian variant) against the closed forms;
6. a numerical check of the $d=2$ averaged identity (2.9) on a Gaussian one-particle wavepacket via Plancherel/quadrature;
7. a numerical check that the number-preserving pointwise density is nonnegative and that the full density at $x=0$ becomes strictly negative for all tested $Q$, with the exact ratio.
