# Null-energy positivity and pair-sector rigidity for the KL-diagonal fractional stress tensor in $d\ge 2$ dimensions

**Swarm `smy550znf`, member `m3`, direction `d6` (target QFT1).**

**Status.** Complete proofs of the results below together with deterministic symbolic/numerical verification in `verify.py` (saved output in `verify_output.txt`, ending in `ALL CHECKS PASSED`). Archived inputs, classical facts and new material are separated in §6 and `sources.md`.

---

## 0. Summary

Let $0<s<1$, $\mu>0$ and let $d\ge 2$ be the spacetime dimension. The archived Osterwalder--Schrader reconstruction (Volume I, member `m1`) gives a Poincaré-covariant generalized free scalar field whose one-particle spectral measure is supported on the whole positive mass half-line with strictly positive Källén--Lehmann density

$$
  \rho_{s,\mu}(\lambda)
  =\frac{\sin(\pi s)}{\pi}\,
   \frac{\lambda^s}
   {\mu^{4s}+2\mu^{2s}\lambda^s\cos(\pi s)+\lambda^{2s}},
  \qquad \lambda>0 .
\tag{0.1}
$$

The archived report `smy53ro7n/m1` constructed, in $d=2$, a conserved Hermitian KL-diagonal stress tensor $T^{\mu\nu}$ for this field and proved integrated energy positivity, but explicitly left open a pointwise null-energy inequality and an averaged null-energy inequality along null lines. This report settles both and gives the higher-dimensional construction and a sharp obstruction to pair-sector completions.

For a future mass-shell momentum $p=(p^0,\mathbf p)$, $p^0=\omega_{\lambda,\mathbf p}=\sqrt{|\mathbf p|^2+\lambda}$, define

$$
  K_\lambda^{\mu\nu}(p,q)
  :=p^\mu q^\nu+q^\mu p^\nu-\eta^{\mu\nu}\bigl(p\cdot q-\lambda\bigr),
  \qquad \eta=\operatorname{diag}(+1,-1,\ldots,-1).
\tag{0.2}
$$

This formula is independent of $d\ge2$ and reduces at $d=2$ to the archived kernel. The associated stress tensor is $T^{\mu\nu}(h)=d\Gamma(B^{\mu\nu}(h))$ (exact definition in §2; $d\Gamma$ is second quantization on the symmetric Fock space of the OS generalized free field).

**Main results.**

1. **Higher-dimensional KL-diagonal tensor (Theorem 2.1).** For every $d\ge2$, $0<s<1$, $\mu>0$, the tensor (0.2) yields a nonlocal, symmetric, Hermitian, conserved, Poincaré-covariant stress distribution whose integrated charges are $P^\nu=d\Gamma(p^\nu)$, whose diagonal trace is $2\lambda$, and whose trace kernel is $\eta_{\mu\nu}K_\lambda^{\mu\nu}=(2-d)\,p\cdot q+d\lambda$ (equal to $2\lambda$ identically at $d=2$).

2. **Pointwise null-energy inequality (Theorem 3.1).** For every future-directed null vector $k$ and every $h\in C_c^\infty(\mathbb R^d)$ with $h(x)\ge0$ pointwise,

   $$
     T^{kk}(h):=d\Gamma\!\left(B^{kk}(h)\right)\ \ge\ 0
   \tag{0.3}
   $$

   as a quadratic form on the finite-particle Fock domain, where $T^{kk}=k_\mu k_\nu T^{\mu\nu}$. Equivalently, on the smooth finite-particle domain the pointwise null-energy density is a continuous nonnegative function. For a one-particle state $\psi$,

   $$
     j_{k,\psi}(x)
       :=\langle\psi,T^{kk}(x)\psi\rangle
       =2\int_0^\infty d\nu(\lambda)\,
          \left|\int_{\mathbb R^{d-1}}d\mu_\lambda(p)\,
            e^{-ip\cdot x}(k\cdot p)\psi(\lambda,p)\right|^2
       \ \ge 0 ,
   \tag{0.4}
   $$

   with the obvious finite sum of positive squares for finite-particle superpositions. The mechanism is the exact on-shell factorization $K_\lambda^{kk}(p,q)=2(k\cdot p)(k\cdot q)$ and the resulting rank-one decomposition of the smeared null kernel.

3. **Averaged null-energy inequality (Theorems 4.1–4.3).** For every null line $x=y+u k$ ($k^2=0$, $k^0>0$) and every finite-particle state $\Psi$,

   $$
     \int_{\mathbb R}du\,\langle\Psi,T^{kk}(y+uk)\Psi\rangle\ \ge\ 0 .
   \tag{0.5}
   $$

   In $d=2$ this is an exact operator identity: for every future null $k$ and every $y$,

   $$
     \int_{\mathbb R}du\,T^{kk}(y+u k)=d\Gamma(k\cdot p)
   \tag{0.6}
   $$

   on the finite-particle domain. Hence in $d=2$ the averaged null energy is strictly positive on every nonzero finite-particle state, with the vacuum as the unique zero state. In $d\ge3$, after a Lorentz transformation taking $k$ to $(1,\mathbf e_1,0,\ldots)$ and writing $(q,r)=(p^-,p_\perp)$, the exact one-particle formula is

   $$
     \int_{\mathbb R}du\,j_{k,\psi}(y+uk)
       =C_d\int_0^\infty d\nu(\lambda)\int_0^\infty dq\,
          \left|\int_{\mathbb R^{d-2}}dr\,
            e^{-ip(q,r)\cdot y}\psi_\lambda(q,r)\right|^2,
     \qquad
     C_d=\frac{\pi}{(2\pi)^{2d-2}}
        =\frac{1}{4^{d-1}\pi^{2d-3}},
   \tag{0.7}
   $$

   where $(q,r)=(p^-,p_\perp)$ are light-cone coordinates. In particular $C_2=1/(4\pi)$ and

   $$
     C_4=\frac{1}{64\pi^5}.
   \tag{0.8}
   $$

   In $d\ge3$ there exist nonzero one-particle states with $j_{k,\psi}(x)=0$ along an entire null line (explicit construction in Theorem 4.3). Thus (0.5) is sharp: in $d\ge3$ it cannot be strengthened to strict positivity or to a positive lower bound even for nonzero states.

4. **Pair-sector rigidity and explicit obstruction (Theorem 5.2 and Corollary 5.3).** Add to $T^{\mu\nu}$ any conserved Hermitian pair creation/annihilation tensor of the archived form (5.1) with symmetric kernel $C^{\mu\nu}_{\lambda,\lambda'}(p,q)$, $\Sigma=p+q$, $\Sigma_\mu C^{\mu\nu}=0$. If the resulting stress tensor satisfies the pointwise null-energy inequality (0.3) for every Fock state, every $x$ and every future null $k$, then $C^{\mu\nu}\equiv0$. Conversely, the explicit archived pair kernel

   $$
     C^{\mu\nu}_{\lambda,\lambda'}(p,q)
       =\bigl[\Sigma^2\eta^{\mu\nu}-\Sigma^\mu\Sigma^\nu\bigr]b(\lambda,\lambda'),
     \qquad b(\lambda,\lambda')>0,
   \tag{0.9}
   $$

   obeys conservation and has

   $$
     C^{kk}(p,q)=-\bigl(k\cdot\Sigma\bigr)^2 b(\lambda,\lambda')<0
     \qquad\text{for all future null }k,
   \tag{0.10}
   $$

   because $k\cdot p>0$ and $k\cdot q>0$ on the future mass shell. Consequently the expectation of the completed tensor in a normalized superposition $|0\rangle+\varepsilon|2_f\rangle$ is strictly negative at $x=0$ for a suitable small real $\varepsilon$ and suitable pair wavefunction $f$. Thus no nonzero pair creation/annihilation sector can be added while retaining pointwise null-energy positivity. Its unweighted null-line average nevertheless vanishes distributionally, because $(k\cdot\Sigma)^2\delta(k\cdot\Sigma)=0$ (and $k\cdot\Sigma>0$ on the on-shell support).

All constants are explicit; no asymptotic or numerical approximation enters any proof.

---

## 1. Setting and archived Fock-space input

Work on Minkowski space $\mathbb R^{1,d-1}$ with signature $\eta=\operatorname{diag}(+1,-1,\ldots,-1)$ and scalar product $p\cdot q=p^0q^0-\mathbf p\cdot\mathbf q$. For a future mass-shell momentum of mass squared $\lambda>0$, write $p^0=\omega_{\lambda,\mathbf p}:=\sqrt{|\mathbf p|^2+\lambda}$ and define the invariant measure

$$
  d\mu_\lambda(p)
    :=\frac{d^{d-1}\mathbf p}{(2\pi)^{d-1}\,2\omega_{\lambda,\mathbf p}} .
\tag{1.1}
$$

Let

$$
  d\nu(\lambda):=\rho_{s,\mu}(\lambda)\,d\lambda,
  \qquad 0<s<1,\ \mu>0,
\tag{1.2}
$$

be the archived Källén--Lehmann measure (0.1). It is a positive measure on $(0,\infty)$ with no atom at $0$: as $\lambda\downarrow0$,
$\rho_{s,\mu}(\lambda)\sim \frac{\sin(\pi s)}{\pi\mu^{4s}}\lambda^s$, and as $\lambda\to\infty$,
$\rho_{s,\mu}(\lambda)\sim \frac{\sin(\pi s)}{\pi}\lambda^{-s}$.

By the archived Volume I reconstruction (Theorem 2 of `smy45encj/m1`), the OS-reconstructed generalized free scalar in $d$ spacetime dimensions has one-particle Hilbert space

$$
  \mathcal K
    :=\int_{(0,\infty)}^\oplus \mathcal H_\lambda\,d\nu(\lambda),
  \qquad
  \mathcal H_\lambda:=L^2\!\left(\mathbb R^{d-1},d\mu_\lambda\right),
\tag{1.3}
$$

with inner product
$\langle\Psi_1,\Psi_2\rangle_{\mathcal K}
 =\int_0^\infty d\nu(\lambda)\int_{\mathbb R^{d-1}}d\mu_\lambda(p)\,
   \overline{\Psi_1(\lambda,p)}\Psi_2(\lambda,p)$.
The bosonic Fock space is $\mathcal F(\mathcal K)=\bigoplus_{n\ge0}\mathcal K^{\otimes_s n}$ with vacuum $\Omega$. For a decomposable one-particle operator $B=\int^\oplus B_\lambda\,d\nu(\lambda)$, $d\Gamma(B)$ acts on the $n$-particle sector as $\sum_{j=1}^n B^{(j)}$ and annihilates $\Omega$.

Let $\mathcal D\subset\mathcal F$ be the finite-particle domain generated by Schwartz sections with compact support in $\lambda\in(0,\infty)$; it is dense and stable under $d\Gamma(B^{\mu\nu}(h))$ below.

We import from the archive: positivity of (0.1), the OS reconstruction in $d$ spacetime dimensions, the one-particle structure (1.3), and the d=2 stress-tensor construction and its notation. No property of $\rho_{s,\mu}$ beyond positivity and support in $(0,\infty)$ will be used in §§2--5.

---

## 2. The KL-diagonal stress tensor in $d\ge2$ dimensions

For $h\in C_c^\infty(\mathbb R^d)$ set

$$
  \widetilde h(k_0,\mathbf k)
    :=\int_{\mathbb R^d} h(t,\mathbf x)\,
       e^{\,i(k_0t-\mathbf k\cdot\mathbf x)}\,dt\,d^{d-1}\mathbf x
    =\int_{\mathbb R^d}h(x)e^{i k\cdot x}\,dx .
\tag{2.1}
$$

Define $K_\lambda^{\mu\nu}$ by (0.2). For each $\lambda>0$, define the operator $B_\lambda^{\mu\nu}(h)$ on Schwartz functions $\psi\in\mathcal S(\mathbb R^{d-1})\subset\mathcal H_\lambda$ by

$$
  \bigl(B_\lambda^{\mu\nu}(h)\psi\bigr)(p)
  :=\int_{\mathbb R^{d-1}} d\mu_\lambda(q)\,
     \widetilde h(p-q)\,
     K_\lambda^{\mu\nu}(p,q)\,\psi(q),
\tag{2.2}
$$

where $p-q=(\omega_{\lambda,p}-\omega_{\lambda,q},\mathbf p-\mathbf q)$. Since $\widetilde h$ is Schwartz and $K_\lambda^{\mu\nu}$ is polynomial while $\omega_{\lambda,q}\ge\sqrt\lambda>0$, the integral converges absolutely and maps Schwartz functions to Schwartz functions. Set

$$
  B^{\mu\nu}(h):=\int_{(0,\infty)}^\oplus B_\lambda^{\mu\nu}(h)\,d\nu(\lambda),
  \qquad
  T^{\mu\nu}(h):=d\Gamma\!\left(B^{\mu\nu}(h)\right).
\tag{2.3}
$$

This is the direct $d$-dimensional generalization of the archived d=2 definition.

**Theorem 2.1 (d-dimensional KL-diagonal tensor).**
For every $d\ge2$, $0<s<1$ and $\mu>0$, formula (0.2)--(2.3) defines a nonlocal operator-valued distribution $T^{\mu\nu}$ such that:

1. **(Symmetry and Hermiticity.)** $T^{\mu\nu}=T^{\nu\mu}$, and for $h\in C_c^\infty(\mathbb R^d)$,
   $T^{\mu\nu}(h)^*=T^{\mu\nu}(\bar h)$; it is symmetric on $\mathcal D$ for real $h$.
2. **(Conservation.)** $\partial_\mu T^{\mu\nu}=0$.
3. **(Covariance.)** $T^{\mu\nu}$ is a Poincaré-covariant symmetric rank-two distribution.
4. **(Trace and charges.)**
   $$
     \eta_{\mu\nu}K_\lambda^{\mu\nu}(p,q)=(2-d)\,p\cdot q+d\lambda,
     \qquad
     \eta_{\mu\nu}K_\lambda^{\mu\nu}(p,p)=2\lambda,
   \tag{2.4}
     $$
   and on the one-particle diagonal $p=q$,
   $K_\lambda^{00}(p,p)=2\omega_{\lambda,p}^2$,
   $K_\lambda^{0i}(p,p)=2\omega_{\lambda,p}p^i$. Therefore
   $$
     P^0:=\int_{\mathbb R^{d-1}}d^{d-1}x\,T^{00}(0,\mathbf x)
        =d\Gamma(\omega_{\lambda,p}),
     \qquad
     P^i:=\int_{\mathbb R^{d-1}}d^{d-1}x\,T^{0i}(0,\mathbf x)
        =d\Gamma(p^i),
   \tag{2.5}
     $$
   and $\langle\Psi,P^0\Psi\rangle\ge0$ for all $\Psi$, with equality iff $\Psi\in\mathbb C\Omega$.
5. **(Nonlocality and $d=2$ reduction.)** At $d=2$ the kernel (0.2) is exactly the archived kernel, and the tensor is diagonal in the Källén--Lehmann mass $\lambda$; hence it is not a finite-order local differential polynomial in $\phi$ and has zero matrix elements between distinct mass shells.

**Proof.**

*Symmetry and Hermiticity.* $K_\lambda^{\mu\nu}=K_\lambda^{\nu\mu}$. For real $h$, $\overline{\widetilde h(k)}=\widetilde h(-k)$ and $K_\lambda^{\mu\nu}(p,q)$ is real and symmetric in $p,q$. Hence for $\varphi,\psi\in\mathcal S(\mathbb R^{d-1})$,
$$
  \overline{\widetilde h(p-q)K_\lambda^{\mu\nu}(p,q)}
  =\widetilde h(q-p)K_\lambda^{\mu\nu}(q,p),
$$
which gives symmetry of $B_\lambda^{\mu\nu}(h)$ after interchanging $p\leftrightarrow q$; integrating over $\lambda$ against the positive measure $d\nu$ and passing to the dense finite-particle domain gives the claim. The same identities give $T^{\mu\nu}=T^{\nu\mu}$.

*Conservation.* On shell $p^2=q^2=\lambda$, using the covariant components $(p-q)_\mu$,
$$
\begin{aligned}
  (p-q)_\mu\bigl(p^\mu q^\nu+q^\mu p^\nu\bigr)
   &=(\lambda-p\cdot q)q^\nu+(p\cdot q-\lambda)p^\nu \\
   &=(p\cdot q-\lambda)(p-q)^\nu ,
\end{aligned}
$$
while
$$
  -(p-q)_\mu\,\eta^{\mu\nu}(p\cdot q-\lambda)
   =-(p-q)^\nu(p\cdot q-\lambda).
$$
The two contributions cancel, so
$(p-q)_\mu K_\lambda^{\mu\nu}(p,q)=0$. In the Fourier kernel, $\partial_\mu$ multiplies by $i(p-q)_\mu$ (more precisely $(\partial_\mu T^{\mu\nu})(h)=-T^{\mu\nu}(\partial_\mu h)$); hence $\partial_\mu T^{\mu\nu}=0$.

*Covariance.* For $\Lambda\in SO^+(1,d-1)$, $K_\lambda^{\mu\nu}(\Lambda p,\Lambda q)=\Lambda^\mu{}_\rho\Lambda^\nu{}_\sigma K_\lambda^{\rho\sigma}(p,q)$, the measure (1.1) is invariant, and $d\nu$ is a Lorentz scalar. Thus $U(\Lambda)^{-1}T^{\mu\nu}(x)U(\Lambda)=\Lambda^\mu{}_\rho\Lambda^\nu{}_\sigma T^{\rho\sigma}(\Lambda^{-1}x)$. Translation covariance follows from the Fourier dependence on $p-q$ exactly as in the archived d=2 proof.

*Trace and charges.* Contracting (0.2) with $\eta_{\mu\nu}$ in $d$ dimensions gives
$\eta_{\mu\nu}K^{\mu\nu}=2p\cdot q-d(p\cdot q-\lambda)=(2-d)p\cdot q+d\lambda$, and at $p=q$ this is $2\lambda$. On the diagonal, $K_\lambda^{00}(p,p)=2(p^0)^2-(p\cdot p-\lambda)=2\omega^2$ and $K_\lambda^{0i}(p,p)=2p^0p^i$. Spatial integration of $T^{00}(h)$ and $T^{0i}(h)$ in the kernel (2.2) gives $2\pi$ times the $(d-1)$-dimensional delta on the spatial momentum and, using (1.1), multiplies by $K_\lambda^{00}(p,p)/(2\omega)=\omega$ and $K_\lambda^{0i}(p,p)/(2\omega)=p^i$. This yields (2.5). Positivity of $P^0$ follows because $\omega_{\lambda,\mathbf p}>0$ and $d\nu$ has no atom at $\lambda=0$: on the $n$-particle sector the expectation is
$\int \prod_i d\nu(\lambda_i)d\mu_{\lambda_i}(p_i)\,(\sum_j\omega_{\lambda_j,\mathbf p_j})|\Psi_n|^2$, which vanishes only if $\Psi_n=0$.

*Nonlocality.* $T^{\mu\nu}$ acts as a direct integral over $\lambda$ and has kernel diagonal in $\lambda$; a finite local Wick quadratic in $\phi$ has a kernel nonzero across distinct mass shells. At $d=2$ the coefficient of $\eta^{\mu\nu}$ in (0.2) is $1$, matching the archived kernel. ∎

**Remark 2.2.** In $d=2$ the trace is $2\lambda$ off the diagonal as well; in $d>2$ the off-diagonal trace is momentum-dependent as in the canonical free scalar, while the diagonal one-particle trace remains $2\lambda$. Only $d\ge2$ is used below; if one wants a conformal trace improvement in $d>2$, that is an independent modification of the kernel and is not needed for null positivity, since the null contraction is independent of the $\eta^{\mu\nu}$ coefficient:
$K_\lambda^{kk}(p,q)=2(k\cdot p)(k\cdot q)$.

---

## 3. Pointwise null-energy inequality

For a future-directed null vector $k$ ($k^2=0$, $k^0>0$) and future on-shell $p$ ($p^2=\lambda>0$), choose a frame with $k=\kappa(1,\mathbf e)$, $\kappa>0$, $|\mathbf e|=1$, and write $p_\parallel=\mathbf p\cdot\mathbf e$. Then

$$
  k\cdot p=\kappa(\omega_{\lambda,\mathbf p}-p_\parallel)
   \ \ge\ \kappa\bigl(\omega_{\lambda,\mathbf p}-|\mathbf p|\bigr)
   =\frac{\kappa\,\lambda}{\omega_{\lambda,\mathbf p}+|\mathbf p|}
   \ >0 .
\tag{3.1}
$$

On shell,

$$
  K_\lambda^{kk}(p,q)
   :=k_\mu k_\nu K_\lambda^{\mu\nu}(p,q)
   =2(k\cdot p)(k\cdot q)-k^2(p\cdot q-\lambda)
   =2(k\cdot p)(k\cdot q).
\tag{3.2}
$$

For real $h\in C_c^\infty(\mathbb R^d)$ and a fixed $\lambda>0$, insert (3.2) into (2.2):
the kernel of $B_\lambda^{kk}(h)$ is
$2(k\cdot p)(k\cdot q)\widetilde h(p-q)$.
Using (2.1),
$$
  \widetilde h(p-q)=\int_{\mathbb R^d}dx\,h(x)e^{i(p-q)\cdot x}.
\tag{3.3}
$$
Define, for each $x\in\mathbb R^d$ and $p$ on the mass shell,
$$
  G_{k,x}^{(\lambda)}(p):=e^{-ip\cdot x}(k\cdot p).
\tag{3.4}
$$
Then
$$
  2(k\cdot p)(k\cdot q)\widetilde h(p-q)
   =2\int_{\mathbb R^d}dx\,h(x)\,
      \overline{G_{k,x}^{(\lambda)}(p)}\,
      G_{k,x}^{(\lambda)}(q).
\tag{3.5}
$$

**Lemma 3.1 (positive smeared null kernel).**
Let $h\in C_c^\infty(\mathbb R^d)$ be real. For every $\psi\in\mathcal S(\mathbb R^{d-1})$ and every $\lambda>0$,

$$
  \langle\psi,B_\lambda^{kk}(h)\psi\rangle_{\mathcal H_\lambda}
   =2\int_{\mathbb R^d}dx\,h(x)\,
      \left|\int_{\mathbb R^{d-1}}d\mu_\lambda(p)\,
        e^{-ip\cdot x}(k\cdot p)\psi(p)\right|^2 .
\tag{3.6}
$$

If $h(x)\ge0$ pointwise, then $B_\lambda^{kk}(h)\ge0$ as a quadratic form, and
$B^{kk}(h)=\int^\oplus B_\lambda^{kk}(h)\,d\nu(\lambda)\ge0$.

**Proof.** Insert (3.5) into the inner product:
$$
\begin{aligned}
\langle\psi,B_\lambda^{kk}(h)\psi\rangle
 &=\int d\mu_\lambda(p)d\mu_\lambda(q)\,
   \overline{\psi(p)}\,
   2\int dx\,h(x)\overline{G_{k,x}^{(\lambda)}(p)}G_{k,x}^{(\lambda)}(q)\,
   \psi(q)\\
 &=2\int dx\,h(x)\,
   \left(\int d\mu_\lambda(p)\overline{\psi(p)}\,\overline{G_{k,x}^{(\lambda)}(p)}\right)
   \left(\int d\mu_\lambda(q)G_{k,x}^{(\lambda)}(q)\psi(q)\right)\\
 &=2\int dx\,h(x)\,
   \left|\int d\mu_\lambda(q)G_{k,x}^{(\lambda)}(q)\psi(q)\right|^2 .
\end{aligned}
$$
The inner integral converges absolutely for Schwartz $\psi$. The last expression is manifestly nonnegative when $h\ge0$. For a direct integral of positive forms the quadratic form is positive, since $\int d\nu(\lambda)\langle\psi_\lambda,B_\lambda^{kk}(h)\psi_\lambda\rangle\ge0$. ∎

**Theorem 3.1 (pointwise null-energy inequality).**
Let $k$ be future null.

1. For every $h\in C_c^\infty(\mathbb R^d)$ with $h\ge0$, the operator $T^{kk}(h)=d\Gamma(B^{kk}(h))$ is positive as a quadratic form on $\mathcal D$:
   $$
     \langle\Psi,T^{kk}(h)\Psi\rangle=\int_{\mathbb R^d}dx\,h(x)\,j_{k,\Psi}(x)\ \ge\ 0 .
   \tag{3.7}
   $$
2. For every finite-particle state $\Psi=\sum_n\Psi_n\in\mathcal D$ there is a continuous function $j_{k,\Psi}:\mathbb R^d\to[0,\infty)$ given by the sum of the following nonnegative contributions. For a one-particle state $\psi\in\mathcal D_1$,
   $$
     j_{k,\psi}(x)
       =2\int_0^\infty d\nu(\lambda)\,
          \left|\int_{\mathbb R^{d-1}}d\mu_\lambda(p)\,
            e^{-ip\cdot x}(k\cdot p)\psi(\lambda,p)\right|^2 .
   \tag{3.8}
   $$
   For an $n$-particle symmetric wavefunction $\Psi_n(\lambda_1,p_1;\ldots;\lambda_n,p_n)$ (normalized so that $\int\prod_i d\nu(\lambda_i)d\mu_{\lambda_i}(p_i)|\Psi_n|^2=1$),
   $$
     j_{k,\Psi_n}(x)
       =2n\int\prod_{i=2}^n d\nu(\lambda_i)d\mu_{\lambda_i}(p_i)
          \int_0^\infty d\nu(\lambda_1)
          \left|\int d\mu_{\lambda_1}(p_1)\,e^{-ip_1\cdot x}(k\cdot p_1)\,
            \Psi_n(\lambda_1,p_1;\ldots)\right|^2\ge0 .
   \tag{3.9}
   $$
   Different particle-number sectors do not interfere because $T^{kk}$ preserves particle number.

3. The inequality is sharp: in $d\ge3$ equality holds along an entire null line for a nonzero smooth one-particle state (Theorem 4.3); in particular no strict pointwise inequality is available in general.

**Proof.** (1) By Lemma 3.1, $B^{kk}(h)\ge0$ as a quadratic form on the one-particle space. For a positive self-adjoint (or semibounded) one-particle operator $B$, its second quantization $d\Gamma(B)$ is positive on the bosonic Fock space: on the $n$-particle symmetric tensor power it is the sum of $n$ commuting positive operators $B^{(j)}$, so its expectation is nonnegative on product vectors and hence on their linear span; the extension to $\mathcal D$ follows. Combining with (3.6) gives (3.7).

(2) Taking a positive approximate identity $h_\epsilon\to\delta_x$ in (3.6) gives the one-particle formula (3.8); the inner integral is continuous in $x$ by dominated convergence because $\psi$ is Schwartz and $(k\cdot p)$ grows at most linearly. For an $n$-particle symmetric wavefunction, $d\Gamma(B^{kk}(h))=\sum_{j=1}^n (B^{kk}(h))^{(j)}$; by symmetry all $n$ terms have the same expectation. Applying (3.6) on the first tensor factor and integrating out the remaining variables gives (3.9). A general finite superposition is a direct sum over $n$ because $T$ is number-preserving; hence its density is the sum of the nonnegative densities (3.9).

(3) The existence of nonzero states saturating the inequality is proved explicitly in Theorem 4.3 for $d\ge3$ (equality along an entire null line). Hence no strict pointwise or pointwise-positive-lower-bound strengthening is possible in general. ∎

**Remark 3.2.** The proof uses only the mass diagonal and the factorization $K^{kk}=2(k\cdot p)(k\cdot q)$; it does not use the explicit form of $\rho_{s,\mu}$ except positivity and absence of a mass-zero atom. In particular, the same pointwise inequality holds for the KL-diagonal number-preserving stress tensor associated with any positive Källén--Lehmann measure on $(0,\infty)$. This is not in conflict with the archived Volume IV no-go for the *spectral metric-variation* kernel: that kernel is off-diagonal in mass and differs from (0.2), as shown in `smy53ro7n/m1` §3.6.

---

## 4. Averaged null-energy inequality along null lines

Fix a future null $k$. By Lorentz covariance and homogeneity of (0.5) we may perform the explicit calculation for $k=(1,\mathbf e_1)$ and then restore the scaling. Write light-cone coordinates

$$
  p^\pm:=p^0\pm p^1,\qquad q:=p^-=k\cdot p>0,
  \qquad r:=p_\perp\in\mathbb R^{d-2}.
\tag{4.1}
$$

On the mass shell $p^2=\lambda$, one has $p^+q-|r|^2=\lambda$, hence
$$
  p^+=\frac{\lambda+|r|^2}{q},
  \qquad
  p^0=\frac{p^++q}{2},\qquad p^1=\frac{p^+-q}{2},
  \qquad p_\perp=r .
\tag{4.2}
$$
We denote by $p(q,r)$ the unique future on-shell momentum with these light-cone coordinates. Since $q=\omega_{\lambda,\mathbf p}-p^1$, one has
$\partial q/\partial p^1=p^1/\omega-1=-q/\omega$, so $|dp^1|=(\omega/q)\,dq$. Therefore

$$
  d\mu_\lambda(p)
   =\frac{d^{d-1}\mathbf p}{(2\pi)^{d-1}2\omega_{\lambda,\mathbf p}}
   =\frac{dq\,d^{d-2}r}{(2\pi)^{d-1}\,2q}.
\tag{4.3}
$$

This formula holds for every $d\ge2$ (with the trivial $r$-space when $d=2$).

### 4.1 Exact null-line formula

Let $y\in\mathbb R^d$ and consider the null line $x=y+u k$, $u\in\mathbb R$. For a one-particle state $\psi\in\mathcal D_1$ we compute
$I:=\int_{\mathbb R}du\,j_{k,\psi}(y+uk)$ using the kernel before taking the modulus (or equivalently using (3.8)). Since
$p\cdot(y+uk)=p\cdot y+u q$,
$$
\begin{aligned}
  I
  &=2\int_0^\infty d\nu(\lambda)\int d\mu_\lambda(p)d\mu_\lambda(p')\,
     \overline{\psi(p)}\psi(p')e^{i(p-p')\cdot y}(k\cdot p)(k\cdot p')
     \int_{\mathbb R}du\,e^{iu(q-q')}\\
  &=2(2\pi)\int_0^\infty d\nu(\lambda)\int d\mu_\lambda(p)d\mu_\lambda(p')\,
     \overline{\psi(p)}\psi(p')e^{i(p-p')\cdot y}\,
     q q'\,\delta(q-q') .
\end{aligned}
\tag{4.4}
$$
Using (4.3), the product $d\mu_\lambda(p)d\mu_\lambda(p')\,q q'\,\delta(q-q')$ cancels the two $q^{-1}$ factors and gives
$$
  \frac{\delta(q-q')}{4(2\pi)^{2d-2}}.
$$
Thus
$$
  I
   =2(2\pi)\cdot\frac{1}{4(2\pi)^{2d-2}}
     \int_0^\infty d\nu(\lambda)\int_0^\infty dq\int_{\mathbb R^{d-2}}dr\int_{\mathbb R^{d-2}}dr'\,
       \overline{\psi_\lambda(q,r)}\psi_\lambda(q,r')\,
       e^{i[p(q,r)-p(q,r')]\cdot y}.
\tag{4.5}
$$
The coefficient is
$$
  \frac{4\pi}{4(2\pi)^{2d-2}}
   =\frac{\pi}{(2\pi)^{2d-2}}
   =:C_d
   =\frac{1}{4^{d-1}\pi^{2d-3}} .
\tag{4.6}
$$
Since the $y$-phase factorizes, the last double $r,r'$ integral is
$\left|\int_{\mathbb R^{d-2}}dr\,e^{-ip(q,r)\cdot y}\psi_\lambda(q,r)\right|^2$. Therefore:

**Theorem 4.1 (null-line representation; all $d\ge2$).**
For $k=(1,\mathbf e_1)$, every $y\in\mathbb R^d$ and every $\psi\in\mathcal D_1$,

$$
  \int_{\mathbb R}du\,j_{k,\psi}(y+uk)
   =C_d\int_0^\infty d\nu(\lambda)\int_0^\infty dq\,
      \left|\int_{\mathbb R^{d-2}}dr\,
        e^{-ip(q,r)\cdot y}\psi_\lambda(q,r)\right|^2\ \ge\ 0,
  \tag{4.7}
$$
with $C_d=\pi/(2\pi)^{2d-2}$. In particular $C_2=1/(4\pi)$ and $C_4=1/(64\pi^5)$. The right-hand side is independent of shifting $y$ along $k$, since $y\mapsto y+ak$ multiplies the inner integral by the unimodular factor $e^{-iaq}$.

For a general future null $k=\kappa(1,\mathbf e)$ (after a Lorentz transformation and rotation), the same calculation gives a factor $\kappa C_d$ on the right-hand side; equivalently one may use the Lorentz-covariant normalization in which $T^{kk}$ and $k\cdot p$ scale together. Positivity is unaffected. ∎

### 4.2 The two-dimensional identity

Take $d=2$ in (4.7). There is no transverse variable $r$, so

$$
  \int_{\mathbb R}du\,j_{k,\psi}(y+uk)
   =\frac{1}{4\pi}\int_0^\infty d\nu(\lambda)\int_0^\infty dq\,|\psi_\lambda(q)|^2 .
\tag{4.8}
$$
By (4.3), $d\mu_\lambda=dq/(4\pi q)$ in $d=2$. Hence

$$
  \frac{1}{4\pi}\int_0^\infty dq\,|\psi_\lambda(q)|^2
   =\int_{\mathbb R}d\mu_\lambda(p)\,(k\cdot p)\,|\psi(\lambda,p)|^2,
\qquad k\cdot p=q .
\tag{4.9}
$$
Thus the one-particle operator $\int du\,T^{kk}(y+uk)$ is multiplication by $k\cdot p$. On the Fock space, second quantization gives the following exact operator identity.

**Theorem 4.2 (two-dimensional ANEC identity).**
For $d=2$, every future null $k$ and every $y\in\mathbb R^2$,

$$
  \int_{\mathbb R}du\,T^{kk}(y+u k)=d\Gamma(k\cdot p)
\tag{4.10}
$$
as quadratic forms on the finite-particle domain. Consequently, for every $\Psi\in\mathcal D$,

$$
  \int_{\mathbb R}du\,\langle\Psi,T^{kk}(y+uk)\Psi\rangle
   =\langle\Psi,d\Gamma(k\cdot p)\Psi\rangle\ \ge\ 0,
\tag{4.11}
$$
with equality if and only if $\Psi\in\mathbb C\Omega$. For every nonzero finite-particle state the averaged null energy is strictly positive (though not bounded below uniformly, because the mass spectrum accumulates at $\lambda=0$).

**Proof.** Equation (4.9) proves (4.10) on the one-particle space for $k=(1,1)$; Lorentz covariance/scaling handles general future null $k$, and the derivation for $k=(1,-1)$ is identical with $p^+$ in place of $p^-$. On the $n$-particle symmetric tensor power, $d\Gamma$ is the sum of $n$ copies, and on $\mathcal F$ it is the direct sum over $n$. Since $k\cdot p>0$ for every $\lambda>0$ and every on-shell $p$ (by (3.1)), the integrand of $\langle\Psi,d\Gamma(k\cdot p)\Psi\rangle$ is strictly positive a.e. wherever any $n\ge1$ component of $\Psi$ is nonzero; it vanishes iff all $n\ge1$ components vanish. ∎

### 4.3 Sharpness in $d\ge3$

**Theorem 4.3 (sharpness in $d\ge3$).**
Let $d\ge3$, $k=(1,\mathbf e_1)$ and $y=0$. There exists a nonzero $\psi\in\mathcal D_1$ such that $j_{k,\psi}(u k)=0$ for every $u\in\mathbb R$.

**Proof.** Formula (4.7) becomes

$$
  \int_{\mathbb R}du\,j_{k,\psi}(uk)
   =C_d\int_0^\infty d\nu(\lambda)\int_0^\infty dq\,
      \left|\int_{\mathbb R^{d-2}}dr\,\psi_\lambda(q,r)\right|^2 .
\tag{4.12}
$$
Choose $\chi\in C_c^\infty((0,\infty))$, $\eta\in C_c^\infty((0,\infty))$ and a nonzero $h\in C_c^\infty(\mathbb R^{d-2})$ with $\int_{\mathbb R^{d-2}}h(r)\,dr=0$; for instance take $h=\partial_{r_1}\phi$ for a nonzero bump $\phi\in C_c^\infty(\mathbb R^{d-2})$. Define

$$
  \psi_\lambda(q,r):=\eta(\lambda)\chi(q)h(r)
\tag{4.13}
$$

in the $(q,r)$ coordinates. Since the change of variables $(q,r)\leftrightarrow\mathbf p$ at fixed $\lambda$ with $q>0$ is a diffeomorphism (4.2), and all supports are compact inside $q>0,\lambda>0$, (4.13) is a nonzero smooth compactly supported section of the one-particle bundle, hence belongs to $\mathcal D_1$. For $x=u k$ one has $p\cdot x=u q$ independent of $r$, so

$$
  \int d\mu_\lambda(p)e^{-ip\cdot x}(k\cdot p)\psi_\lambda(p)
   =\frac{1}{2(2\pi)^{d-1}}\int_0^\infty dq\,e^{-iuq}\,\eta\chi(q)
      \int_{\mathbb R^{d-2}}h(r)\,dr=0
\tag{4.14}
$$
(the $q$-cancellation between $d\mu_\lambda\propto dq/q$ and $k\cdot p=q$ is explicit). Therefore $j_{k,\psi}(u k)=0$ for all $u\in\mathbb R$: a nonzero one-particle state can have zero null-energy density along an entire null line, and its averaged null energy (4.12) is exactly zero. This proves sharpness of (0.5) in every $d\ge3$. ∎

**Corollary 4.4 (explicit $d=4$ form).**
For $d=4$, $C_4=1/(64\pi^5)$ and for $k=(1,1,0,0)$, $r=(p^2,p^3)$,

$$
  \int_{\mathbb R}du\,j_{k,\psi}(y+uk)
   =\frac{1}{64\pi^5}\int_0^\infty d\nu(\lambda)\int_0^\infty dq\,
      \left|\int_{\mathbb R^2}d^2r\,
        e^{-ip(q,r)\cdot y}\psi_\lambda(q,r)\right|^2\ \ge\ 0,
\tag{4.15}
$$
with equality along $y=0$ for the nonzero state (4.13). ∎

---

## 5. Pair-sector obstruction and rigidity

The archived report `smy53ro7n/m1` also exhibited an optional pair-sector completion. We show here that pointwise null-energy positivity forbids any such nonzero pair sector.

### 5.1 Admissible pair completion

Let $C^{\mu\nu}_{\lambda,\lambda'}(p,q)$ be a real symmetric tensor kernel, symmetric under $(\lambda,p)\leftrightarrow(\lambda',q)$, Lorentz covariant, with enough decay in momenta so that the following operators are defined on $\mathcal D$. Put $\Sigma:=p+q$. Define, as in archived formula (4.4),

$$
  \Pi^{\mu\nu}(h)
   :=\frac12\int_0^\infty d\nu(\lambda)\int_0^\infty d\nu(\lambda')
     \int d\mu_\lambda(p)\int d\mu_{\lambda'}(q)\,
       \widetilde h(p+q)\,
       C^{\mu\nu}_{\lambda,\lambda'}(p,q)\,
       a_\lambda^*(p)a_{\lambda'}^*(q),
\tag{5.1}
$$
where $a,a^*$ denote the standard bosonic creation/annihilation operators of the Fock representation (equivalently $d\Gamma$ and the pair creation operator as quadratic forms). Set

$$
  \widetilde T^{\mu\nu}(h):=T^{\mu\nu}(h)+\Pi^{\mu\nu}(h)+\Pi^{\mu\nu}(h)^* .
\tag{5.2}
$$
Then $\widetilde T$ is Hermitian and symmetric. Conservation $\partial_\mu\widetilde T^{\mu\nu}=0$ is equivalent to

$$
  \Sigma_\mu C^{\mu\nu}_{\lambda,\lambda'}(p,q)=0
\tag{5.3}
$$

on shell; the number-preserving part $T$ is already conserved.

### 5.2 Tensor lemma and rigidity theorem

**Lemma 5.1 (null-cone tensor lemma).**
Let $A^{\mu\nu}$ be a symmetric real tensor in $d\ge2$ Minkowski dimensions. If

$$
  k_\mu k_\nu A^{\mu\nu}=0
  \qquad\text{for every null }k,
\tag{5.4}
$$
then $A^{\mu\nu}=\alpha\,\eta^{\mu\nu}$ for a scalar $\alpha$.

**Proof.** Write $k^0=r$ and $\mathbf k=r n$ with $r\ge0$, $n\in\mathbb R^{d-1}$, $|n|=1$. Since the quadratic form is even in $k$, vanishing on all null vectors gives, for both signs of $k^0$,
$$
  A^{00}-2A^{0i}n_i+A^{ij}n_i n_j=0,
  \qquad
  A^{00}+2A^{0i}n_i+A^{ij}n_i n_j=0 .
$$
Adding and subtracting yields $A^{ij}n_i n_j=-A^{00}$ and $A^{0i}n_i=0$ for every unit $n$. Taking $n$ and $-n$ (and, for $d-1\ge2$, varying $n$ by polarization on the unit sphere) gives $A^{0i}=0$ and $A^{ij}=-A^{00}\delta^{ij}$. Thus $A^{00}=\alpha$, $A^{0i}=0$, $A^{ij}=-\alpha\delta^{ij}$, i.e. $A^{\mu\nu}=\alpha\eta^{\mu\nu}$. (The same conclusion is verified by exact rational linear algebra on a spanning set of null vectors for $d=2,4$ in `verify.py`.) ∎

**Theorem 5.2 (pointwise-NEC rigidity).**
Let $\widetilde T$ be any conserved Hermitian completion of the form (5.2) of the canonical KL-diagonal tensor $T$, with a smooth symmetric covariant pair kernel $C$ decaying as in the archived construction and satisfying (5.3). Suppose that the pointwise null-energy inequality holds for every $\Psi\in\mathcal D$, every $x\in\mathbb R^d$ and every future null $k$:

$$
  \langle\Psi,\widetilde T^{kk}(x)\Psi\rangle\ \ge\ 0 .
\tag{5.5}
$$
Then $C^{\mu\nu}_{\lambda,\lambda'}(p,q)=0$ on all future mass shells $\lambda,\lambda'>0$.

**Proof.** Suppose $C\not\equiv0$. By Lemma 5.1 and conservation (5.3), $C$ cannot have vanishing null contraction for all null $k$: if $C^{kk}=0$ for all null $k$, then $C^{\mu\nu}=\alpha\eta^{\mu\nu}$ and $\Sigma_\mu C^{\mu\nu}=\alpha\Sigma^\nu=0$; since $\Sigma^0=\omega_{\lambda,p}+\omega_{\lambda',q}>0$, this forces $\alpha=0$. Hence there are $\lambda,\lambda',p,q$ and a future null $k$ with $C^{kk}_{\lambda,\lambda'}(p,q)\ne0$.

Choose a smooth pair wavefunction $f$ supported near such a point (smearing in $p,q$ if $C$ is distributional), symmetric under $(\lambda,p)\leftrightarrow(\lambda',q)$, and let $|2_f\rangle$ be the corresponding normalized two-particle state. Fix $k$ and $x=0$, and consider $\Psi_\varepsilon=|0\rangle+\varepsilon|2_f\rangle$, $\varepsilon\in\mathbb C$. Since $T$ annihilates the vacuum and preserves particle number, and $\Pi$ creates pairs while $\Pi^*$ annihilates pairs, the expectation of $\widetilde T^{kk}(0)$ has the expansion

$$
  \langle\Psi_\varepsilon,\widetilde T^{kk}(0)\Psi_\varepsilon\rangle
   =2\,\operatorname{Re}\!\left(\varepsilon\,
      \langle2_f|\Pi^{kk}(0)|0\rangle\right)
    +O(|\varepsilon|^2).
\tag{5.6}
$$
The linear coefficient
$\langle2_f|\Pi^{kk}(0)|0\rangle$
is a nonzero linear functional of $C^{kk}$ (it is a positive-measure integral of $\overline{f}\,C^{kk}$ with the Fock inner product), so it is nonzero for a suitable $f$. Choosing the phase of $\varepsilon$ so that the real part in (5.6) is negative and then $|\varepsilon|$ small enough makes the right-hand side negative, contradicting (5.5). Therefore $C^{kk}=0$ for all null $k$ and all on-shell momenta, and Lemma 5.1 plus (5.3) gives $C\equiv0$. ∎

Thus, among all conserved Hermitian pair-sector completions of this quadratic form, the canonical number-preserving tensor $T$ of §2 is the unique one satisfying the pointwise null-energy inequality. This is the sharp obstruction referred to in the open point of `smy53ro7n/m1`.

### 5.3 The archived explicit pair tensor violates pointwise NEC

**Corollary 5.3 (archived pair tensor violates pointwise NEC).**
The archived pair kernel is (0.9) with $b(\lambda,\lambda')>0$. It is symmetric and Lorentz covariant, and
$$
  \Sigma_\mu\bigl(\Sigma^2\eta^{\mu\nu}-\Sigma^\mu\Sigma^\nu\bigr)
   =\Sigma^2\Sigma^\nu-\Sigma^2\Sigma^\nu=0,
\tag{5.7}
$$
so (5.3) holds. For any future null $k$,
$$
  C^{kk}(p,q)
   =\bigl[\Sigma^2 k^2-(k\cdot\Sigma)^2\bigr]b(\lambda,\lambda')
   =-(k\cdot\Sigma)^2b(\lambda,\lambda')<0,
\tag{5.8}
$$
because $k\cdot\Sigma=k\cdot p+k\cdot q>0$ by (3.1). Taking a real nonnegative pair wavefunction $f$ supported in a compact region and $x=0$, the coefficient $\langle2_f|\Pi^{kk}(0)|0\rangle$ is real and nonzero (negative with the natural sign); choosing small real $\varepsilon$ of the appropriate sign makes
$\langle\Psi_\varepsilon,\widetilde T^{kk}(0)\Psi_\varepsilon\rangle<0$. Hence the archived pair completion does not satisfy pointwise NEC for all states, even though it is Hermitian, conserved, Poincaré-covariant and has nonnegative energy charges (the charges are unchanged because integrated pair contributions vanish, as proved in the archive).

Finally, for the unweighted null-line average of the archived pair sector, the phase integration gives
$\int_{\mathbb R}du\,e^{iu(k\cdot\Sigma)}=2\pi\delta(k\cdot\Sigma)$; multiplying by $C^{kk}=-(k\cdot\Sigma)^2b$ gives
$-2\pi b\,(k\cdot\Sigma)^2\delta(k\cdot\Sigma)=0$ as a distribution (and $k\cdot\Sigma>0$ on the on-shell support). Thus the pair sector is invisible to the unweighted ANEC identity (4.10) but violates pointwise NEC, exactly as Theorem 5.2 predicts. ∎

---

## 6. Scope, imported material, and verification

**New results proved in this report.**
1. The $d\ge2$ extension of the KL-diagonal tensor (0.2)--(2.3) with symmetry, conservation, covariance, trace/charge formulas and positivity of $P^0$ (Theorem 2.1), including the d=2 matching with the archived construction.
2. The pointwise null-energy inequality (Theorem 3.1): positivity of $T^{kk}(h)=d\Gamma(B^{kk}(h))$ for every $h\ge0$, exact square-sum densities (3.8)--(3.9), and the factorization identity (3.5)--(3.6).
3. The null-line ANEC identity in d=2, $\int du\,T^{kk}(y+uk)=d\Gamma(k\cdot p)$ (Theorem 4.2), and the general-d null-line formula (4.7) with explicit constants $C_d=\pi/(2\pi)^{2d-2}$, $C_4=1/(64\pi^5)$.
4. Sharpness in d\ge3: explicit nonzero states with zero null-energy density on a null line (Theorem 4.3 and (4.13)--(4.14)).
5. Pair-sector rigidity (Theorem 5.2) and the explicit demonstration that the archived pair kernel (0.9) violates pointwise NEC while contributing zero to the unweighted ANEC (Corollary 5.3).

**Imported and not re-proved.**
- The spectral fractional massive covariance and its OS reflection positivity for $0<s\le1$; the OS reconstruction of the generalized free scalar in $d$ spacetime dimensions and the exact Källén--Lehmann density (0.1): Volume I, `smy45encj/m1`.
- The d=2 KL-diagonal stress tensor construction, its conserved/Hermitian properties, the definition of $d\Gamma$ and the optional pair kernel (0.9): archived report `smy53ro7n/m1`.
- The distinction from the spectral metric-variation kernel and its null-energy failure: Volume III `smy50crzj/m8` and Volume IV `smy52f1ow/m8`.
- Standard Källén--Lehmann/Fock-space calculus, Plancherel theorem, distribution theory, and the standard null-cone algebraic lemma (proved in Lemma 5.1).

**Not claimed.**
- We do not assert pointwise NEC for the full local free scalar stress tensor including its pair sector; Theorem 5.2 shows that adding a nonzero pair creation/annihilation sector destroys pointwise NEC in the present quadratic setting. The result concerns the canonical number-preserving KL-diagonal tensor and its pair-completion class.
- We do not classify arbitrary non-quadratic operators, arbitrary nonlocal improvements of the one-particle kernel, or stress tensors of interacting fractional fields.
- The pointwise inequality is not claimed to be strict; in d\ge3 nonzero states with zero density along a null line are exhibited.
- No gravitational coupling, QNEC with entropy, or literature-priority claim is made.

**Deterministic verification.** `verify.py` (Python 3, sympy/mpmath) checks, with saved output ending in `ALL CHECKS PASSED`:
- positivity/asymptotics of the archived density on a fixed grid (sanity check);
- exact symmetry, on-shell conservation, trace formula, diagonal charge identities, d=2 reduction and d=4 Lorentz covariance of $K_\lambda^{\mu\nu}$ for $d=2,3,4$;
- numerical/factorized rank-one positivity of the pointwise null kernel;
- the d=2 Plancherel identity comparing (4.8) with (4.9) at fixed $\lambda$ to 40+ digits, and the explicit constants $C_2=1/(4\pi)$ and $C_4=1/(64\pi^5)$ against direct Gaussian/Fourier integrals;
- the explicit d=4 zero-mode polynomial with zero transverse integral, and its nonzero $L^2$ norm;
- conservation, negativity of $C^{kk}$, the null-cone rigidity linear system in $d=2,4$, and a negative pair-sector matrix element for (0.9).
