# Fractional Schrödinger dynamics on finite graphs: spectral fractional Laplacians versus Grünwald–Letnikov differences

**Member:** m7, swarm smy3ieoz7  
**Direction:** d3 (discrete/finite-dimensional fractional Schrödinger dynamics)  
**Status:** self-contained derivations with computational verification (`verify_m7.py`, `verification_output.txt`). No literature-priority claim is made; classical tools are separated from the results proved here in `references.md`.

## 0. Scope and summary of results

This report studies finite-dimensional fractional Schrödinger dynamics on the cycle graph $C_N$ and on a finite path. It compares two constructions that are both called "a fractional Laplacian" in discrete settings:

1. the **spectral fractional Laplacian** $L_N^{(\alpha)}:=L_N^{\alpha/2}$, defined by functional calculus from the discrete Laplacian $L_N$; this is self-adjoint and gives a unitary quantum evolution for every order $\alpha>0$;
2. the **periodic one-sided Grünwald–Letnikov (GL) fractional difference** $A_{N,\alpha}$, defined by the standard generalized-binomial weights; this is circulant and normal, but not self-adjoint except on an explicit arithmetic set of orders. Outside that set its propagator has exponential norm growth and decay.

The main exact statements proved here are:

- **Theorem 2.1:** $L_N^{(\alpha)}$ is self-adjoint and positive semidefinite, its spectrum and spectral gap are explicit, $L_N^{(2)}=L_N$, and $e^{-itL_N^{(\alpha)}}$ is unitary for every $\alpha>0$ and every $N\ge 2$.
- **Theorem 3.1:** the exact Fourier symbol of $A_{N,\alpha}$ is
  \[
  a_\alpha(\theta_j)=(1-e^{i\theta_j})^\alpha,\qquad \theta_j=\frac{2\pi j}{N},
  \]
  with the principal branch and $a_\alpha(0)=0$.
- **Theorem 3.2 (sharp unitarity threshold):** for $N\ge 3$, $e^{-itA_{N,\alpha}}$ is unitary for all $t\in\mathbb R$ if and only if
  \[
  \alpha\in\begin{cases}
  N\mathbb Z_{>0}, & N\ge4\text{ even},\\
  2N\mathbb Z_{>0}, & N\ge3\text{ odd}.
  \end{cases}
  \]
  For $N=2$, $A_{2,\alpha}=2^{\alpha-1}(I-S)$ is self-adjoint for every $\alpha>0$.
- **Theorem 3.4:** in the non-unitary case there are exact identities for $\|\psi(t)\|^2$, for the operator norm $\|e^{-itA_{N,\alpha}}\|=e^{|t|\mu_{N,\alpha}}$, and for the probability production rate. Both exponentially growing and exponentially decaying Fourier modes occur.
- **Theorem 4.1:** the zero-extension GL difference on a finite path is non-normal, has a single Jordan block, and its propagator has polynomial-in-$t$ growth; it never defines a unitary evolution.
- **Theorem 5.1 (local-continuity no-go):** on the infinite lattice $\mathbb Z$, a self-adjoint Fourier multiplier $E$ with the spectral fractional symbol $E(\theta)=(2|\sin(\theta/2)|)^\alpha$ admits a translation-invariant, finite-range, quadratic local probability current satisfying the source-free continuity equation if and only if $\alpha\in 2\mathbb N_{>0}$. Thus genuine fractional orders have no finite-range local flux; their continuity source is necessarily nonlocal.
- **Theorem 6.1 and Proposition 6.2:** the spectral discretization converges to the continuum torus fractional Laplacian on fixed Fourier modes, while the one-sided GL discretization converges pointwise to the one-sided continuum multiplier $(-i\xi)^\alpha$, which is self-adjoint only for even integer $\alpha$. Nevertheless, for every fixed $\alpha>0$ the physical GL discretization has a high-frequency exponential instability rate growing as $N^\alpha$. Pointwise continuum convergence therefore does not repair unitarity.

Computational checks in `verify_m7.py` confirm the symbols, thresholds, norm formulas, Jordan structure, continuity Fourier obstruction, continuum convergence rates, and the high-frequency growth. The saved output is `verification_output.txt`.

---

## 1. Definitions, conventions, and dimensions

### 1.1 Finite cycle, shift, and Fourier transform

Let $N\ge2$ and let indices be taken in $\mathbb Z_N=\{0,\dots,N-1\}$ modulo $N$. The Hilbert space is $\ell^2(\mathbb Z_N;\mathbb C)$ with
\[
\langle u,v\rangle=\sum_{n=0}^{N-1}\overline{u_n}\,v_n,\qquad \|u\|^2=\sum_{n=0}^{N-1}|u_n|^2 .
\]
Define the unitary shift
\[
(Su)_n:=u_{n+1},\qquad S^N=I,\qquad S^*=S^{-1}.
\]
The discrete Fourier transform is
\[
\widehat u_j=\sum_{n=0}^{N-1}u_n e^{-2\pi i jn/N},\qquad
u_n=\frac1N\sum_{j=0}^{N-1}\widehat u_j e^{2\pi i jn/N},\qquad
\|u\|^2=\frac1N\sum_{j=0}^{N-1}|\widehat u_j|^2 .
\]
Put $\theta_j:=2\pi j/N$. Then $\widehat{Su}_j=e^{i\theta_j}\widehat u_j$.

The graph Laplacian on $C_N$ is
\[
L_N:=2I-S-S^{-1}.
\]
It is self-adjoint, $\widehat{L_Nu}_j=\lambda_j\widehat u_j$, and
\[
\lambda_j=2-2\cos\theta_j=4\sin^2\!\Big(\frac{\pi j}{N}\Big)\in[0,4],\qquad \lambda_0=0.
\]
The constant vector $\mathbf 1$ spans $\ker L_N$.

### 1.2 Spectral fractional Laplacian

For $\alpha>0$, define
\[
L_N^{(\alpha)}:=L_N^{\alpha/2}
\]
by spectral functional calculus on the finite-dimensional Hilbert space. Thus
\[
\widehat{L_N^{(\alpha)}u}_j=\lambda_j^{\alpha/2}\,\widehat u_j
=\big(2\sin(\pi j/N)\big)^\alpha\widehat u_j,\qquad j=0,\dots,N-1,
\]
with $0^{\alpha/2}=0$. Note that $\alpha=2$ gives $L_N^{(2)}=L_N$, so $\alpha$ is the order of the fractional Laplacian, while the base operator $L_N$ itself approximates the negative continuum Laplacian.

### 1.3 Periodic one-sided Grünwald–Letnikov difference

Let
\[
w_k^{(\alpha)}:=(-1)^k\binom{\alpha}{k}=\frac{\Gamma(k-\alpha)}{\Gamma(-\alpha)\Gamma(k+1)},\qquad k=0,1,2,\dots,
\]
where the gamma quotient is interpreted by continuity at integer $\alpha$, and $w_0=1$, $w_k=w_{k-1}(k-1-\alpha)/k$ for $k\ge1$. For every $\alpha>0$,
\[
\sum_{k=0}^{\infty}|w_k^{(\alpha)}|<\infty,\qquad
\sum_{k=0}^{\infty}w_k^{(\alpha)}z^k=(1-z)^\alpha\quad(|z|<1),
\]
where the last identity extends to $|z|=1$, $z\ne1$, by absolute convergence and continuity, with the principal branch of $(1-z)^\alpha$; at $z=1$ both sides vanish for $\alpha>0$.

Define the wrapped coefficients and the matrix $A_{N,\alpha}$ by
\[
c_r^{(N,\alpha)}:=\sum_{m=0}^{\infty}w_{r+mN}^{(\alpha)}\quad(0\le r\le N-1),\qquad
A_{N,\alpha}:=\sum_{r=0}^{N-1}c_r^{(N,\alpha)}S^r .
\]
Because $S^N=I$ and the series is absolutely convergent, we also have the equivalent expansion $A_{N,\alpha}=\sum_{k=0}^\infty w_k^{(\alpha)}S^k$ as a convergent series of matrices. $A_{N,\alpha}$ is a circulant matrix.

### 1.4 Finite-path zero-extension GL operator

On $\ell^2(\{0,\dots,N-1\})$ define the lower-triangular Toeplitz matrix
\[
(T_{N,\alpha}u)_n:=\sum_{k=0}^{n}w_k^{(\alpha)}u_{n-k},\qquad n=0,\dots,N-1.
\]
Equivalently, extend $u$ by zero to negative indices and apply the usual one-sided GL difference. For $\alpha=1$, $T_{N,1}=I-J$, where $J$ is the nilpotent shift $Je_j=e_{j+1}$ for $j<N-1$ and $Je_{N-1}=0$.

### 1.5 Dynamics and dimensional analysis

In the finite-dimensional calculations below we set $\hbar=1$ and use the dimensionless equation
\[
i\frac{d}{dt}\psi(t)=H\psi(t),\qquad \psi(t)=e^{-itH}\psi(0).
\]
Restoring physical units, let $h>0$ be the lattice spacing (so the cycle length is $L=Nh$) and let $\kappa_\alpha>0$ be a constant of dimension
\[
[\kappa_\alpha]=\text{energy}\times\text{length}^{\alpha}.
\]
For example one may take $\kappa_\alpha=(\hbar^2/2m)\ell^{\alpha-2}$ for an auxiliary length scale $\ell$, which gives $\kappa_2=\hbar^2/(2m)$. Define
\[
H_{N,\alpha}^{\mathrm{spec}}:=\kappa_\alpha h^{-\alpha}L_N^{(\alpha)},\qquad
H_{N,\alpha}^{\mathrm{GL}}:=\kappa_\alpha h^{-\alpha}A_{N,\alpha}.
\]
Then $H_{N,\alpha}^{\mathrm{spec}}$ has the correct continuum limit $\kappa_\alpha(-\Delta)^{\alpha/2}$ as $h\to0$ on fixed Fourier modes, and at $\alpha=2$ it tends to $-\kappa_2\partial_x^2$. The physical Schrödinger equation is
\[
i\hbar\frac{d}{dt}\psi=H\psi,
\]
and a complex eigenvalue $E=E_r+iE_i$ produces a modulus factor $e^{tE_i/\hbar}$. The dimensionless growth rates $\operatorname{Im}a_j$ below therefore correspond to physical growth rates $\kappa_\alpha h^{-\alpha}\operatorname{Im}a_j/\hbar$. All operator coefficients have the same dimension; the dimensionless operators are used only after factoring out $\kappa_\alpha h^{-\alpha}$ and $\hbar$.

---

## 2. The spectral fractional Laplacian on the cycle

### Theorem 2.1 (spectral fractional operator: self-adjointness and unitary evolution)

Let $N\ge2$ and $\alpha>0$. The operator $L_N^{(\alpha)}=L_N^{\alpha/2}$ has the following properties.

1. It is self-adjoint and positive semidefinite on $\ell^2(\mathbb Z_N;\mathbb C)$.
2. Its eigenvalues are $\lambda_j^{\alpha/2}=(2\sin(\pi j/N))^\alpha$, $j=0,\dots,N-1$, with orthogonal eigenvectors $\widehat u_j$. The eigenvalue $0$ is simple and belongs to the constants; the smallest positive eigenvalue is
   \[
   \gamma_{N,\alpha}:=\big(2\sin(\pi/N)\big)^\alpha .
   \]
3. For every $t\in\mathbb R$, $U_N^{(\alpha)}(t):=e^{-itL_N^{(\alpha)}}$ is unitary, and
   \[
   \|U_N^{(\alpha)}(t)\psi\|^2=\|\psi\|^2
   \]
   for every $\psi\in\ell^2(\mathbb Z_N;\mathbb C)$ and every $t\in\mathbb R$. Equivalently, the total probability is conserved.
4. $L_N^{(2)}=L_N$, and as $\alpha\to0^+$, in operator norm,
   \[
   L_N^{(\alpha)}\longrightarrow I-P_0,
   \]
   where $P_0$ is the orthogonal projection onto the constant subspace spanned by $(1,\dots,1)$. (The limit is not the identity, because the zero eigenvalue remains zero for every $\alpha>0$.)

**Proof.** Because the normalized Fourier vectors form an orthonormal basis and $L_N$ is diagonal in that basis with real eigenvalues $\lambda_j\ge0$, the spectral functional calculus gives a Hermitian matrix with eigenvalues $\lambda_j^{\alpha/2}\ge0$. This proves (1) and (2); $\lambda_j^{1}= \lambda_j$ gives $L_N^{(2)}=L_N$. Since the matrix is Hermitian, $e^{-itL_N^{(\alpha)}}$ is unitary by functional calculus (equivalently, its Fourier eigenvalues $e^{-it\lambda_j^{\alpha/2}}$ have modulus $1$), proving (3). For (4), $\lambda_0^{\alpha/2}=0$ for all $\alpha>0$, while for $j\ne0$ we have $\lambda_j>0$ and $\lambda_j^{\alpha/2}\to1$ as $\alpha\to0^+$; hence on the finite-dimensional space the symbol converges to $1-\delta_{j0}$, i.e. $I-P_0$. $\square$

**Remark 2.2.** On the mean-zero subspace the dynamics has exact phase separation: a Fourier mode $v_j$ rotates with angular frequency $\lambda_j^{\alpha/2}$, and the spectral gap $\gamma_{N,\alpha}>0$ is an exact lower bound on all nonzero frequencies. Thus the spectral definition gives a legitimate finite-dimensional fractional quantum system for every order $\alpha>0$, with no obstruction to unitarity.

---

## 3. Periodic one-sided Grünwald–Letnikov difference

### Theorem 3.1 (exact Fourier symbol)

Let $N\ge2$ and $\alpha>0$. For $j=0,\dots,N-1$ and $\theta_j=2\pi j/N$,
\[
\widehat{A_{N,\alpha}u}_j=a_\alpha(\theta_j)\widehat u_j,\qquad
a_\alpha(0)=0,\qquad
a_\alpha(\theta)=(1-e^{i\theta})^\alpha\quad(0<\theta<2\pi),
\]
where the power is the principal branch. Explicitly,
\[
1-e^{i\theta}=2\sin(\theta/2)e^{i(\theta-\pi)/2},\qquad
a_\alpha(\theta)=\big(2\sin(\theta/2)\big)^\alpha
\Big[\cos\frac{\alpha(\theta-\pi)}2+i\sin\frac{\alpha(\theta-\pi)}2\Big].
\]
Consequently
\[
\operatorname{Im}a_\alpha(\theta_j)
=\big(2\sin(\pi j/N)\big)^\alpha\sin\!\big(\alpha\pi(j/N-1/2)\big),
\qquad j=1,\dots,N-1,
\]
and $a_\alpha(\theta_{N-j})=\overline{a_\alpha(\theta_j)}$.

**Proof.** Since $A_{N,\alpha}=\sum_{k=0}^\infty w_k^{(\alpha)}S^k$ and $\widehat{S^ku}_j=e^{ik\theta_j}\widehat u_j$, absolute convergence gives
\[
\widehat{A_{N,\alpha}u}_j
=\Big(\sum_{k=0}^{\infty}w_k^{(\alpha)}e^{ik\theta_j}\Big)\widehat u_j
=(1-e^{i\theta_j})^\alpha\widehat u_j
\]
by the generating identity of §1.3. At $j=0$, $e^{i\theta_0}=1$ and the series sums to $(1-1)^\alpha=0$. The explicit formula follows from the polar decomposition of $1-e^{i\theta}$ for $0<\theta<2\pi$; conjugate symmetry follows from $1-e^{i(2\pi-\theta)}=\overline{1-e^{i\theta}}$ and the principal branch. $\square$

### Theorem 3.2 (sharp unitarity classification on the cycle)

Let $N\ge2$ and $\alpha>0$. The following are equivalent:

(i) $e^{-itA_{N,\alpha}}$ is unitary for every $t\in\mathbb R$;

(ii) $A_{N,\alpha}$ is self-adjoint;

(iii) the order $\alpha$ lies in the set
\[
\mathcal U_N:=
\begin{cases}
(0,\infty), & N=2,\\[2mm]
\{\,Nm:m\in\mathbb Z_{>0}\,\}, & N\ge4\text{ even},\\[2mm]
\{\,2Nm:m\in\mathbb Z_{>0}\,\}, & N\ge3\text{ odd}.
\end{cases}
\]

**Proof.** Every circulant matrix is diagonalized by the unitary DFT, so $A_{N,\alpha}$ is normal. In a normal operator with eigenvalues $a_j$, unitarity of $e^{-itA}$ for all $t$ is equivalent to $|e^{-ita_j}|=1$ for all $j,t$, i.e. $\operatorname{Im}a_j=0$ for all $j$; by normality this is equivalent to $A=A^*$. This gives (i)$\Leftrightarrow$(ii).

It remains to solve $\operatorname{Im}a_\alpha(\theta_j)=0$ for all $j$. The case $j=0$ is automatic. If $N=2$, the only nonzero mode is $j=1$ with $\theta_1=\pi$; then $a_\alpha(\pi)=(1-(-1))^\alpha=2^\alpha$ is real for every $\alpha>0$. Moreover $A_{2,\alpha}=2^{\alpha-1}(I-S)$ (checked on the two Fourier modes), proving the $N=2$ assertion.

Assume now $N\ge3$. For $1\le j\le N-1$, the amplitude $2\sin(\pi j/N)$ is strictly positive, so
\[
\operatorname{Im}a_\alpha(\theta_j)=0
\iff \alpha\pi(j/N-1/2)\in\pi\mathbb Z.
\]
If $N$ is even, the mode $j=N/2$ (when present) has $\theta=\pi$ and $\operatorname{Im}a_\alpha(\pi)=0$ automatically; all other modes require the displayed condition.

- **$N\ge4$ even.** For $N=4$, use $j=1$ and $j=3$: the conditions $\alpha(1/4-1/2)=-\alpha/4\in\mathbb Z$ and $\alpha(3/4-1/2)=\alpha/4\in\mathbb Z$ give $\alpha/4\in\mathbb Z$. For $N\ge6$, use $j=1,2$: subtracting the two conditions gives $\alpha/N\in\mathbb Z$, so $\alpha=Nm$ with $m\in\mathbb Z_{>0}$. Conversely, if $\alpha=Nm$, then
  \[
  \alpha(j/N-1/2)=mj-\frac{Nm}{2}.
  \]
  Since $N$ is even, $Nm/2\in\mathbb Z$, so every condition holds. Thus $\alpha\in N\mathbb Z_{>0}$.
- **$N\ge3$ odd.** Use $j=1,2$ (both are nonzero and neither equals $N/2$). The same subtraction gives $\alpha=Nm$ with $m\in\mathbb Z_{>0}$. Substituting $j=1$ gives
  \[
  \alpha(1/N-1/2)=m-\frac{Nm}{2}\in\mathbb Z.
  \]
  Since $N$ is odd, $Nm/2$ is an integer multiple of $1/2$; the condition is equivalent to $m$ being even. Hence $\alpha\in 2N\mathbb Z_{>0}$. Conversely, if $\alpha=2Nm$, then $\alpha(j/N-1/2)=2mj-Nm\in\mathbb Z$ for all $j$. $\square$

### Corollary 3.3 (small cycles and exact growth rates)

1. For $N=2$,
   \[
   A_{2,\alpha}=2^{\alpha-1}(I-S)
   =\begin{pmatrix}
   2^{\alpha-1} & -2^{\alpha-1}\\[1mm]
   -2^{\alpha-1} & 2^{\alpha-1}
   \end{pmatrix},
   \]
   which is real symmetric for every $\alpha>0$.
2. Define
   \[
   \mu_{N,\alpha}:=\max_{0\le j\le N-1}\operatorname{Im}a_\alpha(\theta_j)\ge0.
   \]
   Then for $N=3$ and $N=4$ one has the closed forms
   \[
   \mu_{3,\alpha}=3^{\alpha/2}\Big|\sin\frac{\pi\alpha}{6}\Big|,\qquad
   \mu_{4,\alpha}=2^{\alpha/2}\Big|\sin\frac{\pi\alpha}{4}\Big|.
   \]
   In particular $\mu_{3,\alpha}=0\iff\alpha\in6\mathbb Z_{>0}$ and $\mu_{4,\alpha}=0\iff\alpha\in4\mathbb Z_{>0}$, in agreement with Theorem 3.2.

**Proof.** For $N=3$, $\theta_1=2\pi/3$ and $1-e^{i\theta_1}=\sqrt3\,e^{-i\pi/6}$, while $\theta_2=4\pi/3$ gives the conjugate. Thus $\operatorname{Im}a_\alpha(\theta_1)=-3^{\alpha/2}\sin(\pi\alpha/6)$ and $\operatorname{Im}a_\alpha(\theta_2)=+3^{\alpha/2}\sin(\pi\alpha/6)$. For $N=4$, the modes $\theta_1=\pi/2$ and $\theta_3=3\pi/2$ are conjugate with $1-e^{i\pi/2}=\sqrt2\,e^{-i\pi/4}$, while $\theta_2=\pi$ gives the real value $2^\alpha$. The stated formulas follow. $\square$

### Theorem 3.4 (exact norms, growth, decay, and probability production)

Let $N\ge2$, $\alpha>0$, and let $\psi(t)=e^{-itA_{N,\alpha}}\psi(0)$ be the solution of $i\dot\psi=A_{N,\alpha}\psi$. With $\widehat\psi_j(t)=\widehat\psi_j(0)e^{-ita_\alpha(\theta_j)}$:

1. **Exact norm identity:**
   \[
   \|\psi(t)\|^2
   =\frac1N\sum_{j=0}^{N-1}e^{2t\,\operatorname{Im}a_\alpha(\theta_j)}
   |\widehat\psi_j(0)|^2 .
   \]
   In particular, each Fourier mode $v_j$ has norm growth factor
   \[
   \|\psi(t)\|/\|\psi(0)\|=e^{t\operatorname{Im}a_\alpha(\theta_j)}.
   \]
2. **Exact operator norm:** with $\mu_{N,\alpha}$ as above,
   \[
   \|e^{-itA_{N,\alpha}}\|_{2\to2}=e^{|t|\,\mu_{N,\alpha}},
   \qquad t\in\mathbb R,
   \]
   because conjugate symmetry gives $\min_j\operatorname{Im}a_\alpha(\theta_j)=-\mu_{N,\alpha}$.
3. **Probability production rate:**
   \[
   \frac{d}{dt}\|\psi(t)\|^2
   =2\,\operatorname{Im}\sum_{n=0}^{N-1}\overline{\psi_n(t)}(A_{N,\alpha}\psi(t))_n
   =\frac{2}{N}\sum_{j=0}^{N-1}|\widehat\psi_j(t)|^2\operatorname{Im}a_\alpha(\theta_j).
   \]
   For $A_{N,\alpha}$ self-adjoint ($\alpha\in\mathcal U_N$) the last expression vanishes identically; for $\alpha\notin\mathcal U_N$ it is not identically zero and can be positive or negative.
4. If $\alpha\notin\mathcal U_N$, then $\mu_{N,\alpha}>0$, and for $t>0$ there are nonzero modes growing as $e^{t\mu_{N,\alpha}}$ and modes decaying as $e^{-t\mu_{N,\alpha}}$. In particular, if $0<\alpha<1$ and $N\ge3$, then $\mu_{N,\alpha}>0$ for every $N\ge3$.

**Proof.** The Fourier coefficients evolve independently by the scalar exponential; taking absolute squares and using Parseval gives the norm identity. Maximizing the factor over $j$ gives the operator norm for normal circulant matrices (all Fourier modes are orthonormal). The derivative at time $t$ is
\[
\frac{d}{dt}\|\psi(t)\|^2
=2\operatorname{Im}\sum_n\overline{\psi_n(t)}(A_{N,\alpha}\psi(t))_n
=\frac{2}{N}\sum_j|\widehat\psi_j(t)|^2\operatorname{Im}a_\alpha(\theta_j),
\]
using the Fourier expansion of the inner product. The last sum is zero for all states iff every $\operatorname{Im}a_j=0$, which by Theorem 3.2 is equivalent to $\alpha\in\mathcal U_N$. If $0<\alpha<1$ and $N\ge3$, choose a grid point $\theta_j\in(\pi,2\pi)$ (for instance $j=N-1$). Then $\sin(\theta_j/2)>0$ and
\[
\frac{\alpha(\theta_j-\pi)}2\in\Big(0,\frac{\alpha\pi}2\Big)\subset\Big(0,\frac\pi2\Big),
\]
so $\sin(\alpha(\theta_j-\pi)/2)>0$ and $\operatorname{Im}a_\alpha(\theta_j)>0$; hence $\mu_{N,\alpha}>0$. $\square$

### Corollary 3.5 (explicit three-mode counterexample)

Take $N=3$ and $\alpha=1$ in dimensionless units. Then
\[
a_1(\theta_1)=\sqrt3\,e^{-i\pi/6}=\frac32-\frac{\sqrt3}{2}i,\qquad
a_1(\theta_2)=\sqrt3\,e^{i\pi/6}=\frac32+\frac{\sqrt3}{2}i.
\]
For the normalized Fourier mode $v_2=(1,e^{4\pi i/3},e^{8\pi i/3})/\sqrt3$,
\[
\psi(t)=e^{-itA_{3,1}}v_2=e^{-it(3/2+i\sqrt3/2)}v_2,
\qquad
\|\psi(t)\|^2=e^{\sqrt3\,t}\longrightarrow\infty\quad(t\to+\infty),
\]
while for $v_1$ the norm decays as $e^{-\sqrt3 t}$. By contrast, the spectral fractional operator $L_3^{(1)}$ has eigenvalues $\lambda_1^{1/2}=\lambda_2^{1/2}=\sqrt3\in\mathbb R$, so $e^{-itL_3^{(1)}}$ rotates both modes with unit modulus. Thus on the same 3-cycle and at the same order $\alpha=1$, the spectral construction gives unitary evolution while the one-sided GL construction gives exponential probability growth and decay.

---

## 4. Finite-path zero-extension GL operator: a non-normal Jordan obstruction

### Theorem 4.1 (finite path)

Let $N\ge2$, $\alpha>0$, and let $T_{N,\alpha}$ be the finite-path operator of §1.4.

1. $T_{N,\alpha}$ has the single eigenvalue $1$ (algebraic multiplicity $N$). Writing $T_{N,\alpha}=I+N_\alpha$ with $N_\alpha$ strictly lower triangular, $N_\alpha$ is nilpotent of index $N$; hence $T_{N,\alpha}$ is a single $N\times N$ Jordan block.
2. $T_{N,\alpha}$ is not normal. Indeed, with the standard basis $\{e_0,\dots,e_{N-1}\}$,
   \[
   (T_{N,\alpha}T_{N,\alpha}^*)_{00}=1,\qquad
   (T_{N,\alpha}^*T_{N,\alpha})_{00}=\sum_{m=0}^{N-1}|w_m^{(\alpha)}|^2>1,
   \]
   because $w_1^{(\alpha)}=-\alpha\ne0$.
3. The propagator is the finite exponential polynomial
   \[
   e^{-itT_{N,\alpha}}
   =e^{-it}\sum_{m=0}^{N-1}\frac{(-it)^m}{m!}N_\alpha^m .
   \]
   In particular the family is not a unitary group: its operator norm is unbounded as $|t|\to\infty$,
   \[
   \|e^{-itT_{N,\alpha}}\|_{2\to2}\ge
   \|e^{-itT_{N,\alpha}}e_0\|
   \ge c_N |t|^{N-1}\quad(|t|\to\infty),
   \]
   with $c_N>0$. For $\alpha=1$, $N_\alpha=-J$ and exactly
   \[
   \|e^{-itT_{N,1}}e_0\|
   =\Big(\sum_{m=0}^{N-1}\frac{t^{2m}}{(m!)^2}\Big)^{1/2}
   \sim \frac{|t|^{N-1}}{(N-1)!}.
   \]

**Proof.** Because $w_0=1$, the diagonal entries of $T$ are all $1$, so the characteristic polynomial is $(z-1)^N$ and the only eigenvalue is $1$. Let $N_\alpha=T-I$; it is strictly lower triangular, so $N_\alpha^N=0$. The first subdiagonal entry is $w_1^{(\alpha)}=-\alpha\ne0$. For $m\le N-1$, the coefficient of $e_m$ in $N_\alpha^m e_0$ equals $w_1^m=(-\alpha)^m$ (to reach index $m$ from $0$ in $m$ steps with strictly increasing indices, every step must increase the index by exactly $1$). Hence $N_\alpha^{N-1}e_0=(-\alpha)^{N-1}e_{N-1}\ne0$, proving the nilpotency index is $N$ and the Jordan block has size $N$.

For non-normality, row $0$ of $T$ has only the $(0,0)$ entry equal to $w_0=1$, so $(TT^*)_{00}=1$. Column $0$ of $T$ consists of $w_0,w_1,\dots,w_{N-1}$, so $(T^*T)_{00}=\sum_{m=0}^{N-1}|w_m|^2=1+\alpha^2+\cdots>1$. Finally, since $I$ commutes with $N_\alpha$, the power series truncates to the displayed finite sum. For $i\dot\psi=T\psi$, the state $\psi(t)=e^{-itT}e_0$ has component along $e_{N-1}$ equal to
\[
\sum_{m=0}^{N-1}\frac{(-it)^m}{m!}(N_\alpha^m)_{N-1,0}
=\frac{(-it)^{N-1}(-\alpha)^{N-1}}{(N-1)!}+O(|t|^{N-2}),
\]
whose modulus is asymptotic to $(\alpha|t|)^{N-1}/(N-1)!$; taking the norm gives the stated lower bound. For $\alpha=1$, $N_\alpha=-J$ with $Je_j=e_{j+1}$, so $N_\alpha^m e_0=(-1)^m e_m$, yielding the exact sum. $\square$

**Remark 4.2.** The distinction between Theorem 3.2 and Theorem 4.1 is structural. On the cycle, the shift is unitary and the GL operator is circulant, so it is normal; non-unitarity appears through complex eigenvalues and exponential growth in the non-arithmetic orders. On a finite path, truncation destroys normality altogether and produces a Jordan block with polynomial growth in time; no order $\alpha>0$ gives a unitary evolution on the finite path.

---

## 5. No local finite-range continuity current for fractional spectral dynamics

We now pass to the infinite lattice $\mathbb Z$ and state a sharp no-go theorem for a source-free local continuity equation. This is the discrete analogue of the nonlocality obstruction for fractional Laplacians.

Let $E:\mathbb T\to\mathbb R$ be a bounded measurable real function and let $H_E$ be the Fourier multiplier on $\ell^2(\mathbb Z)$ with symbol $E$, i.e.
\[
\widehat{H_E\psi}(\theta)=E(\theta)\widehat\psi(\theta),\qquad
\psi_n=\frac1{2\pi}\int_0^{2\pi}\widehat\psi(\theta)e^{in\theta}\,d\theta .
\]
Then $H_E$ is self-adjoint. The evolution is $i\dot\psi=H_E\psi$.

A translation-invariant quadratic current of finite range $R$ has the form
\[
J_{n+1/2}(\psi)=\sum_{\substack{r,s\in\mathbb Z\\ |r|,|s|\le R}}
c_{r,s}\,\overline{\psi_{n+r}}\,\psi_{n+1+s},
\]
with complex coefficients $c_{r,s}$. We require $J_{n+1/2}$ to be real-valued for all $\psi$ (if not, one may take its real part, since the density is real). The source-free continuity equation is
\[
\partial_t|\psi_n|^2+J_{n+1/2}(\psi)-J_{n-1/2}(\psi)=0
\qquad(n\in\mathbb Z).
\]

### Theorem 5.1 (local continuity obstruction and sharp threshold)

Let $E$ be continuous and real, and suppose a finite-range quadratic current $J$ as above satisfies the source-free continuity equation for every solution of $i\dot\psi=H_E\psi$ and every $n\in\mathbb Z$. Then
\[
E(\theta+\pi)-E(\theta)
\]
is a finite trigonometric polynomial in $\theta$.

In particular, for the spectral fractional symbol
\[
E_\alpha(\theta)=\big(2|\sin(\theta/2)|\big)^\alpha,\qquad \alpha>0,
\]
a finite-range quadratic local current exists **if and only if** $\alpha\in2\mathbb N_{>0}=\{2,4,6,\dots\}$. For $\alpha=2m$, $E_{2m}(\theta)=(2-2\cos\theta)^m$ is a trigonometric polynomial of degree $m$, and a finite-range local current exists. For every non-even order $\alpha$ (including all $0<\alpha<2$, odd integers, and non-integers) no such local current exists.

**Proof.** We compute the first variation of the continuity identity around a two-frequency wave packet (equivalently, take smooth compactly supported Fourier data and extract the cross term between frequencies $\theta$ and $\phi$; the plane waves below are shorthand for this standard density argument). Let
\[
\psi_n=a e^{in\theta}+\varepsilon b e^{in\phi},\qquad z:=\overline a b,\qquad \delta:=\phi-\theta,
\]
and set $\varepsilon\downarrow0$ after extracting the coefficient of $\varepsilon$. Since $H_E e^{in\theta}=E(\theta)e^{in\theta}$, at $t=0$,
\[
\partial_t|\psi_n|^2\big|_0
=2\operatorname{Im}\big[\overline{\psi_n}(H_E\psi)_n\big]
=2\varepsilon\big(E(\phi)-E(\theta)\big)\operatorname{Im}\big(z e^{in\delta}\big)+O(\varepsilon^2).
\]
For the current, first variation gives
\[
J_{n+1/2}(\psi)=2\varepsilon\operatorname{Re}\big(z e^{in\delta}K(\theta,\phi)\big)+O(\varepsilon^2),
\qquad
K(\theta,\phi):=\sum_{r,s}c_{r,s}e^{-ir\theta}e^{i(1+s)\phi},
\]
where we used that $J$ is real-valued and absorbed the conjugate second term into $\operatorname{Re}$. Since $J_{n-1/2}$ is obtained by replacing $n$ with $n-1$,
\[
J_{n+1/2}-J_{n-1/2}
=2\varepsilon\operatorname{Re}\big[z e^{in\delta}(1-e^{-i\delta})K(\theta,\phi)\big]+O(\varepsilon^2).
\]
The continuity equation at order $\varepsilon$ must hold for all complex $z$ and all $n$. Writing $\operatorname{Im}w=(w-\overline w)/(2i)$ and $\operatorname{Re}w=(w+\overline w)/2$, the coefficient of $z e^{in\delta}$ coming from the density is $i(E(\theta)-E(\phi))=-i(E(\phi)-E(\theta))$, while that from the current divergence is $(1-e^{-i\delta})K(\theta,\phi)$. Their sum must vanish, so
\[
(1-e^{-i\delta})K(\theta,\phi)=i\big(E(\phi)-E(\theta)\big). \tag{5.1}
\]
Taking $\delta=\pi$ in (5.1) gives
\[
E(\theta+\pi)-E(\theta)=-2iK(\theta,\theta+\pi),
\]
and $K(\theta,\theta+\pi)$ is a finite trigonometric polynomial in $\theta$ because $|r|,|s|\le R$. This proves the first assertion.

Now set $E=E_\alpha$. Since $E_\alpha(\theta+\pi)=(2|\cos(\theta/2)|)^\alpha$ is real analytic in a neighborhood of $\theta=0$ (the argument of the absolute value is near $2$, so it is positive and smooth), the difference $E_\alpha(\theta+\pi)-E_\alpha(\theta)$ can be a trigonometric polynomial only if $E_\alpha$ itself is real analytic at $\theta=0$. Near $\theta=0$,
\[
E_\alpha(\theta)=|\theta|^\alpha\big(1+O(\theta^2)\big),
\]
and $|\theta|^\alpha$ is real analytic at $0$ if and only if $\alpha$ is an even nonnegative integer (for odd integer $\alpha$, it has a singularity in the derivative of order $\alpha$; for noninteger $\alpha$, it fails to be smooth of the next integer order). Since $\alpha>0$, this means $\alpha\in2\mathbb N_{>0}$. Conversely, if $\alpha=2m$, then
\[
E_{2m}(\theta)=(2\sin(\theta/2))^{2m}=(2-2\cos\theta)^m
\]
is a finite trigonometric polynomial of degree $m$, so the quotient in (5.1) is a finite Laurent polynomial in $e^{i\theta},e^{i\phi}$; expanding it gives finite-range coefficients $c_{r,s}$. Since the continuity equation involves translation-invariant quadratic forms, equality of the Fourier kernels (5.1) is equivalent to the identity for all states; taking the real part gives a real current. For example, for $\alpha=2$ one may take the standard nearest-neighbor current
\[
J_{n+1/2}=2\operatorname{Im}\big(\overline{\psi_n}\psi_{n+1}\big).
\]
This proves the sharp "if and only if" statement. $\square$

**Remark 5.2.** The theorem isolates precisely what goes wrong with a local continuity equation for genuine fractional spectral dynamics: the symbol $E_\alpha$ has a cusp $|\theta|^\alpha$ at $\theta=0$ unless $\alpha$ is an even integer. A finite-range quadratic flux would force $E_\alpha(\theta+\pi)-E_\alpha(\theta)$ to be a trigonometric polynomial and hence force real analyticity at $0$, which fails. On a finite cycle the same argument applies to symbols that are sampled on grids when the stencil range is smaller than the grid size; we have stated and proved the clean infinite-lattice version. The result does not assert that probability is not conserved: for $L_N^{(\alpha)}$ or its infinite-lattice counterpart, total norm is conserved by self-adjointness; it asserts that the conservation law cannot be written with a finite-range local flux and zero source term when $\alpha\notin2\mathbb N_{>0}$.

---

## 6. Continuum limits and high-frequency instability

### 6.1 Fourier modes and symbols

Let $\mathbb T=\mathbb R/\mathbb Z$ with Fourier modes $e^{2\pi ikx}$, $k\in\mathbb Z$. The continuum spectral fractional Laplacian on $\mathbb T$ is the multiplier
\[
\widehat{\mathcal H_\alpha^{\mathrm{spec}}f}(k)=(2\pi|k|)^\alpha\widehat f(k),
\]
while the one-sided continuum GL multiplier is
\[
\widehat{\mathcal H_\alpha^{\mathrm{GL}}f}(k)=(-2\pi i k)^\alpha\widehat f(k),
\]
with the principal branch; for $k>0$ this is $(2\pi k)^\alpha e^{-i\pi\alpha/2}$, and for $k<0$ it is its conjugate. We use the convention that $\Delta$ is the negative Laplacian, with Fourier symbol $-(2\pi k)^2$, so that $-\Delta$ is positive with symbol $+(2\pi k)^2$. At $\alpha=2$ the spectral multiplier is $+(2\pi k)^2$ (the operator $-\Delta$), while the one-sided GL multiplier is $(-2\pi i k)^2=-(2\pi k)^2$ (the operator $\Delta=-(-\Delta)$).

On the $N$-cycle, the normalized Fourier vectors
\[
v_{N,k}(n):=N^{-1/2}e^{2\pi i k n/N}
\]
are orthonormal whenever the residues $k\bmod N$ are distinct, in particular for $N>2|k|$. In this section we set $\kappa_\alpha=1$ and $h=1/N$; thus $H_{N,\alpha}^{\mathrm{spec}}=N^\alpha L_N^{(\alpha)}$ and $H_{N,\alpha}^{\mathrm{GL}}=N^\alpha A_{N,\alpha}$, and physical factors are restored by multiplying by $\kappa_\alpha$.

### Theorem 6.1 (fixed-mode continuum convergence)

Let $\alpha>0$ and fix a finite integer band $|k|\le K$. For $N>2K$:

\[
N^\alpha L_N^{(\alpha)}v_{N,k}
=N^\alpha\bigl(2\sin(\pi|k|/N)\bigr)^\alpha v_{N,k}
\longrightarrow (2\pi|k|)^\alpha v_{N,k}
=\mathcal H_\alpha^{\mathrm{spec}}v_{N,k},
\]
with error $O(N^{-2})$ in the eigenvalue, and
\[
N^\alpha A_{N,\alpha}v_{N,k}
=N^\alpha(1-e^{2\pi ik/N})^\alpha v_{N,k}
\longrightarrow (-2\pi i k)^\alpha v_{N,k}
=\mathcal H_\alpha^{\mathrm{GL}}v_{N,k},
\]
with error $O(N^{-1})$ in the complex eigenvalue. Consequently, on every fixed finite-band trigonometric polynomial subspace, the spectral and GL propagators converge coefficientwise (with the natural identification of Fourier modes) to the corresponding continuum propagators. In particular, the physical spectral operator $H_{N,\alpha}^{\mathrm{spec}}$ has the correct continuum limit $\kappa_\alpha(-\Delta)^{\alpha/2}$ on torus Fourier modes.

Moreover, the continuum one-sided multiplier $\mathcal H_\alpha^{\mathrm{GL}}$ is self-adjoint on $\mathbb T$ if and only if $\alpha$ is an even positive integer. Indeed, for $k>0$ the multiplier is real exactly when $\sin(\pi\alpha/2)=0$, i.e. $\alpha\in2\mathbb N_{>0}$; when $\alpha=2m$ it is the real symbol $(-1)^m(2\pi k)^{2m}$, corresponding to the multiplier operator $(-1)^m(-\Delta)^m$, where $-\Delta$ is positive with symbol $(2\pi k)^2$; in particular for $m=1$ (i.e. $\alpha=2$) this is $\Delta=-(-\Delta)$.

**Proof.** For fixed $k$ and $N>2|k|$, the discrete mode $v_{N,k}$ is $e^{2\pi ikn/N}/\sqrt N$, on which $S$ acts by $e^{2\pi ik/N}$; the symbol formulas of Theorems 2.1 and 3.1 give the displayed eigenvalues. The asymptotics follow from
\[
N\sin(\pi|k|/N)=\pi|k|+O(N^{-2}),\qquad
N(1-e^{2\pi ik/N})=-2\pi i k+O(N^{-1}).
\]
On a finite-dimensional band space, entrywise convergence of the generator matrices gives convergence of all matrix exponential functions (or directly termwise in the Fourier basis). The reality criterion for the continuum GL symbol is immediate from the explicit phase. $\square$

### Proposition 6.2 (high-frequency instability of the physical GL discretization)

Fix $\alpha>0$ and set
\[
\mu_{N,\alpha}:=\max_{0\le j\le N-1}\operatorname{Im}\big(1-e^{2\pi ij/N}\big)^\alpha,
\qquad
\mu_\alpha:=\max_{\theta\in[0,2\pi]}\operatorname{Im}\big(1-e^{i\theta}\big)^\alpha .
\]
Then $\mu_\alpha>0$ and
\[
\mu_{N,\alpha}\longrightarrow\mu_\alpha\qquad(N\to\infty).
\]
For the physical GL Hamiltonian $H_{N,\alpha}^{\mathrm{GL}}=\kappa_\alpha N^\alpha A_{N,\alpha}$ (lattice spacing $h=1/N$) and every $t\ne0$,
\[
\big\|e^{-itH_{N,\alpha}^{\mathrm{GL}}/\hbar}\big\|_{2\to2}
=\exp\!\Big(\frac{|t|\kappa_\alpha N^\alpha\mu_{N,\alpha}}{\hbar}\Big)
\longrightarrow\infty\qquad(N\to\infty)
\]
for all sufficiently large $N$ (in particular for every fixed $\alpha>0$, since $N$ then cannot divide $\alpha$ in the arithmetic exceptional set of Theorem 3.2). Thus the physical one-sided GL discretization is exponentially unstable even when the formal continuum limit is self-adjoint, e.g. at $\alpha=2$ where the continuum GL limit has symbol $-(2\pi k)^2$ and is the operator $\Delta=-(-\Delta)$, the negative of the positive spectral operator $-\Delta$.

For $\alpha=2$, the continuous maximum is explicit:
\[
\mu_2=\max_{\theta\in[0,2\pi]}\operatorname{Im}(1-e^{i\theta})^2
=\max_{\theta\in[\pi,2\pi]}2|\sin\theta|(1-\cos\theta)
=\frac{3\sqrt3}{2},
\]
attained at $\theta=4\pi/3$; hence $\mu_{N,2}=3\sqrt3/2$ whenever $3\mid N$, and $N^2\mu_{N,2}\to\infty$ at rate $\Theta(N^2)$.

**Proof.** The function $g_\alpha(\theta):=\operatorname{Im}(1-e^{i\theta})^\alpha=(2\sin(\theta/2))^\alpha\sin(\alpha(\theta-\pi)/2)$ is continuous on $[0,2\pi]$, vanishes at $0$, and is not identically zero for $\alpha>0$. Since $g_\alpha(2\pi-\theta)=-g_\alpha(\theta)$ by conjugate symmetry, it takes a positive value somewhere; hence its maximum $\mu_\alpha$ is strictly positive. The uniform grid $\{2\pi j/N\}$ becomes dense in $[0,2\pi]$ as $N\to\infty$, so the maximum over grid points converges to the continuous maximum. The norm of the exponential is exact by Theorem 3.4, and $N^\alpha\mu_{N,\alpha}\to\infty$ because $\mu_\alpha>0$ and $\alpha>0$. For $\alpha=2$,
\[
\operatorname{Im}(1-e^{i\theta})^2
=-2\sin\theta+\sin2\theta
=2\sin\theta(\cos\theta-1),
\]
which is nonnegative on $[\pi,2\pi]$; maximizing $2|\sin\theta|(1-\cos\theta)$ gives $\cos\theta=-1/2$, value $2(\sqrt3/2)(3/2)=3\sqrt3/2$. $\square$

**Interpretation.** Theorem 6.1 says that the one-sided GL operator converges to the continuum one-sided fractional derivative on low Fourier modes, and at even integer orders that continuum operator is self-adjoint. Proposition 6.2 shows that this convergence is not enough for a stable quantum discretization: at high frequencies the one-sided GL symbol has a nonzero imaginary part of order $O(1)$, and the physical scaling $N^\alpha$ turns it into an exponential growth rate growing as $N^\alpha$. The spectral fractional Laplacian avoids this problem because its symbol $(2\sin(\pi j/N))^\alpha$ is nonnegative for every $j$, so every eigenvalue of $H_{N,\alpha}^{\mathrm{spec}}$ is real.

---

## 7. Computational verification

The script `verify_m7.py` (using NumPy and SciPy) was run and its full output stored in `verification_output.txt`. All assertions passed. The checks are:

1. **Symbol and wrapped series:** for $N=3,4,5,6$ and exact/truncated orders $\alpha=1,2,1.3,1.5,2.5$, the matrix constructed from wrapped binomial coefficients agrees with the DFT-diagonalized symbol matrix to the expected truncation error (e.g. $10^{-15}$ for $\alpha=1,2$; $1.8\times10^{-8}$ for $\alpha=1.3$ with $K=3\times10^5$ terms, matching the $K^{-\alpha}$ tail).
2. **Unitarity threshold:** scanning $N=2,\dots,8$ and several orders confirms $\max_j|\operatorname{Im}a_j|=0$ (to roundoff relative precision) exactly at the arithmetic thresholds of Theorem 3.2, and is nonzero elsewhere.
3. **Exact growth formulas:** numerical maxima for $N=3$ and $N=4$ match $3^{\alpha/2}|\sin(\pi\alpha/6)|$ and $2^{\alpha/2}|\sin(\pi\alpha/4)|$ to within $2.1\times10^{-14}$.
4. **Propagation norms:** matrix exponentials for $N=3,4,5$ confirm $\|e^{-itL_N^{(\alpha)}}\|=1$ and $\|e^{-itA_{N,\alpha}}\|=e^{t\mu_{N,\alpha}}$ to machine precision at $t=0.7$; $L_N^{(2)}=L_N$ is verified.
5. **Two-site identity:** $A_{2,\alpha}=2^{\alpha-1}(I-S)$ is verified to roundoff for $\alpha=0.5,1,1.7,2,5$.
6. **Finite path:** eigenvalues all equal $1$, $\|[T,T^*]\|>0$, and $\|e^{-itT}e_0\|$ follows the exact $\alpha=1$ sum formula; for larger $|t|$ the leading polynomial term dominates as proved.
7. **Continuity obstruction:** Fourier coefficients of $E_\alpha(\theta+\pi)-E_\alpha(\theta)$ on a $4096$-point grid are concentrated on at most two modes for $\alpha=2,4$ (finite trigonometric polynomials), whereas for $\alpha=0.5,0.7,1,1.3,1.5,2.5,3$ they populate hundreds/thousands of modes (not a finite trigonometric polynomial).
8. **Continuum convergence:** for fixed $k=1$ and $\alpha=0.7,1.5,2,2.5$, the spectral symbol error decays as $O(N^{-2})$ and the GL symbol error as $O(N^{-1})$ as $N=16,64,256,1024$ grows, confirming Theorem 6.1.
9. **High-frequency growth:** for $\alpha=2$ and $N=3,6,12,24,48$, the computed $\mu_{N,2}$ equals $3\sqrt3/2$ and $N^2\mu_{N,2}$ grows quadratically, confirming Proposition 6.2.
10. **Probability rate:** a finite-difference derivative of $\|\psi(t)\|^2$ for a random state at $N=5,\alpha=1$ agrees with $2\operatorname{Im}\langle\psi,A\psi\rangle$ and with the Fourier formula $(2/N)\sum_j|\widehat\psi_j|^2\operatorname{Im}a_j$ to $10^{-9}$.

---

## 8. Open points and limitations

1. **General graphs.** The spectral construction $L^{(\alpha)}=L^{\alpha/2}$ is self-adjoint and unitary on any finite graph for every $\alpha>0$. The present report analyzes the cycle (where circulant diagonalization gives exact symbols) and a path (where truncation gives a Jordan block). A classification of when a *local* finite-difference fractional operator on a general graph can be self-adjoint, and sharp thresholds for its unitarity, remains to be worked out.
2. **Local continuity currents for finite cycles.** We proved the clean no-go theorem on the infinite lattice $\mathbb Z$. A finite-cycle version with a stencil range $R$ and $N$ large compared with $R$ should follow by a discrete Fourier interpolation argument, but the exact aliasing threshold needs a separate careful statement; we did not include it as a theorem here.
3. **Fractional flux with nonlocal kernel.** The theorem rules out finite-range quadratic local currents, not nonlocal or fractional-order currents. Giving an exact nonlocal flux representation and its minimal kernel for the cycle could be a useful complement.
4. **Positivity in imaginary time.** For $0<\alpha\le2$, the spectral fractional Laplacian is a Bernstein-type generator on the cycle and $e^{-tL_N^{(\alpha)}}$ should be entrywise positive; for $\alpha>2$ this can fail. We did not prove the full order threshold for positivity of the imaginary-time semigroup.
5. **Potentials and nonlinearities.** The report treats free translation-invariant finite-dimensional models. Adding a diagonal potential $V$ destroys circulant normal structure in general; the interplay between self-adjoint $L_N^{(\alpha)}+V$ (still unitary) and one-sided GL plus potential (non-normal) is left for further study.
6. **Numerical thresholds.** The verification of the wrapped-series identity for $0<\alpha<1$ is slow because of the $k^{-\alpha-1}$ tail; our numerical check used $\alpha\ge1.3$ for the series and exact proof covers all $\alpha>0$. A tail-accelerated summation would give machine-precision checks for all orders.

---

*All numbered statements in this report are mathematical statements about the explicitly defined finite-dimensional or lattice operators; no physical replacement for standard quantum mechanics and no literature priority is claimed.*
