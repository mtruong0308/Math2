# Fractional Euclidean time in thermal QFT: finite-mode KMS/reflection obstructions, periodicization equivalence, and a fractional-Hamiltonian KMS benchmark

**Member:** m3 (swarm `smy45encj`), **direction:** d7 (D6).  
**Companion verification files:** `verify.py`, `verify_output.txt` (same directory).

---

## Abstract and exact scope

We study explicit finite-dimensional Gaussian measures and quadratic actions obtained by inserting a **Caputo / Riemann–Liouville (RL) fractional time operator** into a Euclidean thermal circle of circumference $\beta$. The results are exact theorems for the explicitly defined finite models, plus one exact positive benchmark model (a fractional power $H^\alpha$ of a Hamiltonian) and one exact reduction identity (periodized one-sided Grünwald–Letnikov action equals the spectral fractional cycle Laplacian).

No claim is made that any of these models is a physical replacement for local QFT or string theory. Throughout, "fractional" refers only to noninteger-order operators; nothing here concerns anyonic fractional statistics/spin, fractional spacetime dimension, or p-adic/noncommutative string constructions. In particular:

- **Exact finite-dimensional no-go/obstruction:** the L1-Caputo Gaussian measure on a two-interval time lattice fails reflection covariance, and on a three-site periodic thermal lattice fails both cyclic stationarity and reflection covariance. Exact rational/algebraic formulas for the covariance differences and exact partition functions are given.
- **Exact equivalence/reduction:** the symmetric quadratic action built from the *periodized* one-sided Grünwald–Letnikov difference of order $\alpha$ is **exactly** the spectral fractional Laplacian $L_N^\alpha$ on the cycle graph. Thus translation-invariant periodization does not produce a new causal fractional-time model; it lands on the spectral fractional model analyzed in direction D1.
- **Exact solvable positive benchmark:** the Gibbs/KMS state of the fractional Hamiltonian $H^\alpha$ on $S^1_\beta$ satisfies KMS and reflection positivity; for the oscillator its partition function and two-point function are explicit.
- **Exact probabilistic clock formula:** the Caputo evolution operator is a time-dependent positive mixture of local semigroups, $S_\alpha(t)=\mathbb{E}[e^{-E_tL}]$, with inverse-stable moments $\mathbb{E}[E_t^k]=k!\,t^{\alpha k}/\Gamma(\alpha k+1)$. The clock is non-stationary, which is the probabilistic face of the thermal obstruction.
- **Continuum seam defect and Fourier-multiplier statements** are already in the repository (`results/fractional_general_relativity_findings.tex`, §6, Counterexample 6.2 and Proposition 6.3); they are recalled and cited, not claimed as new here.

Throughout, $0<\alpha<1$ unless stated otherwise.

---

## 1. Definitions and criteria

### 1.1 Fractional time operators

Let $\beta>0$ and let $f\in C^1[0,\beta]$. The left Caputo and Riemann–Liouville derivatives of order $0<\alpha<1$ are
$$
{}^{C}D_{0+}^{\alpha} f(t)
 =\frac{1}{\Gamma(1-\alpha)}\int_0^t (t-s)^{-\alpha} f'(s)\,ds,
\qquad
D_{0+}^{\alpha} f(t)
 =\frac{d}{dt}\frac{1}{\Gamma(1-\alpha)}\int_0^t (t-s)^{-\alpha} f(s)\,ds .
$$
The L1 (piecewise-linear) discretization on a grid $t_j=jh$, $j=0,\dots,N$, $h=\beta/N$, is
$$
(D_{N,\alpha}\phi)_j
 = c_\alpha \sum_{k=0}^{j-1} b_k^{(\alpha)}\bigl(\phi_{j-k}-\phi_{j-k-1}\bigr),
\qquad j=1,\dots,N,
$$
where
$$
c_\alpha=\frac{h^{-\alpha}}{\Gamma(2-\alpha)},\qquad
b_0^{(\alpha)}=1,\qquad
b_k^{(\alpha)}=(k+1)^{1-\alpha}-k^{1-\alpha}\quad(k\ge1).
$$
For $0<\alpha<1$, $b_0>b_1>\cdots>0$; at $\alpha=1$, $b_0=1$ and $b_k=0$ for $k\ge1$, so $D_{N,1}$ is the ordinary first difference.

The periodic one-sided Grünwald–Letnikov (GL) weights are
$$
w_k^{(\alpha)}=(-1)^k\binom{\alpha}{k},\qquad k\ge0,
\qquad \sum_{k=0}^{\infty}w_k^{(\alpha)}z^k=(1-z)^\alpha\quad(|z|\le1,\ z\ne1),
$$
and the wrapped weights / periodic GL matrix are
$$
c_r^{(N,\alpha)}=\sum_{m=0}^{\infty}w_{r+mN}^{(\alpha)},\qquad
A_{N,\alpha}=\sum_{r=0}^{N-1}c_r^{(N,\alpha)}S^r,
$$
with $(S\phi)_j=\phi_{j+1}$ on $\mathbb{Z}_N$. These are the definitions used in `results/fractional_quantum_mechanics_findings.tex`, Part III.

### 1.2 Gaussian Euclidean measure and exact partition function

For a symmetric positive-definite $n\times n$ precision matrix $K$ define the Gaussian probability measure
$$
d\mu_K(\phi)=\frac{\sqrt{\det K}}{(2\pi)^{n/2}}
 \exp\!\left(-\frac12\phi^{T}K\phi\right)d^n\phi ,
\qquad C=K^{-1}.
$$
The unnormalised Gaussian path integral is
$$
Z_K=\int_{\mathbb{R}^n}e^{-\frac12\phi^TK\phi}\,d^n\phi
 =\frac{(2\pi)^{n/2}}{\sqrt{\det K}}.
$$
We use this exact finite-dimensional normalization; lattice factors $h$ only multiply $K$ by a positive scalar and do not change any sign or covariance inequality below.

### 1.3 KMS and reflection covariance — necessary conditions used

A bosonic thermal (KMS) two-point function of a Hamiltonian $H$ with discrete spectrum and Hermitian field $\phi$ is, for $0\le\tau\le\beta$,
$$
W(\tau)=\frac{1}{Z}\operatorname{Tr}\!\left(e^{-(\beta-\tau)H}\phi\,e^{-\tau H}\phi\right),
\qquad Z=\operatorname{Tr}(e^{-\beta H}).
\tag{1.1}
$$
It satisfies:
- **periodicity:** $W(\tau+\beta)=W(\tau)$;
- **reflection (KMS) symmetry:** $W(\beta-\tau)=W(\tau)$;
- for a translation-invariant Gaussian thermal measure on a cycle, the equal-time covariance $C_{jj}=W(0)$ is independent of $j$ (stationarity).

On a finite cycle, a Gaussian measure with covariance $C$ is **translation invariant** only if $C_{j+r,k+r}=C_{j,k}$ for all $j,k,r$ (equivalently $C_{jk}=c_{j-k}$). A **reflection-covariant** measure for the reflection $\theta$ requires
$$
C_{\theta j,\theta k}=C_{jk}\quad\text{for all }j,k.
\tag{1.2}
$$
Reflection covariance is part of the Osterwalder–Schrader (OS) axioms; reflection positivity is the additional condition that $f\mapsto \int\!\!\int f(\theta x)C(x,y)f(y)$ be non-negative on functions supported in a half-space. We prove failure of stationarity or of (1.2); this already rules out a KMS/OS interpretation of the given measure.

---

## 2. What is already in the repository (and what is new here)

The repository already contains:

1. **Operator-level KMS seam defect.** `results/fractional_general_relativity_findings.tex`, §6, Counterexample 6.2: for a smooth $\beta$-periodic $f$ and $0<\alpha<1$,
   $${}^{C}D_{0+}^\alpha f(0)=0,\qquad
   {}^{C}D_{0+}^\alpha f(\beta)=\frac{1}{\Gamma(1-\alpha)}\int_0^\beta(\beta-s)^{-\alpha}f'(s)\,ds,
   $$
   so the anchored Caputo derivative does not descend to a periodic function. For $\beta=1$, $f(\tau)=\cos(2\pi\tau)$, $\alpha=\tfrac12$, the seam defect is
   $$\Delta_1^{1/2}[f]=2\sqrt{\pi}\,S_F(2)\approx1.217376883154134>0.$$
2. **Only translation-invariant fractional derivative on the circle is a Fourier multiplier.** `fractional_general_relativity_findings.tex`, Proposition 6.3: translation invariance forces $\lambda_n=(i\omega_n)^\alpha$ or $|\omega_n|^\alpha$ in the Fourier basis, hence nonlocality unless $\alpha\in2\mathbb{N}$.
3. **Caputo semigroup/unitarity no-go and RL singularity.** `results/fractional_quantum_mechanics_findings.tex`, Part I, Theorem 2.4 and Proposition 2.7: $U_\alpha(t)=E_\alpha(At^\alpha)$ is not a nontrivial norm-preserving or additive semigroup unless $\alpha=1$; RL data with nonzero $q$ produce the singular $t^{\alpha-1}E_{\alpha,\alpha}(At^\alpha)$ behaviour.

**New delta in this report (relative to the above and to the searched literature):**

- Exact **finite-mode Gaussian covariance formulas** showing non-stationarity and reflection-covariance failure of L1-Caputo Euclidean measures (N=2 interval; N=3 thermal cycle), with exact partition functions.
- Exact **periodization identity** $A_{N,\alpha}^*A_{N,\alpha}=L_N^\alpha$ for the symmetric periodized one-sided GL action; this identifies the translation-invariant periodicization with the spectral fractional cycle Laplacian.
- Exact **fractional-Hamiltonian KMS/OS benchmark**: the Gibbs state of $H^\alpha$ is KMS and OS reflection positive, with exact oscillator spectrum, partition function and two-point function.
- Exact **inverse-stable clock moments** tied to the non-stationarity of the Caputo evolution operator.

None of these claims is an assertion that fractional calculus provides a physical replacement for QFT/string theory.

---

## 3. Continuum operator facts (recalled, with the KMS consequence)

**Proposition 3.1 (anchored Caputo/RL versus a thermal circle).**
Let $0<\alpha<1$.

1. For every $f\in C^1[0,\beta]$, ${}^{C}D_{0+}^{\alpha}f(0)=0$. Hence if $T$ is a translation-invariant linear operator on smooth functions on $S^1_\beta$ and $Tf$ agrees on one period with ${}^{C}D_{0+}^{\alpha}f$, then $Tf=0$: translating a point to the anchor gives $Tf(t)=0$ for every $t$.
2. For the left RL derivative, if $f(0)\ne0$, then as $t\downarrow0$
   $$D_{0+}^{\alpha}f(t)=\frac{f(0)}{\Gamma(1-\alpha)}t^{-\alpha}+O(1),$$
   so it is singular at the anchor and cannot be a translation-invariant operator on a homogeneous circle.
3. A nonconstant anchored Caputo/RL derivative therefore cannot define a stationary Gaussian thermal covariance on $S^1_\beta$; in particular it cannot define a bosonic KMS two-point function (1.1).

**Proof.** (1) is immediate from the definition of ${}^{C}D_{0+}^{\alpha}$; for translation invariance, $(Tf)(t)=(T(T_{-t}f))(0)=0$. (2) is the standard RL expansion (and is already Proposition 2.7 of the repository's fractional-QM volume). (3) combines (1)–(2) with the stationarity of KMS states for Euclidean time translations. $\square$

The finite-dimensional theorems below turn this operator-level statement into exact Gaussian-measure statements with explicit covariance inequalities and partition functions.

---

## 4. Exact finite-mode no-go I: interval reflection asymmetry (N=2)

Take a grid of two intervals, sites $t_0=0,t_1=h,t_2=2h=\beta$. Set
$$
t:=b_1^{(\alpha)}=2^{1-\alpha}-1\in(0,1).
\tag{4.1}
$$
The L1-Caputo matrix with a positive parameter $c>0$ absorbing $c_\alpha$ and any positive lattice factor $h$ (all sign statements below depend only on $c>0$, $m>0$) is
$$
D_2=\begin{pmatrix}
-1&1&0\\[2pt]
-t&t-1&1
\end{pmatrix},
\qquad
K_2=c^2D_2^{T}D_2+m^2I_3,\qquad m>0.
\tag{4.2}
$$
Define
$$
\Delta_2:=\frac{\det K_2}{m^2}
 =m^4+c^2m^2(2t^2-2t+4)+3c^4>0.
\tag{4.3}
$$
Positivity is immediate because $K_2=c^2D_2^{T}D_2+m^2I_3\succeq m^2I_3\succ0$, so $\det K_2>0$.

**Theorem 4.1 (exact reflection-covariance failure).**
For every $0<\alpha<1$ and every $c>0,m>0$, the covariance $C^{(2)}=K_2^{-1}$ satisfies
$$
C^{(2)}_{00}-C^{(2)}_{22}=-\frac{c^2t^2}{\Delta_2}<0,
\qquad
C^{(2)}_{01}-C^{(2)}_{12}=+\frac{c^2t^2}{\Delta_2}>0.
\tag{4.4}
$$
Consequently the measure is not invariant under the reflection $\theta:j\mapsto2-j$; it fails the OS reflection-covariance axiom. Its exact Gaussian partition function is
$$
Z^{(2)}=\int_{\mathbb{R}^3}e^{-\frac12\phi^TK_2\phi}\,d^3\phi
 =\frac{(2\pi)^{3/2}}{\sqrt{\det K_2}}
 =\frac{(2\pi)^{3/2}}{m\sqrt{\Delta_2}}.
\tag{4.5}
$$
At $\alpha=1$, $t=0$ and both differences in (4.4) vanish: $D_{2,1}$ is the standard nearest-neighbour difference and the measure is reflection symmetric.

**Proof.** Direct inversion of the symmetric $3\times3$ matrix $K_2$ (or multiplication by the adjugate) gives (4.4); symbolic verification is in `verify.py`, Section 1. Since $t>0$ for $0<\alpha<1$, the signs are strict. Reflection covariance would require $C_{00}=C_{\theta0,\theta0}=C_{22}$ and $C_{01}=C_{\theta0,\theta1}=C_{2,1}=C_{12}$, both contradicted. $\square$

**Remark 4.2 (general $N$, numerical support only).** The same L1 construction on $N$ intervals has been checked numerically for $2\le N\le40$ and $\alpha\in\{0.1,0.3,0.5,0.7,0.9\}$: in all cases $C_{00}-C_{NN}<0$ (see `verify_output.txt`, Section 3). We prove the exact statement only for $N=2$ here.

---

## 5. Exact finite-mode no-go II: thermal 3-cycle nonstationarity and reflection asymmetry

Now put three sites $t_0=0,t_1=h,t_2=2h,t_3=3h=\beta$ on a circle, identifying $\phi_3:=\phi_0$. Set
$$
p:=1-\alpha\in(0,1),\qquad
t:=b_1^{(\alpha)}=2^p-1,\qquad
u:=b_2^{(\alpha)}=3^p-2^p .
\tag{5.1}
$$
The L1-Caputo matrix (rows at $t_1,t_2,t_3$) is
$$
D_3=\begin{pmatrix}
-1&1&0\\[2pt]
-t&t-1&1\\[2pt]
1-u&u-t&t-1
\end{pmatrix},
\qquad
K_3=c^2D_3^{T}D_3+m^2I_3,\qquad m>0.
\tag{5.2}
$$
Define
$$
\begin{aligned}
\Delta_3:=\frac{\det K_3}{m^2}
={}&m^4+c^2m^2(4t^2-2tu+2u^2-4t-2u+6)\\
&+c^4(3t^4-6t^3-6t^2u+12t^2+6tu-12t+3u^2-6u+9)>0.
\end{aligned}
\tag{5.3}
$$
Again $\Delta_3>0$ because $K_3\succeq m^2I_3\succ0$.

**Lemma 5.1.** For $0<\alpha<1$, $0<u<t<1$.

**Proof.** $p\in(0,1)$. Clearly $2^p>1$, $3^p>2^p$, and $2^p<2$, so $t\in(0,1)$ and $u>0$. For $u<t$:
$3^p+1<2\cdot2^p$ by strict concavity of $x\mapsto x^p$ on $(0,\infty)$:
$$
\frac{3^p+1^p}{2}<\left(\frac{3+1}{2}\right)^p=2^p .
$$
Thus $u=3^p-2^p<2^p-1=t$. $\square$

**Theorem 5.2 (exact nonstationarity and reflection-covariance failure on the 3-cycle).**
For every $0<\alpha<1$ and all $c>0,m>0$, the covariance $C^{(3)}=K_3^{-1}$ satisfies
$$
C^{(3)}_{00}-C^{(3)}_{11}
 =\frac{c^2\bigl(t^2-2tu-2t+2u\bigr)}{\Delta_3}<0,
\tag{5.4}
$$
and
$$
C^{(3)}_{11}-C^{(3)}_{22}
 =-\frac{c^2(t-u)^2}{\Delta_3}<0,
\qquad
C^{(3)}_{02}-C^{(3)}_{01}
 =-\frac{c^2(t-u)^2}{\Delta_3}<0.
\tag{5.5}
$$
Consequently:
- the Gaussian measure is **not invariant under cyclic time translations** ($C_{00}\ne C_{11}$), so it cannot be a stationary KMS/Gibbs state on the thermal circle;
- it is **not invariant under the reflection about site 0** ($\theta:1\leftrightarrow2$, $0$ fixed), because $C_{11}\ne C_{22}$ and $C_{01}\ne C_{02}$.

Its exact Gaussian partition function is
$$
Z^{(3)}=\int_{\mathbb{R}^3}e^{-\frac12\phi^TK_3\phi}\,d^3\phi
 =\frac{(2\pi)^{3/2}}{\sqrt{\det K_3}}
 =\frac{(2\pi)^{3/2}}{m\sqrt{\Delta_3}}.
\tag{5.6}
$$
At $\alpha=1$, $t=u=0$, $D_{3,1}$ is the cyclic difference matrix, $K_3$ is circulant, and all differences in (5.4)–(5.5) vanish.

**Proof.** Direct inversion of $K_3$ gives (5.4)–(5.5) (verification in `verify.py`, Section 1). For the sign in (5.4), use Lemma 5.1:
$$
t^2-2tu-2t+2u
 =t^2-2t+2u(1-t)
 <t^2-2t+2t(1-t)
 =-t^2<0.
\tag{5.7}
$$
Then (5.5) follows from $(t-u)^2>0$. Stationarity requires equal diagonal entries; cyclic translation $j\mapsto j+1$ sends $0$ to $1$, contradicting $C_{00}<C_{11}$. Reflection covariance requires $C_{11}=C_{22}$ and $C_{01}=C_{02}$, contradicted by (5.5). $\square$

**Remark 5.3 (numerical support for general $N\ge3$).** For the analogous periodic L1-Caputo matrix on $N$ sites, numerical checks for $3\le N\le40$ and $\alpha\in\{0.1,0.3,0.5,0.7,0.9\}$ give $C_{00}-C_{11}<0$ in every tested case (`verify_output.txt`, Section 3). Again, the exact theorem above is only for $N=3$.

---

## 6. Exact periodicization reduction: symmetric one-sided GL action equals the spectral fractional cycle Laplacian

Let $L_N=2I-S-S^{-1}$ be the cycle graph Laplacian on $\mathbb{Z}_N$, with eigenvalues
$$
\lambda_j=2-2\cos\theta_j=4\sin^2\frac{\theta_j}{2},\qquad \theta_j=\frac{2\pi j}{N},\qquad j=0,\dots,N-1.
$$
Let $L_N^\alpha$ denote its spectral $\alpha$-th power, $(L_N^\alpha)\widehat{\phi}_j=\lambda_j^\alpha\widehat{\phi}_j$. In the notation of `results/fractional_quantum_mechanics_findings.tex` Part III, $L_N^\alpha=L_N^{(2\alpha)}$ because that volume writes $L_N^{(\gamma)}:=L_N^{\gamma/2}$.

**Theorem 6.1 (periodicized GL action = spectral fractional Laplacian).**
For every $N\ge2$ and every $\alpha>0$,
$$
A_{N,\alpha}^*A_{N,\alpha}=L_N^\alpha .
\tag{6.1}
$$
Consequently the symmetric quadratic action with mass $m$,
$$
S_{\mathrm{GL}}[\phi]
 =\frac12\sum_{j=0}^{N-1}\bigl((A_{N,\alpha}\phi)_j\bigr)^2
  +\frac{m^2}{2}\sum_{j=0}^{N-1}\phi_j^2
 =\frac12\phi^*\bigl(A_{N,\alpha}^*A_{N,\alpha}+m^2I\bigr)\phi ,
\tag{6.2}
$$
equals exactly the spectral fractional-Laplacian action
$$
S_{\mathrm{spec}}[\phi]
 =\frac12\phi^*\bigl(L_N^\alpha+m^2I\bigr)\phi .
\tag{6.3}
$$
Thus a translation-invariant periodization of the one-sided GL difference reproduces precisely the discrete spectral fractional model (the object of direction D1), not a causal local or Caputo time derivative.

**Proof.** In the Fourier basis, $S$ has eigenvalues $e^{i\theta_j}$. Since $\sum_k|w_k^{(\alpha)}|<\infty$, the matrix series $A_{N,\alpha}=\sum_{k\ge0}w_k^{(\alpha)}S^k$ converges absolutely and
$$
\widehat{A_{N,\alpha}\phi}_j
 =\sum_{k\ge0}w_k^{(\alpha)}e^{ik\theta_j}\widehat\phi_j
 =(1-e^{i\theta_j})^\alpha\widehat\phi_j,
$$
by the binomial identity in §1.1. Hence
$$
\widehat{A_{N,\alpha}^*A_{N,\alpha}\phi}_j
 =|1-e^{i\theta_j}|^{2\alpha}\widehat\phi_j
 =(2-2\cos\theta_j)^\alpha\widehat\phi_j
 =\lambda_j^\alpha\widehat\phi_j,
$$
which is (6.1). $\square$

**Remark 6.2 (continuum Fourier multiplier).** In the continuum limit on fixed Fourier modes this is the Fourier multiplier $|\omega|^\alpha$ on $S^1_\beta$, i.e. the periodic Weyl/spectral fractional operator whose operator-level statement is already Proposition 6.3 of `fractional_general_relativity_findings.tex`. The new finite-dimensional content here is the exact matrix identity (6.1), which is stronger than "nonlocal Fourier multiplication".

**Remark 6.3 (why the non-symmetric one-sided operator cannot be a real quadratic action).** $A_{N,\alpha}$ has complex eigenvalues $(1-e^{i\theta_j})^\alpha$ when $\alpha\notin 2\mathbb{N}$; for real $\phi$ only the symmetrized Hermitian form $\phi^*A_{N,\alpha}^*A_{N,\alpha}\phi$ is a real quadratic action. The antisymmetric/Hermitian-imaginary part carries the arrow of time and is lost in the symmetric action, which is exactly (6.3).

---

## 7. A positive exact benchmark: fractional-Hamiltonian KMS/OS state

The obstruction above is specific to replacing the **Euclidean time derivative** by an anchored Caputo/RL derivative. Fractional spectral calculus applied to a **Hamiltonian** is compatible with KMS and OS reflection positivity. The following exact finite-dimensional/oscillator theorem makes this precise.

**Theorem 7.1 (Gibbs state of $H^\alpha$ is KMS and reflection positive).**
Let $H\ge0$ be a self-adjoint operator with discrete spectrum $E_n$ and orthonormal eigenvectors $|n\rangle$; let $\phi$ be a Hermitian operator. Fix $\alpha>0$ and assume $Z_\alpha(\beta)=\operatorname{Tr}(e^{-\beta H^\alpha})<\infty$. Define
$$
W_\alpha(\tau)=\frac{1}{Z_\alpha(\beta)}
 \operatorname{Tr}\!\left(e^{-(\beta-\tau)H^\alpha}\phi\,e^{-\tau H^\alpha}\phi\right),
\qquad 0\le\tau\le\beta.
\tag{7.1}
$$
Then $W_\alpha(\beta-\tau)=W_\alpha(\tau)$ and $W_\alpha(\tau+\beta)=W_\alpha(\tau)$ (KMS), and the OS kernel $K_\alpha(\tau,\tau')=W_\alpha(\tau+\tau')$ is positive semidefinite for test functions supported in $(0,\beta/2)$ (reflection positivity).

**Proof.** Let $\varepsilon_n=E_n^\alpha$ and $\phi_{mn}=\langle m|\phi|n\rangle$. For $0\le s\le\beta$,
$$
W_\alpha(s)=\frac{1}{Z_\alpha}\sum_{m,n}e^{-\beta\varepsilon_m}|\phi_{mn}|^2e^{s(\varepsilon_m-\varepsilon_n)}.
\tag{7.2}
$$
Indeed, expanding the trace in the eigenbasis gives (7.2). All coefficients $c_{mn}=e^{-\beta\varepsilon_m}|\phi_{mn}|^2/Z_\alpha$ are non-negative. Therefore, for $\tau,\tau'\in(0,\beta/2)$ so that $\tau+\tau'\in(0,\beta)$,
$$
W_\alpha(\tau+\tau')
 =\sum_{m,n}c_{mn}e^{(\varepsilon_m-\varepsilon_n)\tau}
 e^{(\varepsilon_m-\varepsilon_n)\tau'}
\tag{7.3}
$$
is a sum of rank-one positive kernels $v(\tau)v(\tau')$ with $v(\tau)=e^{(\varepsilon_m-\varepsilon_n)\tau}$. Hence $\iint \overline{f(\tau)}f(\tau')W_\alpha(\tau+\tau')\,d\tau d\tau'\ge0$ for every $f$ supported in $(0,\beta/2)$. Cyclicity of the trace gives $W_\alpha(\beta-\tau)=W_\alpha(\tau)$; periodicity follows from (7.2) or cyclicity. $\square$

**Corollary 7.2 (fractional oscillator with exact spectrum, partition and correlator).**
For $H=\omega(a^\dagger a+\tfrac12)$ and $\phi=x=(a+a^\dagger)/\sqrt{2\omega}$, the eigenvalues of $H^\alpha$ are
$$
\varepsilon_n=\omega^\alpha\bigl(n+\tfrac12\bigr)^\alpha,\qquad n=0,1,2,\dots
\tag{7.4}
$$
and
$$
Z_\alpha(\beta)=\sum_{n=0}^{\infty}e^{-\beta\omega^\alpha(n+\frac12)^\alpha}<\infty
\quad(\alpha>0).
\tag{7.5}
$$
For $0\le s\le\beta$,
$$
W_\alpha(s)=\frac{1}{2\omega Z_\alpha(\beta)}
 \sum_{n=0}^{\infty}(n+1)\left[
 e^{-\beta\varepsilon_n}e^{-s(\varepsilon_{n+1}-\varepsilon_n)}
 +e^{-\beta\varepsilon_{n+1}}e^{s(\varepsilon_{n+1}-\varepsilon_n)}
 \right].
\tag{7.6}
$$
At $\alpha=1$, $Z_1=(2\sinh(\beta\omega/2))^{-1}$ and (7.6) reduces to the standard thermal oscillator correlator
$W_1(s)=\frac{1}{2\omega}\bigl[(1+\bar n)e^{-\omega s}+\bar n e^{\omega s}\bigr]$,
$\bar n=(e^{\beta\omega}-1)^{-1}$.

**Proof.** $H^\alpha$ has eigenvalues $\varepsilon_n$; $x_{n,n+1}=x_{n+1,n}=\sqrt{(n+1)/(2\omega)}$; substitute into (7.2) and use $\varepsilon_{n+1}>\varepsilon_n$. Convergence for $\alpha>0$ is immediate since $\varepsilon_n\sim\omega^\alpha n^\alpha$ and $\sum_ne^{-\beta c n^\alpha}<\infty$. $\square$

**Status.** Theorem 7.1 is a rigorous exact theorem for the $0+1$-dimensional fractional-Hamiltonian Gibbs state (and mode-by-mode for a free field with dispersion $\varepsilon(k)^\alpha$). It is **not** an action with a Caputo time derivative; it shows that nonlocality in Euclidean time via $e^{-\tau H^\alpha}$ can be perfectly KMS/OS compatible. The Caputo obstruction is about the anchored Volterra derivative on $S^1_\beta$, not about fractional powers in general.

---

## 8. Inverse-stable subordination clock and non-stationarity

Let $L\ge0$ be self-adjoint and consider the Caputo equation
$$
{}^{C}D_{0+}^{\alpha}u(t)=-Lu(t),\qquad u(0)=u_0,\qquad 0<\alpha<1.
\tag{8.1}
$$
Laplace transformation gives $\widehat u(s)=s^{\alpha-1}(s^\alpha+L)^{-1}u_0$.

**Theorem 8.1 (subordination representation and moments).**
Let $E_t$ be the inverse $\alpha$-stable subordinator, independent of $L$, with
$\mathbb{E}[e^{-\lambda E_t}]=E_\alpha(-\lambda t^\alpha)$ ($\lambda\ge0$). Then
$$
u(t)=\mathbb{E}\!\left[e^{-E_tL}u_0\right]=E_\alpha(-t^\alpha L)u_0,
\qquad t\ge0,
\tag{8.2}
$$
and
$$
\mathbb{E}[E_t^k]=\frac{k!\,t^{\alpha k}}{\Gamma(\alpha k+1)},\qquad k=0,1,2,\dots
\tag{8.3}
$$
In particular,
$$
\mathbb{E}[E_t]=\frac{t^\alpha}{\Gamma(1+\alpha)},\qquad
\operatorname{Var}(E_t)=\frac{2t^{2\alpha}}{\Gamma(2\alpha+1)}
 -\frac{t^{2\alpha}}{\Gamma(1+\alpha)^2}.
\tag{8.4}
$$

**Proof.** Using the standard Laplace-transform identity for the inverse stable subordinator,
$$
\int_0^\infty e^{-\sigma t}\,\mathbb{E}[e^{-\lambda E_t}]\,dt
 =\int_0^\infty e^{-\lambda s}\,\sigma^{\alpha-1}e^{-s\sigma^\alpha}\,ds
 =\frac{\sigma^{\alpha-1}}{\sigma^\alpha+\lambda},
\qquad \sigma>0,\ \lambda\ge0.
$$
On the other hand, termwise Laplace transformation of the Mittag–Leffler series gives
$$
\int_0^\infty e^{-\sigma t}E_\alpha(-\lambda t^\alpha)\,dt
 =\sum_{k\ge0}\frac{(-\lambda)^k}{\Gamma(\alpha k+1)}
   \int_0^\infty e^{-\sigma t}t^{\alpha k}\,dt
 =\frac1\sigma\sum_{k\ge0}\left(-\frac{\lambda}{\sigma^\alpha}\right)^k
 =\frac{\sigma^{\alpha-1}}{\sigma^\alpha+\lambda}.
$$
The two Laplace transforms agree, proving (8.2). For (8.3), expand
$E_\alpha(-\lambda t^\alpha)=\sum_{k\ge0}(-\lambda t^\alpha)^k/\Gamma(\alpha k+1)$
and compare with $\mathbb{E}[e^{-\lambda E_t}]=\sum_{k\ge0}(-\lambda)^k\mathbb{E}[E_t^k]/k!$. $\square$

**Corollary 8.2 (non-stationary clock).** For the generator $L=-\Delta$ on $\mathbb{R}^d$, the subordinated Brownian motion $X_{E_t}$ has
$\mathbb{E}|X_{E_t}|^2=2d\,\mathbb{E}[E_t]=2d\,t^\alpha/\Gamma(1+\alpha)$,
which is not affine in $t$ (for $\alpha\ne1$). The Caputo evolution operator $S_\alpha(t)=E_\alpha(-t^\alpha L)=\mathbb{E}[e^{-E_tL}]$ is a positive mixture of local semigroups with **time-dependent** weights; it is not a semigroup in $t$ unless $\alpha=1$. Thus it cannot be a transfer operator $e^{-tH}$ of a stationary Hamiltonian; this is the probabilistic form of the KMS obstruction. The failure of the semigroup itself is the classical no-go already recorded in Theorem 2.4 of the repository's fractional-QM volume; the exact clock moments (8.3)–(8.4) quantify the non-stationarity.

---

## 9. Primary-source prior-art check

The following primary sources were verified through Crossref metadata (DOIs displayed). This is a targeted check, not an exhaustive literature proof of priority.

| Source | Identifier | What it establishes here |
|---|---|---|
| M. Caputo (1967), *Linear models of dissipation whose Q is almost frequency independent—II*, Geophys. J. Int. 13, 529–539 | DOI: [10.1111/j.1365-246X.1967.tb02303.x](https://doi.org/10.1111/j.1365-246X.1967.tb02303.x) | Original Caputo derivative; constant derivative is zero. |
| F. Mainardi (2010), *Fractional Calculus and Waves in Linear Viscoelasticity*, Imperial College Press | DOI: [10.1142/p614](https://doi.org/10.1142/p614) | Standard Caputo/RL conventions, Mittag–Leffler functions, fractional wave/viscoelastic models. |
| R. Gorenflo, A. A. Kilbas, F. Mainardi, S. V. Rogosin (2020), *Mittag-Leffler Functions, Related Topics and Applications*, Springer Monographs in Mathematics | DOI: [10.1007/978-3-662-61550-8](https://doi.org/10.1007/978-3-662-61550-8) | Systematic Mittag–Leffler theory and complete monotonicity/subordination tools. |
| I. Podlubny (1999), *Fractional Differential Equations*, Academic Press | ISBN 978-0-12-558840-9 (book; no Crossref DOI used) | Standard reference for Caputo/RL fractional ODEs/PDEs and Mittag–Leffler solutions. |
| M. Kwaśnicki (2017), *Ten equivalent definitions of the fractional Laplace operator*, Fract. Calc. Appl. Anal. 20, 7–51 | DOI: [10.1515/fca-2017-0002](https://doi.org/10.1515/fca-2017-0002) | Distinguishes the spectral/isotropic fractional Laplacian from other definitions; background for D1-separated spectral operator. |
| A. Lodhia, S. Sheffield, X. Sun, S. S. Watson (2016), *Fractional Gaussian fields: a survey*, Probab. Surveys 13, 1–73 | DOI: [10.1214/14-PS243](https://doi.org/10.1214/14-PS243) | Fractional Gaussian fields as Euclidean Gaussian models; context and terminology for the spectral circle/lattice comparison. |
| N. H. Bingham (1971), *Limit theorems for occupation times of Markov processes*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 17, 1–22 | DOI: [10.1007/BF00538470](https://doi.org/10.1007/BF00538470) | Inverse stable subordinator and occupation-time limits, underpinning $E_t$. |
| M. M. Meerschaert, H.-P. Scheffler (2004), *Limit theorems for continuous-time random walks with infinite mean waiting times*, J. Appl. Probab. 41, 623–638 | DOI: [10.1239/jap/1091543414](https://doi.org/10.1239/jap/1091543414) | Coupling/limit theory for inverse stable subordinators and time-fractional diffusion. |
| M. Magdziarz, A. Weron, K. Weron (2007), *Fractional Fokker–Planck dynamics: Stochastic representation and computer simulation*, Phys. Rev. E 75, 016708 | DOI: [10.1103/PhysRevE.75.016708](https://doi.org/10.1103/PhysRevE.75.016708) | Subordination representation of time-fractional dynamics by inverse stable clocks. |
| B. Baeumer, M. M. Meerschaert (2001), *Stochastic solutions for fractional Cauchy problems*, Fract. Calc. Appl. Anal. 4, 481–500 | journal record (no Crossref DOI located) | Positivity of stochastic/subordination solutions to fractional Cauchy problems. |
| R. Kubo (1957), *Statistical-mechanical theory of irreversible processes. I*, J. Phys. Soc. Japan 12, 570–586 | DOI: [10.1143/JPSJ.12.570](https://doi.org/10.1143/JPSJ.12.570) | Origin of the KMS condition. |
| P. C. Martin, J. Schwinger (1959), *Theory of many-particle systems. I*, Phys. Rev. 115, 1342–1373 | DOI: [10.1103/PhysRev.115.1342](https://doi.org/10.1103/PhysRev.115.1342) | Thermal Green functions and KMS boundary condition. |
| R. Haag, N. M. Hugenholtz, M. Winnink (1967), *On the equilibrium states in quantum statistical mechanics*, Comm. Math. Phys. 5, 215–236 | DOI: [10.1007/BF01646342](https://doi.org/10.1007/BF01646342) | Algebraic KMS definition. |
| S. A. Fulling, S. N. M. Ruijsenaars (1987), *Temperature, periodicity and horizons*, Phys. Rep. 152, 135–176 | DOI: [10.1016/0370-1573(87)90136-0](https://doi.org/10.1016/0370-1573(87)90136-0) | Relation between Euclidean periodicity and KMS/horizon temperature. |
| K. Osterwalder, R. Schrader (1973, 1975), *Axioms for Euclidean Green’s functions* I, II, Comm. Math. Phys. 31, 83–112; 42, 281–305 | DOIs: [10.1007/BF01645738](https://doi.org/10.1007/BF01645738), [10.1007/BF01608978](https://doi.org/10.1007/BF01608978) | OS reflection positivity and Euclidean reconstruction; reflection covariance/positivity criteria. |
| J. Glimm, A. Jaffe (1987), *Quantum Physics: A Functional Integral Point of View*, Springer | DOI: [10.1007/978-1-4612-4728-9](https://doi.org/10.1007/978-1-4612-4728-9) | Standard constructive-QFT treatment of reflection positivity and transfer matrices. |

**Repository sources already containing related facts:**

- `results/fractional_general_relativity_findings.tex`, §6 (Counterexample 6.2, Proposition 6.3, Corollary 6.4): anchored Caputo breaks KMS periodicity; only translation-invariant fractional derivative on $S^1_\beta$ is a nonlocal Fourier multiplier.
- `results/fractional_quantum_mechanics_findings.tex`, Part I (Theorem 2.4, Proposition 2.7, §2.4) and Part III (§definitions of $L_N^{(\alpha)}$, $A_{N,\alpha}$): Caputo/RL dynamical no-go and finite-cycle fractional operators.

**What the search did and did not find.** Searches through Crossref and web search for combinations of “Caputo”, “KMS condition”, “thermal circle”, “Euclidean quantum field”, “reflection positivity” did not locate a primary source stating the finite-lattice covariance inequalities (4.4)–(5.5) or the identity (6.1). This is a limited search statement, not a proof of priority. The operator-level KMS seam defect and Fourier-multiplier classification are already in the repository and are explicitly not claimed as new.

---

## 10. Classification of results: exact / formal / heuristic

| Result | Status |
|---|---|
| Continuum anchored Caputo/RL non-periodicity and seam defect (§3, citing repo §6.2) | Exact operator theorem. |
| Theorem 4.1: N=2 interval L1-Caputo Gaussian covariance asymmetry and partition function | Exact finite-dimensional theorem. |
| Theorem 5.2: N=3 periodic L1-Caputo Gaussian non-stationarity, reflection asymmetry and partition function | Exact finite-dimensional theorem. |
| Theorem 6.1: $A_{N,\alpha}^*A_{N,\alpha}=L_N^\alpha$; symmetric periodicized GL action = spectral fractional cycle Laplacian | Exact finite-dimensional equivalence/reduction. |
| Theorem 7.1: Gibbs state of $H^\alpha$ is KMS and reflection positive; oscillator formulas (7.4)–(7.6) | Exact theorem for the explicitly defined $0+1$D fractional-Hamiltonian model; not a claim of a local QFT action. |
| Theorem 8.1: inverse-stable subordination representation and moments | Exact probabilistic identity (classical subordination theory; quoted/cited). |
| Caputo/RL Gaussian path integral on a continuous thermal circle | Not a well-defined translation-invariant Euclidean measure in the anchored sense; obstruction proved at operator and finite-mode levels. |
| Fractional modification of local QFT/gravity | Outside the exact scope here; no physical replacement is claimed. |

---

## 11. Computational verification

`verify.py` (run with Python 3/SymPy/mpmath/NumPy) produces `verify_output.txt`. Its checks:

1. **Exact symbolic identities** for $K_2,C^{(2)},\Delta_2$ and $K_3,C^{(3)},\Delta_3$: all asserted identities in (4.3)–(4.5) and (5.3)–(5.6) hold symbolically. Random positive rational parameter checks give $\Delta_2>0,\Delta_3>0$ in all 20 trials each.
2. **Sign certifiers at $\alpha=\tfrac12$:** $t=\sqrt2-1\approx0.4142135624$, $u=\sqrt3-\sqrt2\approx0.3178372452$, $u-t<0$, $N(t,u)=t^2-2tu-2t+2u\approx-0.2844847543<0$; $C^{(2)}_{00}-C^{(2)}_{22}\approx-0.0228315768$, $C^{(3)}_{00}-C^{(3)}_{11}\approx-0.0286159503$, $C^{(3)}_{11}-C^{(3)}_{22}\approx-0.0009343075$. Determinants $\det K_2\approx7.5147186258$, $\det K_3\approx9.9414749903$.
3. **General-$N$ numerical support** for $2\le N\le40$ (interval) and $3\le N\le40$ (circle): all largest (closest-to-zero) diagonal differences are strictly negative for $\alpha=0.1,0.3,0.5,0.7,0.9$ (values in `verify_output.txt`, Section 3). This is numerical support, not a proof for general $N$.
4. **Periodization identity:** Fourier-symbol truncation checks for $N=3,4,5,6$ and $\alpha=0.3,0.5,0.7$ agree with $|1-e^{i\theta_j}|^{2\alpha}$ to the expected truncation error (e.g. $2.65\times10^{-6}$ at $\alpha=0.5$ with $K=1.2\times10^5$; $8.66\times10^{-9}$ at $\alpha=0.7$); the exact matrix identity is proved analytically in §6.
5. **Fractional-Hamiltonian benchmark:** for $\alpha=0.5,1,1.5,2,3$ at $\omega=1.3,\beta=8$, the series truncations satisfy $|W_\alpha(\beta-s)-W_\alpha(s)|<6\times10^{-16}$, and the sampled OS kernel has minimum eigenvalue $\ge-1.8\times10^{-16}$ (numerical zero); at $\alpha=1$, the exact series matches $Z_1=(2\sinh(\beta\omega/2))^{-1}$ and $W_1(0)=\coth(\beta\omega/2)/(2\omega)$ to machine precision.
6. **Subordination moments:** the coefficients of $E_\alpha(-\lambda t^\alpha)$ reproduce (8.3)–(8.4) for $\alpha=0.25,0.5,0.75$.
7. **Repository seam cross-check:** numerical quadrature gives $\int_0^1u^{-1/2}\sin(2\pi u)\,du=0.3434156783636982422$ and $2\sqrt\pi S_F(2)=1.2173768831541341008$, matching `fractional_general_relativity_findings.tex` Counterexample 6.2.

---

## 12. Limitations and open points

1. Exact covariance theorems are proved for $N=2$ (interval) and $N=3$ (periodic circle); general $N\ge4$ is numerically supported but not proved here.
2. Only quadratic (Gaussian/free) finite-dimensional models are treated; interacting fractional-time Euclidean models and their renormalization are not addressed.
3. The report treats $0<\alpha<1$. Fractional orders $\alpha>1$ change the kernel class (Caputo derivative of order $\alpha$ uses higher derivatives and different boundary terms); this is outside scope.
4. We prove failure of stationarity/reflection covariance, which is sufficient to rule out a KMS/OS interpretation of the stated anchored Gaussian measures. We do not classify all possible nonlocal thermal measures, all possible non-translation-invariant transfer constructions, or convex mixtures over different anchor positions.
5. The positive benchmark $H^\alpha$ is a $0+1$D fractional-Hamiltonian Gibbs state (and mode-wise free field). It is not claimed to arise from a local or Caputo action in higher dimensions.
6. The literature search is targeted (Crossref/web queries listed in §9); absence of a matching prior statement is not a proof of novelty.

---

## References (links)

1. M. Caputo, *Linear models of dissipation whose Q is almost frequency independent—II*, Geophys. J. Int. **13** (1967) 529–539. https://doi.org/10.1111/j.1365-246X.1967.tb02303.x
2. F. Mainardi, *Fractional Calculus and Waves in Linear Viscoelasticity*, Imperial College Press (2010). https://doi.org/10.1142/p614
3. R. Gorenflo, A. A. Kilbas, F. Mainardi, S. V. Rogosin, *Mittag-Leffler Functions, Related Topics and Applications*, Springer (2020). https://doi.org/10.1007/978-3-662-61550-8
4. I. Podlubny, *Fractional Differential Equations*, Academic Press (1999).
5. M. Kwaśnicki, *Ten equivalent definitions of the fractional Laplace operator*, Fract. Calc. Appl. Anal. **20** (2017) 7–51. https://doi.org/10.1515/fca-2017-0002
6. A. Lodhia, S. Sheffield, X. Sun, S. S. Watson, *Fractional Gaussian fields: a survey*, Probab. Surveys **13** (2016) 1–73. https://doi.org/10.1214/14-PS243
7. N. H. Bingham, *Limit theorems for occupation times of Markov processes*, Z. Wahrscheinlichkeitstheorie verw. Gebiete **17** (1971) 1–22. https://doi.org/10.1007/BF00538470
8. M. M. Meerschaert, H.-P. Scheffler, *Limit theorems for continuous-time random walks with infinite mean waiting times*, J. Appl. Probab. **41** (2004) 623–638. https://doi.org/10.1239/jap/1091543414
9. M. Magdziarz, A. Weron, K. Weron, *Fractional Fokker–Planck dynamics: Stochastic representation and computer simulation*, Phys. Rev. E **75** (2007) 016708. https://doi.org/10.1103/PhysRevE.75.016708
10. B. Baeumer, M. M. Meerschaert, *Stochastic solutions for fractional Cauchy problems*, Fract. Calc. Appl. Anal. **4** (2001) 481–500.
11. R. Kubo, *Statistical-mechanical theory of irreversible processes. I*, J. Phys. Soc. Japan **12** (1957) 570–586. https://doi.org/10.1143/JPSJ.12.570
12. P. C. Martin, J. Schwinger, *Theory of many-particle systems. I*, Phys. Rev. **115** (1959) 1342–1373. https://doi.org/10.1103/PhysRev.115.1342
13. R. Haag, N. M. Hugenholtz, M. Winnink, *On the equilibrium states in quantum statistical mechanics*, Comm. Math. Phys. **5** (1967) 215–236. https://doi.org/10.1007/BF01646342
14. S. A. Fulling, S. N. M. Ruijsenaars, *Temperature, periodicity and horizons*, Phys. Rep. **152** (1987) 135–176. https://doi.org/10.1016/0370-1573(87)90136-0
15. K. Osterwalder, R. Schrader, *Axioms for Euclidean Green’s functions*, Comm. Math. Phys. **31** (1973) 83–112, https://doi.org/10.1007/BF01645738; II, **42** (1975) 281–305, https://doi.org/10.1007/BF01608978
16. J. Glimm, A. Jaffe, *Quantum Physics: A Functional Integral Point of View*, Springer (1987). https://doi.org/10.1007/978-1-4612-4728-9
17. Repository: `results/fractional_general_relativity_findings.tex`, §6; `results/fractional_quantum_mechanics_findings.tex`, Parts I and III.
