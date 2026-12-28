# Finite-level and profinite p-adic circles: spectra, heat traces, zeta functions, and Newton polygons

*Swarm `smxveokvc`, direction d2 (member `m2`).  Companion files: `certify.py`, `certify_output.txt` in this directory.  All numerical statements marked "certified" are reproduced by `python3 certify.py`; explicit analytic error bounds are described in §9.*

---

## 0. Summary

Let $p$ be a prime.  The four p-adic circles are
$$
C_n=\mathbb Z/p^n\mathbb Z,\qquad p^{-n}\mathbb Z_p/\mathbb Z_p,\qquad
\mathbb Z_p,\qquad \mathbb Q_p/\mathbb Z_p .
$$
We equip them with their Haar (counting) measures and their Pontryagin duals, derive the exact Fourier/Plancherel formulas, and study the scale-invariant Vladimirov/Taibleson Laplacian $D^\alpha$ ($\alpha>0$) on $\mathbb Z_p$ together with its finite-level compressions $D_n^\alpha$ and the naive cyclic graph Laplacian $\Delta_n$ on $C_{p^n}$.

**Main results proved below.**

1. **Exact spectra and kernels.**  $D^\alpha$ has eigenvalues $0$ (simple) and $p^{\alpha j}$ with multiplicity $\varphi(p^j)=p^j-p^{j-1}$ ($j\ge1$), and an integral representation as a ball Vladimirov operator: $D^\alpha=B^\alpha+I-P_0$, where $B^\alpha$ has eigenvalues $p^{\alpha j}-1$.  The heat kernel and Green kernel are explicit functions of $v_p(x)$ (Theorems 2.2, 3.1, 4.5).
2. **Exact heat trace and log-periodic asymptotics.**  With $H(t)=\operatorname{Tr}e^{-tD^\alpha}$,
   $$
   H(p^{-\alpha}t)=pH(t)-(p-1)(1-e^{-t}),\qquad
   H(t)=t^{-1/\alpha}P(\log_p t)+\sum_{m\ge1}\frac{(-1)^m}{m!}\zeta_D(-m)t^m ,
   $$
   where $P$ is a nonconstant real-analytic $\alpha$-periodic function with explicit Fourier series and positive minimum (Theorem 3.3).  Consequently there is **no constant Weyl law**: $N(\Lambda)/\Lambda^{1/\alpha}$ has limsup $1$ and liminf $1/p$ (Theorem 3.5).  This is certified numerically, including intervals for $\min P,\max P$ (Table 1).
3. **Exact spectral zeta and pole lattice.**  $\zeta_D(s)=(p-1)/(p^{\alpha s}-p)$ is meromorphic with simple poles at $s_k=(1+2\pi i k/\log p)/\alpha$ ($k\in\mathbb Z$), all on $\operatorname{Re}s=1/\alpha$, with equal residues $R=(1-p^{-1})/(\alpha\log p)$, no zeros, and periodicity in $\operatorname{Im}s$.  In particular there is no functional equation (the archimedean one is $s\leftrightarrow1/2-s$) and no unique pole.  The zeta-regularised determinant is $\det_\zeta D^\alpha=p^{\alpha/(p-1)}$ and the regularised Casimir energy ($\alpha=2$) is $-p/(2(p+1))$ (Theorem 4.1).
4. **Finite-level zeta.**  $\zeta_n(s)=\sum_{j=1}^n\varphi(p^j)p^{-\alpha js}$ is entire and **all its zeros lie on the critical line** $\operatorname{Re}s=1/\alpha$; they become dense on the critical line as $n\to\infty$ and pile up at the poles of the limit, where $\zeta_n$ grows linearly (Theorem 4.3).
5. **Ihara and edge zeta.**  For the cycle $C_N$, the Ihara zeta is $Z(u)=(1-u^N)^{-2}$ and the unweighted edge zeta coincides with it; $\tau(C_N)=N$ and the product of nonzero Laplacian eigenvalues is $N^2$.  The profinite limit $n\to\infty$ is trivial on $|u|_p<1$ and has explicit boundary values, with a sharp $p=2$ divergence (Theorem 6.1).  The shifted Newton polygon is explicit: slopes $-1/\varphi(p^a)$ with multiplicity $\varphi(p^a)$ (Theorem 6.3).
6. **Newton polygons.**  For the cycle Laplacian $\Delta_n$, the root valuations are $2/\varphi(p^m)$ with multiplicity $\varphi(p^m)$, $m=1,\dots,n$ (Theorem 6.2).  For the p-adic interpolation of $\zeta_D$ at a prime $\ell\ne p$, the Taylor coefficients are given by Eulerian polynomials, and whenever $B=p^{1-\alpha r}\not\equiv1\pmod\ell$ the first Newton slope is exactly
   $$
   \sigma=v_\ell(c)-\frac1{\ell-1},\qquad c=\alpha m_\ell\log_\ell\langle p\rangle ,
   $$
   with $v_\ell(a_{\ell^k})=\ell^k\sigma+1/(\ell-1)$ exactly (Theorem 7.2).  This also explains the universal "Fermat quotient" slope $1-1/(\ell-1)$ of the note `results/padic_prime_zeta_note.md` for $\alpha=1$ and odd $\ell$, as the minimum over prime bases $p$.  The case $B\equiv1\pmod\ell$ is analysed in Theorem 7.4 (pole inside, on, or outside the unit disc).
7. **Sharp obstructions.**  There is no continuous p-adic radius (the spectrum depends only on $v_p(R)$); the naive cyclic graph Laplacian has Newton slopes $2/\varphi(p^m)$ accumulating at $0$ (its eigenvalues approach the unit circle $|\lambda|_p=1$, and its complex spectrum is $[0,4]$), unlike the eigenvalues $p^{\alpha m}$ of $D^\alpha$ which grow p-adically; the finite-level zetas do not converge $\ell$-adically even though they converge archimedeanly; the heat trace has persistent log-periodic oscillations rather than a single power asymptotic.  These are collected in §8.

---

## 1. The four p-adic circles and their Fourier theory

### 1.1 Definitions and measures

Let $p$ be a prime.  For $n\ge1$ put $C_n=\mathbb Z/p^n\mathbb Z$ with the probability Haar measure (each point has mass $p^{-n}$).  Let
$$
\mathbb Z_p=\varprojlim_n C_n,\qquad \mathbb Q_p/\mathbb Z_p=\varinjlim_n p^{-n}\mathbb Z_p/\mathbb Z_p ,
$$
with Haar probability measure on $\mathbb Z_p$ (so $\int_{\mathbb Z_p}dx=1$) and counting measure on the discrete torsion group $\mathbb Q_p/\mathbb Z_p$.  The group $p^{-n}\mathbb Z_p/\mathbb Z_p$ is cyclic of order $p^n$ and is canonically Pontryagin dual to $C_n$.

Fix a compatible system $\zeta_{p^n}\in\mathbb C^\times$ of primitive $p^n$-th roots of unity ($\zeta_{p^{n+1}}^p=\zeta_{p^n}$), or the same system inside $\mathbb C_p$.  For $x\in\mathbb Z_p$ and $\xi\in\mathbb Q_p/\mathbb Z_p$ define
$$
\chi_\xi(x)=\exp\bigl(2\pi i\,\{\xi x\}_p\bigr),
$$
where $\{\xi x\}_p\in\mathbb Q/\mathbb Z$ is the class of $\xi x$ modulo $\mathbb Z_p$; if $\xi=a/p^n$ this is $\zeta_{p^n}^{ax}$.  The pairing is well defined because $\xi\mapsto\xi+b$, $b\in\mathbb Z_p$, changes $\xi x$ by $bx\in\mathbb Z_p$.  On $C_n$ the characters are $\chi_k^{(n)}(x)=\zeta_{p^n}^{kx}$, $k\in\mathbb Z/p^n\mathbb Z$; they correspond to $\xi=k/p^n\in p^{-n}\mathbb Z_p/\mathbb Z_p$.

### 1.2 Duality table

| group $G$ | dual $\widehat G$ | characters | Laplacian spectrum on $L^2(G)$ | multiplicities |
|---|---|---|---|---|
| $C_n=\mathbb Z/p^n\mathbb Z$ | $p^{-n}\mathbb Z_p/\mathbb Z_p\cong C_n$ | $\chi_k^{(n)}$, $k\in C_n$ | $0;\ p^{\alpha j}\ (1\le j\le n)$ | $1;\ \varphi(p^j)$ |
| $\mathbb Z_p$ | $\mathbb Q_p/\mathbb Z_p$ | $\chi_\xi$, $\xi\in\mathbb Q_p/\mathbb Z_p$ | $0;\ p^{\alpha j}\ (j\ge1)$ | $1;\ \varphi(p^j)$ |
| $\mathbb Q_p/\mathbb Z_p$ | $\mathbb Z_p$ | $\chi_x(\xi)=\overline{\chi_\xi(x)}$, $x\in\mathbb Z_p$ | $0;\ p^{-\alpha j}\ (j\ge0)$ | $1;$ infinite for every $j$ |
| $p^{-n}\mathbb Z_p/\mathbb Z_p$ | $C_n$ | restrictions of $\chi_\xi$ | momentum-space circle | — |

The last row is dual to the first; its Laplacian is the compression described in §2.3.  On the discrete group $\mathbb Q_p/\mathbb Z_p$ the dual operator has eigenvalues $|x|_p^\alpha=p^{-\alpha j}$ for $v_p(x)=j\ge0$, and each nonzero eigenvalue has infinite (continuum) multiplicity, so this side is not trace class; its natural Mellin object is the local zeta integral
$$
\int_{\mathbb Z_p}|x|_p^{\alpha s}\,dx=\sum_{j\ge0}(1-p^{-1})p^{-j}p^{-j\alpha s}
=\frac{1-p^{-1}}{1-p^{-1-\alpha s}},
$$
whose poles lie at $1+\alpha s\in 2\pi i\mathbb Z/\log p$.

### 1.3 Plancherel and Fourier inversion

**Theorem 1.1 (Fourier-Plancherel).**
**(a)** For $f\in L^2(C_n)$, with $\widehat f(k)=p^{-n}\sum_{x\in C_n}f(x)\overline{\chi_k^{(n)}(x)}$,
$$
f(x)=\sum_{k\in C_n}\widehat f(k)\chi_k^{(n)}(x),\qquad
\|f\|_{L^2(C_n)}^2=\sum_{k\in C_n}|\widehat f(k)|^2 .
$$
**(b)** For $f\in L^2(\mathbb Z_p)$ and $\xi\in\mathbb Q_p/\mathbb Z_p$, put
$$
\widehat f(\xi)=\int_{\mathbb Z_p}f(x)\overline{\chi_\xi(x)}\,dx .
$$
Then $\{\chi_\xi\}_{\xi\in\mathbb Q_p/\mathbb Z_p}$ is an orthonormal basis of $L^2(\mathbb Z_p)$,
$$
f=\sum_{\xi\in\mathbb Q_p/\mathbb Z_p}\widehat f(\xi)\chi_\xi
\quad\text{in }L^2(\mathbb Z_p),\qquad
\|f\|_{L^2(\mathbb Z_p)}^2=\sum_{\xi}|\widehat f(\xi)|^2 .
$$
If $f\in C(\mathbb Z_p)$, the partial sums
$$
S_nf=\sum_{\operatorname{ord}(\xi)\mid p^n}\widehat f(\xi)\chi_\xi
$$
converge to $f$ uniformly, with
$$
\|f-S_nf\|_\infty\le \sup_{|x-y|_p\le p^{-n}}|f(x)-f(y)|.
$$
Explicitly $S_nf(x)=p^{-n}\int_{x+p^n\mathbb Z_p}f(y)\,dy$ is the conditional expectation onto the algebra of functions factoring through $C_n$.

**(c)** For $f\in\ell^2(\mathbb Q_p/\mathbb Z_p)$,
$$
\widehat f(x)=\sum_{\xi\in\mathbb Q_p/\mathbb Z_p}f(\xi)\overline{\chi_x(\xi)}\in L^2(\mathbb Z_p),
\qquad
\|f\|_{\ell^2}^2=\int_{\mathbb Z_p}|\widehat f(x)|^2\,dx .
$$

**Proof.**  On $C_n$, character orthogonality $\sum_{x\in C_n}\chi_k(x)\overline{\chi_l(x)}=p^n\delta_{kl}$ gives (a).  For (b), let $V_n$ be the space of functions factoring through $C_n$.  The conditional expectation $E_n=S_n$ is the orthogonal projection of $L^2(\mathbb Z_p)$ onto $V_n$ (average over cosets).  The union $\bigcup_nV_n$ is dense in $L^2(\mathbb Z_p)$ and in $C(\mathbb Z_p)$, and on $V_n$ the sum is finite and equal to the Fourier inversion formula of (a).  Parseval follows by density and contractivity of $E_n$.  The sup-norm bound is the standard modulus-of-continuity bound for conditional expectations.  Part (c) is the dual statement; it also follows by checking on the dense union of finite subgroups $p^{-n}\mathbb Z_p/\mathbb Z_p$. $\square$

**Example 1.2 (box functions).**  With the normalisations above,
$$
\widehat{\mathbf 1_{p^n\mathbb Z_p}}(\xi)=p^{-n}\mathbf 1_{p^{-n}\mathbb Z_p/\mathbb Z_p}(\xi),
$$
which gives both the inversion and Parseval checks: the right side has $p^n$ coefficients of size $p^{-n}$, so its squared $\ell^2$-norm is $p^n\cdot p^{-2n}=p^{-n}=\int_{p^n\mathbb Z_p}dx$.  Similarly, on $\mathbb Q_p$ with $\psi(x)=e^{2\pi i\{x\}_p}$ and $dx(\mathbb Z_p)=1$, $\widehat{\mathbf 1_{p^n\mathbb Z_p}}=p^{-n}\mathbf 1_{p^{-n}\mathbb Z_p}$ and the Fourier transform is unitary and self-dual.

**Remark 1.3 (complex versus $\mathbb C_p$-valued characters).**  The character group is abstractly the same; using $\zeta_{p^n}\in\mathbb C_p$ gives characters into $\mathbb C_p^\times$ with the same orthogonality relation.  Complex characters are used for heat traces and analytic zeta functions; $\mathbb C_p$-valued characters are used for p-adic valuations and Newton polygons.  The finite-dimensional Fourier transform is an exact algebraic identity over any field containing the relevant roots of unity, hence in particular over $\mathbb C_p$.

---

## 2. The scale-invariant Laplacian $D^\alpha$

### 2.1 Definition and spectrum

For $\alpha>0$, define $D^\alpha$ on the dense subspace of finite Fourier sums by
$$
D^\alpha\chi_\xi=|\xi|_p^\alpha\,\chi_\xi,\qquad \xi\in\mathbb Q_p/\mathbb Z_p,
$$
with $|0|_p=0$.  Equivalently $D^\alpha f=\sum_\xi |\xi|_p^\alpha\widehat f(\xi)\chi_\xi$ in the sense of the spectral theorem.  Since $|\xi|_p=p^j$ exactly when $\xi$ has order $p^j$, we have:

**Theorem 2.1 (spectrum of $D^\alpha$).**  $D^\alpha$ is self-adjoint and nonnegative, has compact resolvent, and its spectrum is
$$
\sigma(D^\alpha)=\{0\}\cup\{p^{\alpha j}:j\ge1\},
$$
where $0$ is simple (the constant functions) and $p^{\alpha j}$ has multiplicity
$$
\varphi(p^j)=p^j-p^{j-1}.
$$

**Proof.**  The characters are an orthonormal basis by Theorem 1.1.  The number of elements of exact order $p^j$ in $\mathbb Q_p/\mathbb Z_p$ is $|p^{-j}\mathbb Z_p/\mathbb Z_p|-|p^{-(j-1)}\mathbb Z_p/\mathbb Z_p|=p^j-p^{j-1}$.  Compactness of the resolvent follows because eigenvalues tend to infinity and every eigenspace is finite-dimensional. $\square$

### 2.2 Integral representation: ball Vladimirov operator

Put
$$
\Gamma_p(-\alpha)=\frac{1-p^{-1}}{1-p^{-\alpha}},\qquad
B^\alpha f(x)=\frac{p^\alpha}{\Gamma_p(-\alpha)}
\int_{\mathbb Z_p}\bigl(f(x)-f(y)\bigr)|x-y|_p^{-1-\alpha}\,dy ,
$$
and let $P_0f=\int_{\mathbb Z_p}f(x)\,dx$ be the projection onto constants.

**Theorem 2.2 (integral representation).**  For locally constant $f$ on $\mathbb Z_p$,
$$
D^\alpha f=B^\alpha f+(I-P_0)f.
$$
In particular $B^\alpha$ is nonnegative, has kernel the constants, and has eigenvalues $p^{\alpha j}-1$ with multiplicity $\varphi(p^j)$ ($j\ge1$), plus $0$ on constants.  Moreover, if $\widetilde f=f\,\mathbf 1_{\mathbb Z_p}$ is the extension by zero to $\mathbb Q_p$, and $D^\alpha_{\mathbb Q_p}$ is the standard Vladimirov operator on $\mathbb Q_p$,
$$
D^\alpha_{\mathbb Q_p}\widetilde f\big|_{\mathbb Z_p}=p^{-\alpha}\bigl(D^\alpha f+P_0f\bigr),
\qquad\text{i.e.}\qquad
D^\alpha f=p^\alpha D^\alpha_{\mathbb Q_p}\widetilde f-P_0f .
$$

**Proof.**  Let $\xi$ have exact order $p^j$ ($j\ge1$), so $|\xi|_p=p^j$ and $\chi_\xi$ is trivial on $p^j\mathbb Z_p$.  At $x=0$ (the general case follows by translation invariance of the kernel),
$$
\int_{\mathbb Z_p}(1-\chi_\xi(y))|y|_p^{-1-\alpha}dy
=\sum_{k=0}^{j-1}\int_{|y|_p=p^{-k}}(1-\chi_\xi(y))|y|_p^{-1-\alpha}dy .
$$
On each shell $|y|_p=p^{-k}$ with $k<j$, the average of $\chi_\xi$ is $0$: writing $y=p^ku$ with $u\in\mathbb Z_p^\times$, $\chi_\xi(p^ku)$ is a nontrivial character of $\mathbb Z_p^\times$ (its conductor is $p^{j-k}$), so its integral vanishes.  The measure of the shell is $p^{-k}(1-p^{-1})$, hence the $k$-th integral is $p^{-k}(1-p^{-1})\cdot p^{k(1+\alpha)}=(1-p^{-1})p^{k\alpha}$.  Summing,
$$
\int_{\mathbb Z_p}(1-\chi_\xi(y))|y|_p^{-1-\alpha}dy
=(1-p^{-1})\frac{p^{j\alpha}-1}{p^\alpha-1}.
$$
Multiplying by $p^\alpha/\Gamma_p(-\alpha)=(p^\alpha-1)/(1-p^{-1})$ gives $p^{j\alpha}-1$.  For $\xi=0$ the integral is $0$.  Thus $B^\alpha\chi_\xi=(p^{j\alpha}-1)\chi_\xi$ for $j\ge1$ and $B^\alpha1=0$, which is exactly $D^\alpha-(I-P_0)$.

For the $\mathbb Q_p$ formula, split the $\mathbb Q_p$-integral for $\widetilde f$ into $\mathbb Z_p$ and $\mathbb Q_p\setminus\mathbb Z_p$.  For $x\in\mathbb Z_p$ and $|y|_p>1$ one has $|x-y|_p=|y|_p$, so
$$
\int_{\mathbb Q_p\setminus\mathbb Z_p}|x-y|_p^{-1-\alpha}dy
=\sum_{k\le-1}(1-p^{-1})p^{k\alpha}
=p^{-\alpha}\Gamma_p(-\alpha).
$$
Therefore
$$
D^\alpha_{\mathbb Q_p}\widetilde f(x)
=\frac1{\Gamma_p(-\alpha)}\int_{\mathbb Z_p}(f(x)-f(y))|x-y|^{-1-\alpha}dy+p^{-\alpha}f(x)
=p^{-\alpha}\bigl(B^\alpha f(x)+f(x)\bigr),
$$
and $B^\alpha+I=D^\alpha+P_0$ by the first identity. $\square$

**Remark 2.3.**  The correction $-P_0$ in Theorem 2.2 is essential: the naive identity "$D^\alpha=p^\alpha$ restriction of $D^\alpha_{\mathbb Q_p}$" fails on the constant mode.  The zero mode is $|0|_p^\alpha=0$, while the restricted $\mathbb Q_p$ operator sends $\mathbf 1_{\mathbb Z_p}$ to the constant $p^{-\alpha}$.

### 2.3 Finite-level compressions $D_n^\alpha$

Let $V_n\subset L^2(\mathbb Z_p)$ be the $p^n$-dimensional space of functions factoring through $C_n$, and let $P_n=Q_n$ be the orthogonal projection onto $V_n$ (the operator $S_n$ of Theorem 1.1).  Define
$$
D_n^\alpha=P_nD^\alpha P_n\big|_{V_n}\cong L^2(C_n).
$$
Then $D_n^\alpha$ is diagonal in the character basis $\{\chi_\xi:\operatorname{ord}\xi\mid p^n\}$ with eigenvalues
$$
0\quad(\text{mult }1),\qquad p^{\alpha j}\quad(\text{mult }\varphi(p^j)),\quad 1\le j\le n.
$$
The compressions converge strongly: $D_n^\alpha\to D^\alpha$ strongly on the domain, $e^{-tD_n^\alpha}=P_ne^{-tD^\alpha}P_n\to e^{-tD^\alpha}$ strongly for $t>0$, and the heat traces increase monotonically:
$$
H_n(t)=\operatorname{Tr}_{V_n}e^{-tD_n^\alpha}
=1+\sum_{j=1}^n\varphi(p^j)e^{-tp^{\alpha j}}
\ \uparrow\ 
H(t)=1+\sum_{j\ge1}\varphi(p^j)e^{-tp^{\alpha j}} .
$$
The spectral zeta functions converge locally uniformly in $\operatorname{Re}s>1/\alpha$:
$$
\zeta_n(s)=\sum_{j=1}^n\varphi(p^j)p^{-\alpha js}\longrightarrow
\zeta_D(s)=\frac{p-1}{p^{\alpha s}-p},
\qquad
|\zeta_D(s)-\zeta_n(s)|
=\left|\frac{(1-p^{-1})B^{n+1}}{1-B}\right|,\quad B=p^{1-\alpha s},
$$
so the convergence is geometric with ratio $p^{-(\alpha\operatorname{Re}s-1)}$.

**Remark 2.4 (the naive cyclic graph Laplacian).**  On $C_{p^n}$ one may also consider the nearest-neighbour cycle Laplacian
$$
\Delta_n f(x)=2f(x)-f(x+1)-f(x-1).
$$
These operators are the restrictions to $V_n$ of the bounded operator $\Delta f(x)=2f(x)-f(x+1)-f(x-1)$ on $C(\mathbb Z_p)$.  Its eigenvalues are
$$
\lambda(\zeta)=2-\zeta-\zeta^{-1}=-(1-\zeta)(1-\zeta^{-1}),\qquad \zeta^{p^m}=1,
$$
with multiplicity $\varphi(p^m)$ for $\zeta$ of exact order $p^m$, plus $0$.  p-adically,
$$
v_p(\lambda(\zeta))=\frac{2}{\varphi(p^m)}\quad\text{if }\zeta\text{ has order }p^m,
$$
so the valuations tend to $0$ as $m\to\infty$: the eigenvalues approach the unit circle ($|\lambda|_p\to1$) and their Newton slopes accumulate at $0$, while in $\mathbb C$ the eigenvalues are dense in $[0,4]$.  This is not the behaviour of $D^\alpha$, whose eigenvalues $p^{\alpha m}$ have valuation $-\alpha m\to-\infty$ ($|p^{\alpha m}|_p\to\infty$, i.e. they grow p-adically).  Thus the naive step-one finite difference is **not** the scale-invariant p-adic Laplacian $D^\alpha$; its exact characteristic polynomial and Newton polygon are computed in §6.

---

## 3. Heat traces and heat kernels

### 3.1 Explicit heat kernel

**Theorem 3.1 (heat kernel).**  For $t>0$ the heat semigroup $e^{-tD^\alpha}$ has a continuous kernel $K_t(x,y)=K_t(x-y)$.  With $k=v_p(x)$ for $x\ne0$,
$$
K_t(0)=H(t)=1+\sum_{j\ge1}\varphi(p^j)e^{-tp^{\alpha j}},
$$
and for $x\ne0$, $v_p(x)=k\ge0$,
$$
K_t(x)=1+\sum_{m=1}^{k}\varphi(p^m)e^{-tp^{\alpha m}}
-p^k e^{-tp^{\alpha(k+1)}} .
$$
In particular $K_t(x)\ge0$, $\int_{\mathbb Z_p}K_t(x)\,dx=1$, $K_t(x)\to0$ as $t\to0^+$ for every $x\ne0$, and $K_t(x)\to1$ as $t\to\infty$ for every $x\in\mathbb Z_p$.

**Proof.**  The spectral sum is $K_t(x)=\sum_{\xi\in\mathbb Q_p/\mathbb Z_p}e^{-t|\xi|_p^\alpha}\chi_\xi(x)$.  For $m\ge1$,
$$
\sum_{\operatorname{ord}\xi=p^m}\chi_\xi(x)
=p^m\mathbf 1_{p^m\mathbb Z_p}(x)-p^{m-1}\mathbf 1_{p^{m-1}\mathbb Z_p}(x),
$$
because summing over all characters trivial on $p^m\mathbb Z_p$ gives $p^m\mathbf 1_{p^m\mathbb Z_p}(x)$ (cf. Theorem 1.1).  Inserting this into the spectral sum gives, for $x\ne0$ with $v_p(x)=k$, only $m\le k+1$ contribute:
$$
K_t(x)=1+\sum_{m=1}^{k}e^{-tp^{\alpha m}}\bigl(p^m-p^{m-1}\bigr)
+e^{-tp^{\alpha(k+1)}}\bigl(0-p^k\bigr),
$$
which is the formula.  For $x=0$ all $m$ contribute and give $H(t)$.  The limiting assertions follow from the formula (for $x\ne0$, $1+\sum_{m=1}^k\varphi(p^m)-p^k=0$ as $t\to0^+$).  The integral is $1$ because the $\xi=0$ term integrates to $1$ and every nontrivial character has integral $0$. $\square$

The formula was checked against direct character sums for $p=2,n=3$ and $p=3,n=2$ in `certify.py` (§1d of the output), with agreement to $10^{-70}$.

### 3.2 Functional equation, finite iteration, and double scaling

**Proposition 3.2.**  For all $t>0$,
$$
H(p^{-\alpha}t)=pH(t)-(p-1)(1-e^{-t}),
\tag{3.1}
$$
and for every integer $N\ge1$,
$$
H(t)=p^{-N}H(p^{-\alpha N}t)
+(1-p^{-1})\sum_{j=0}^{N-1}p^{-j}\bigl(1-e^{-tp^{-\alpha j}}\bigr).
\tag{3.2}
$$
Moreover, the double-scaled finite-level partition functions satisfy
$$
Z_n(t):=p^{-n}H_n(tp^{-\alpha n})
=p^{-n}+(1-p^{-1})\sum_{m=0}^{n-1}p^{-m}e^{-tp^{-\alpha m}}
\longrightarrow
Z_\infty(t):=(1-p^{-1})\sum_{m\ge0}p^{-m}e^{-tp^{-\alpha m}},
\tag{3.3}
$$
where $Z_\infty$ is a nonconstant completely monotone function satisfying
$$
Z_\infty(p^\alpha t)=p^{-1}Z_\infty(t)+(1-p^{-1})e^{-tp^{\alpha}} .
\tag{3.4}
$$

**Proof.**  In $H(p^{-\alpha}t)=1+\sum_{j\ge1}\varphi(p^j)e^{-tp^{\alpha(j-1)}}$, separate $j=1$ and use $\varphi(p^{m+1})=p\varphi(p^m)$ for $m\ge1$:
$$
H(p^{-\alpha}t)=1+(p-1)e^{-t}+p\sum_{m\ge1}\varphi(p^m)e^{-tp^{\alpha m}}
=pH(t)-(p-1)(1-e^{-t}).
$$
Applying (3.1) to $p^{-\alpha j}t$ for $j=0,\dots,N-1$ and summing the resulting telescoping identity gives (3.2).  Equation (3.3) follows by substituting $m=n-j$ and $\varphi(p^{n-m})=(1-p^{-1})p^{n-m}$ for $1\le j\le n$.  Equation (3.4) is a direct shift of the index: the $m=0$ term of $Z_\infty(p^\alpha t)$ is $(1-p^{-1})e^{-tp^\alpha}$, and the remaining terms equal $p^{-1}Z_\infty(t)$. $\square$

### 3.3 Mellin transform and exact log-periodic expansion

**Theorem 3.3 (Mellin expansion).**  For $\operatorname{Re}s>1/\alpha$,
$$
\int_0^\infty\bigl(H(t)-1\bigr)t^{s-1}\,dt=\Gamma(s)\zeta_D(s),
\qquad
\zeta_D(s)=\frac{p-1}{p^{\alpha s}-p}.
$$
Put
$$
s_k=\frac{1+2\pi i k/\log p}{\alpha},\qquad
R=\frac{1-p^{-1}}{\alpha\log p}
=\operatorname{Res}_{s=s_k}\zeta_D(s),
\tag{3.5}
$$
and
$$
P(x)=R\sum_{k\in\mathbb Z}\Gamma(s_k)\exp\!\left(-\frac{2\pi i kx}{\alpha}\right).
\tag{3.6}
$$
Then for every $t>0$ the following identities are exact, and all series converge absolutely:
$$
H(t)=\sum_{k\in\mathbb Z}R\,\Gamma(s_k)\,t^{-s_k}
+\sum_{m\ge1}\frac{(-1)^m}{m!}\zeta_D(-m)t^m
\tag{3.7}
$$
and
$$
H(t)=t^{-1/\alpha}P(\log_p t)
+(1-p^{-1})\sum_{m\ge1}\frac{(-1)^{m-1}}{1-p^{-1-\alpha m}}\frac{t^m}{m!}.
\tag{3.8}
$$
The two series in (3.7)–(3.8) have the same coefficients, since
$$
\frac{(-1)^m}{m!}\zeta_D(-m)
=(1-p^{-1})\frac{(-1)^{m-1}}{m!(1-p^{-1-\alpha m})}.
\tag{3.9}
$$
The function $P$ is real-analytic, $\alpha$-periodic, positive, and nonconstant.  In particular
$$
\limsup_{t\to0^+}t^{1/\alpha}H(t)=\max_{\mathbb R/\alpha\mathbb Z}P>0,\qquad
\liminf_{t\to0^+}t^{1/\alpha}H(t)=\min_{\mathbb R/\alpha\mathbb Z}P>0,
$$
and both limits are strict, so $t^{1/\alpha}H(t)$ has no limit as $t\to0^+$.

**Proof.**  Termwise integration of $H(t)-1=\sum_{j\ge1}\varphi(p^j)e^{-tp^{\alpha j}}$ (Tonelli) gives the Mellin transform.  Mellin inversion gives
$$
H(t)-1=\frac1{2\pi i}\int_{c-i\infty}^{c+i\infty}\Gamma(s)\zeta_D(s)t^{-s}\,ds,\qquad c>1/\alpha .
$$
Shifting the contour to $\operatorname{Re}s=1/\alpha-\varepsilon$ crosses the poles $s_k$ and gives
$$
H(t)-1=\sum_{k\in\mathbb Z}R\,\Gamma(s_k)t^{-s_k}+O(t^{-1/\alpha+\varepsilon}).
$$
Shifting further to $\operatorname{Re}s=-1/2$ crosses $s=0$, whose residue is $\zeta_D(0)=-1$; this cancels the $+1$ in $H=1+(H-1)$, and the remaining integral is $O(t^{1/2})$.  Hence
$$
H(t)=t^{-1/\alpha}P(\log_pt)+O(t^{1/2}),\qquad t\to0^+ .
\tag{3.10}
$$
Absolute convergence of the sum over $k$ follows from $|\Gamma(\sigma+iy)|\sim\sqrt{2\pi}|y|^{\sigma-1/2}e^{-\pi|y|/2}$ and $y_k=2\pi k/(\alpha\log p)$.

Now insert (3.10) at the argument $s_N=p^{-\alpha N}t$ into the finite iteration (3.2).  Since $\log_p s_N=\log_pt-N\alpha$ and $P$ has period $\alpha$,
$$
p^{-N}H(p^{-\alpha N}t)
=t^{-1/\alpha}P(\log_pt)+O(p^{-N}p^{-\alpha N/2}t^{1/2})
\longrightarrow t^{-1/\alpha}P(\log_pt).
$$
Letting $N\to\infty$ in (3.2) gives
$$
H(t)=t^{-1/\alpha}P(\log_pt)
+(1-p^{-1})\sum_{j\ge0}p^{-j}\bigl(1-e^{-tp^{-\alpha j}}\bigr).
\tag{3.11}
$$
The series converges absolutely because $1-e^{-x}\le x$ for $x\ge0$ and $\sum_j p^{-(1+\alpha)j}<\infty$.  Expanding $1-e^{-x}=\sum_{m\ge1}(-1)^{m-1}x^m/m!$ and interchanging sums (justified by $\sum_j p^{-j}\sum_m (tp^{-\alpha j})^m/m!<\infty$) gives (3.8) and (3.9); comparing with the residues in (3.7) (or shifting the contour further left) gives (3.7).

For reality: $s_{-k}=\overline{s_k}$ and $\Gamma(\overline z)=\overline{\Gamma(z)}$, so the Fourier series is real.  Periodicity in $x$ has period $\alpha$.  Nonconstancy: $\Gamma(s_k)\ne0$ for all $k$, and the $k=1$ Fourier coefficient of $P$ is nonzero.  Positivity: if $P(x_0)=0$, choose $t_j\to0^+$ with $\log_pt_j\equiv x_0\pmod\alpha$.  By (3.7), $H(t_j)=\sum_{m\ge1}\frac{(-1)^m}{m!}\zeta_D(-m)t_j^m=O(t_j)\to0$, contradicting $H(t)\ge1$.  Hence $P>0$; compactness gives a positive minimum.  The strictness of $\limsup$ and $\liminf$ follows from nonconstancy and continuity. $\square$

**Remark 3.4 (Mellin residues and Bernoulli-type coefficients).**  The first few coefficients in (3.7) are
$$
-\zeta_D(-1)=\frac{(p-1)p^\alpha}{p^{1+\alpha}-1}>0,\qquad
\frac12\zeta_D(-2)=-\frac{(p-1)p^{2\alpha}}{2(p^{1+2\alpha}-1)}<0 .
$$
They are checked in `certify_output.txt` (§1b): for $p=2,3,5$, $t=10^{-3}$, $H(t)-t^{-1/2}P(\log_pt)-c_1t$ agrees with $c_2t^2$ to six significant digits.

### 3.4 Certified extrema of $P$ and the failure of a constant Weyl law

**Theorem 3.5 (Weyl law).**  Let $N(\Lambda)=\#\{\xi\in\mathbb Q_p/\mathbb Z_p:|\xi|_p^\alpha\le\Lambda\}$.  For $\Lambda\ge1$,
$$
N(\Lambda)=p^{\lfloor(\log_p\Lambda)/\alpha\rfloor},\qquad\text{and }N(\Lambda)=1\text{ for }0\le\Lambda<1.
$$
Consequently, with $x=(\log_p\Lambda)/\alpha$,
$$
\frac{N(\Lambda)}{\Lambda^{1/\alpha}}=p^{\lfloor x\rfloor-x}\in[p^{-1},1],
$$
and the set of accumulation points as $\Lambda\to\infty$ is the whole interval $[p^{-1},1]$:
$$
\limsup_{\Lambda\to\infty}\frac{N(\Lambda)}{\Lambda^{1/\alpha}}=1,
\qquad
\liminf_{\Lambda\to\infty}\frac{N(\Lambda)}{\Lambda^{1/\alpha}}=\frac1p .
$$
The same conclusions hold for the ball operator $B^\alpha$ with $N_B(\Lambda)=p^{\lfloor(\log_p(\Lambda+1))/\alpha\rfloor}$ for $\Lambda\ge p^\alpha-1$.

**Proof.**  $|\xi|_p^\alpha\le\Lambda$ iff $\operatorname{ord}(\xi)\le p^j$ with $j=\lfloor(\log_p\Lambda)/\alpha\rfloor$.  The number of elements of order dividing $p^j$ is $p^j$.  For $x\in[k,k+1)$, $p^{\lfloor x\rfloor-x}=p^{k-x}$ decreases continuously from $1$ (at $x=k$) to $1/p$ (as $x\to k+1^-$); hence the accumulation set is $[1/p,1]$.  The ball operator has eigenvalues $p^{\alpha j}-1$, so $p^{\alpha j}-1\le\Lambda$ iff $j\le\lfloor\log_p(\Lambda+1)/\alpha\rfloor$. $\square$

For the archimedean circle $S^1(L)$ of circumference $L=2\pi R$, the corresponding counting function is $N_{S^1}(\Lambda)=2\lfloor L\sqrt{\Lambda}/(2\pi)\rfloor+1$, so $N_{S^1}(\Lambda)/\sqrt{\Lambda}\to L/\pi=2R$: a genuine constant Weyl coefficient exists.  The p-adic circle has discrete scale invariance and hence no constant coefficient.

**Certified Table 1 (extrema of $P$ for $\alpha=2$).**  The bounds below are explicit intervals combining analytic tail and Lipschitz bounds with 70-digit floating evaluation (see §10): the Fourier series (3.7) is truncated at $|k|\le80$, the tail is bounded by $2R\sqrt{2\pi}\,q^{81}/(1-q)$ with $q=e^{-\pi^2/(2\log p)}$ (using $|\Gamma(\frac12+iy)|=\sqrt{\pi/\cosh(\pi y)}\le\sqrt{2\pi}e^{-\pi|y|/2}$), and the grid (20001 points) is combined with the analytic Lipschitz bound $\max|P'|\le R\sqrt{2\pi}\,\frac{2\pi}{\alpha}\frac{2q}{(1-q)^2}+20\,\text{tail}$.  A floating-point safety margin $10^{-11}(1+80)$ is included.

| $p$ | $\min P$ (certified) | $\max P$ (certified) | mean $\widehat P=\frac{1-p^{-1}}{\alpha\log p}\Gamma(\frac1\alpha)$ | $\max P/\min P$ |
|---|---|---|---|---|
| 2 | $[0.637815322,\,0.637815782]$ | $[0.640741776,\,0.640742237]$ | $0.639277595$ | $1.004589$ |
| 3 | $[0.520614030,\,0.520619504]$ | $[0.554686224,\,0.554691698]$ | $0.537785674$ | $1.065457$ |
| 5 | $[0.379861403,\,0.379881469]$ | $[0.496336283,\,0.496356349]$ | $0.440514999$ | $1.306678$ |
| 7 | $[0.297800038,\,0.297832430]$ | $[0.474620035,\,0.474652427]$ | $0.390369041$ | $1.593863$ |
| 11 | $[0.207837756,\,0.207887865]$ | $[0.456573857,\,0.456623965]$ | $0.335986667$ | $2.197021$ |

(The case $\alpha=1$ gives the same qualitative picture; see `certify_output.txt` §2.)  Thus for $p=2$ the leading coefficient of the heat trace is constant to within $0.46\%$, while for $p=11$ it oscillates by a factor $>2.19$.  This is a quantitative form of the failure of a constant Weyl law.

---

## 4. Spectral zeta functions on the p-adic circle

### 4.1 The scale-invariant zeta $\zeta_D$

**Theorem 4.1.**  For $\operatorname{Re}s>1/\alpha$,
$$
\zeta_D(s):=\operatorname{Tr}(D^\alpha)^{-s}
=\sum_{\xi\ne0}|\xi|_p^{-\alpha s}
=\sum_{j\ge1}\varphi(p^j)p^{-\alpha js}
=\frac{p-1}{p^{\alpha s}-p}
=\frac{1-p^{-1}}{p^{\alpha s-1}-1}.
\tag{4.1}
$$
This meromorphic function has simple poles exactly at
$$
s_k=\frac{1+2\pi i k/\log p}{\alpha},\qquad k\in\mathbb Z,
\tag{4.2}
$$
with residue $R=(1-p^{-1})/(\alpha\log p)$ independent of $k$, no zeros, and periodicity
$$
\zeta_D\!\left(s+\frac{2\pi i}{\alpha\log p}\right)=\zeta_D(s).
\tag{4.3}
$$
It has no functional equation (in particular none relating $s$ to $1/2-s$).  At negative integers,
$$
\zeta_D(-m)=-\frac{(p-1)p^{\alpha m}}{p^{1+\alpha m}-1}\quad(m\ge0),
\qquad
v_p\bigl(\zeta_D(-m)\bigr)=\alpha m\quad(\text{$p$-adic valuation}).
\tag{4.4}
$$
The zeta-regularised determinant and Casimir energy are
$$
\det\nolimits_\zeta D^\alpha=\exp\bigl(-\zeta_D'(0)\bigr)=p^{\alpha/(p-1)},
\qquad
E_{\rm Cas}(\alpha=2)=\frac12\zeta_D(-1/2)=-\frac{p}{2(p+1)}.
\tag{4.5}
$$

**Proof.**  (4.1) is the geometric series $\sum_{j\ge1}(1-p^{-1})p^{j(1-\alpha s)}$; convergence for $\operatorname{Re}s>1/\alpha$ is clear.  The denominator vanishes iff $(\alpha s-1)\log p\in2\pi i\mathbb Z$, giving (4.2); the derivative of the denominator at $s_k$ is $\alpha\log p\,p^{\alpha s_k}=\alpha\log p\,p$, so the residue is $(p-1)/(p\alpha\log p)=(1-p^{-1})/(\alpha\log p)$.  Periodicity is immediate from $p^{\alpha(s+2\pi i/(\alpha\log p))}=p^{\alpha s}$.  Formula (4.4) is direct substitution, and $v_p(p^{1+\alpha m}-1)=0$ because $p^{1+\alpha m}\equiv0\pmod p$.  For the determinant, differentiating (4.1) at $s=0$ gives
$$
\zeta_D'(0)=-\frac{(p-1)\alpha\log p}{(1-p)^2}=-\frac{\alpha\log p}{p-1},
$$
so $\exp(-\zeta_D'(0))=p^{\alpha/(p-1)}$.  For $\alpha=2$, $\zeta_D(-1/2)=(p-1)/(p^{-1}-p)=-p/(p+1)$. $\square$

**Remark 4.2 (poles versus archimedean).**  The archimedean circle spectral zeta $2R^{2s}\zeta_{\mathbb R}(2s)$ has a single simple pole at $s=1/2$ (residue $R$) and a completed functional equation.  The p-adic $\zeta_D$ has an infinite lattice of simple poles on $\operatorname{Re}s=1/\alpha$ because the momentum multiplicities grow like $p^j$ while the eigenvalues grow like $p^{\alpha j}$: the ratio is a pure exponential, and the geometric series has resonances whenever $p^{\alpha s-1}=1$.  The value $1/2$ (for $\alpha=2$) still matches the "dimension one" expectation, but it is only one point of the pole lattice.

### 4.2 Finite-level zeta: all zeros on the critical line

**Theorem 4.3 (finite-level zeta).**  For $n\ge1$ the finite-level spectral zeta
$$
\zeta_n(s)=\sum_{j=1}^n\varphi(p^j)p^{-\alpha js}
=(1-p^{-1})X\frac{1-X^n}{1-X},\qquad X=p^{1-\alpha s},
\tag{4.6}
$$
is entire.  Its zeros are exactly
$$
s_{n,m,k}=\frac{1-\frac{2\pi i}{\log p}\left(k+\frac mn\right)}{\alpha},
\qquad m=1,\dots,n-1,\quad k\in\mathbb Z,
\tag{4.7}
$$
all on the critical line $\operatorname{Re}s=1/\alpha$.  They become dense on that line as $n\to\infty$.  On the critical line, writing $X=e^{2\pi iv}$, one has
$$
\zeta_n(s)=
\begin{cases}
(1-p^{-1})n, & v\in\mathbb Z \quad(\text{i.e. }s=s_k),\\[2mm]
(1-p^{-1})e^{2\pi iv}\dfrac{1-e^{2\pi i nv}}{1-e^{2\pi iv}}, & v\notin\mathbb Z .
\end{cases}
\tag{4.8}
$$
Thus the finite-level zeta is bounded on the critical line away from the pole lattice and grows linearly at the poles.  As $n\to\infty$ the zeros (4.7) become dense on the entire critical line; in particular every pole $s_k$ of $\zeta_D$ is an accumulation point of zeros of $\zeta_n$, and $\zeta_n(s_k)=(1-p^{-1})n$ grows linearly there.

**Proof.**  (4.6) is a finite geometric sum.  Numerator $X(1-X^n)$ vanishes iff $X=0$ (impossible) or $X^n=1$; $X=1$ is a pole of the expression, not a zero (it gives the value $n$).  Thus $X=e^{2\pi im/n}$, $m=1,\dots,n-1$, giving (4.7).  All these have $\operatorname{Re}s=1/\alpha$ because $p^{1-\alpha s}=X$ has $|X|=1$.  Formula (4.8) is direct substitution. $\square$

### 4.3 The ball Vladimirov zeta $\zeta_B$

Recall $B^\alpha=D^\alpha-(I-P_0)$ has eigenvalues $p^{\alpha j}-1$ ($j\ge1$) and $0$ on constants; we exclude the zero eigenvalue:
$$
\zeta_B(s)=\sum_{j\ge1}\varphi(p^j)(p^{\alpha j}-1)^{-s}.
\tag{4.9}
$$
It converges absolutely for $\operatorname{Re}s>1/\alpha$.

**Theorem 4.4 (meromorphic continuation of $\zeta_B$).**  For $\alpha=2$ (and for general $\alpha>0$ except for cancellations at integer $1/\alpha$), $\zeta_B$ extends meromorphically to $\mathbb C$ by
$$
\zeta_B(s)=\sum_{m\ge0}\binom{s+m-1}{m}\zeta_D(s+m),
\tag{4.10}
$$
the series converging locally uniformly away from poles.  Its poles are simple at
$$
s=s_k-m,\qquad k\in\mathbb Z,\ m\ge0,
\tag{4.11}
$$
with residues
$$
\operatorname{Res}_{s=s_k-m}\zeta_B(s)
=R\binom{s_k-1}{m}.
\tag{4.12}
$$
For $\alpha=2$ all these residues are nonzero.  Moreover
$$
\zeta_B(0)=-1,\qquad
\zeta_B'(0)=-\frac{\alpha\log p}{p-1}+\sum_{m\ge1}\frac{\zeta_D(m)}{m},
\tag{4.13}
$$
and
$$
\det\nolimits_\zeta B^\alpha
=\exp\left(\frac{\alpha\log p}{p-1}-\sum_{m\ge1}\frac{\zeta_D(m)}{m}\right).
\tag{4.14}
$$
Numerically (certified to the displayed digits, §4 of `certify_output.txt`):
$$
\begin{array}{c|ccc}
p & 2 & 3 & 5\\ \hline
\zeta_B'(0) & -0.843971899512333581 & -0.751456458322620510 & -0.601405144336198750\\
\det_\zeta B^2 & 2.325585649347622 & 2.120085585361556 & 1.824680939969154
\end{array}
$$

**Proof.**  Use
$$
(p^{\alpha j}-1)^{-s}=p^{-\alpha js}(1-p^{-\alpha j})^{-s}
=\sum_{m\ge0}(-1)^m\binom{-s}{m}p^{-\alpha j(s+m)}
=\sum_{m\ge0}\binom{s+m-1}{m}p^{-\alpha j(s+m)} .
$$
Summing over $j$ gives (4.10) for $\operatorname{Re}s>1/\alpha$; the estimates $|\zeta_D(s+m)|\le C p^{-\alpha(\operatorname{Re}s+m)}$ for large $m$ and $|\binom{s+m-1}{m}|\le C_s m^{\operatorname{Re}s-1}$ give local uniform convergence and continuation.  The pole at $s=s_k-m$ comes only from the $m$-th term and has residue $R\binom{s_k-1}{m}$.  For $\alpha=2$, $s_k=\frac12+\frac{\pi i k}{\log p}$; $\binom{s_k-1}{m}=0$ would require $s_k-1\in\{0,\dots,m-1\}\subset\mathbb Z$, impossible for $k\ne0$ and impossible for $k=0$ since $s_0-1=-1/2\notin\mathbb Z_{\ge0}$.  At $s=0$, only $m=0$ contributes because $\binom{m-1}{m}=0$ for $m\ge1$, giving $\zeta_B(0)=\zeta_D(0)=-1$.  Differentiating (4.10) at $s=0$, using $\frac{d}{ds}\binom{s+m-1}{m}|_{s=0}=1/m$ for $m\ge1$, gives (4.13).  Formula (4.14) is the definition of the zeta-regularised determinant.  The numerical checks compare (4.10) with the direct sum in the convergence region and verify residues (4.12) at $s=1/2,-1/2,-3/2,-5/2$ to $10^{-7}$ with a step $10^{-7}$; see output. $\square$

### 4.4 Explicit Green kernel

For $\alpha>1$, $D^\alpha$ is invertible on mean-zero functions; its inverse has kernel $G(x-y)$ with
$$
G(x)=\sum_{\xi\ne0}|\xi|_p^{-\alpha}\chi_\xi(x).
$$

**Theorem 4.5 (Green kernel).**  For $\alpha>1$,
$$
G(0)=\sum_{m\ge1}\varphi(p^m)p^{-\alpha m}
=\frac{1-p^{-1}}{p^{\alpha-1}-1},
\tag{4.15}
$$
and for $x\ne0$ with $v_p(x)=k\ge0$,
$$
G(x)=\sum_{m=1}^{k}\varphi(p^m)p^{-\alpha m}-p^{k(1-\alpha)-\alpha}.
\tag{4.16}
$$
For $\alpha=2$ this simplifies to
$$
G(0)=\frac1p,\qquad
G(x)=p^{-1}-p^{-k-1}-p^{-k-2}\quad(v_p(x)=k\ge0),
\tag{4.17}
$$
and $\int_{\mathbb Z_p}G(x)\,dx=0$.  The distributional identity $D^\alpha G=\delta_0-1$ holds.

**Proof.**  The same shell decomposition as in Theorem 3.1, with weights $|\xi|_p^{-\alpha}=p^{-\alpha m}$, gives (4.16) for $x\ne0$; at $x=0$ all shells contribute and (4.15) is a geometric series.  For $\alpha=2$, $\sum_{m=1}^k\varphi(p^m)p^{-2m}=(1-p^{-1})\sum_{m=1}^kp^{-m}=p^{-1}(1-p^{-k})$, and subtracting $p^{-k-2}$ gives (4.17).  The integral vanishes because $\int\chi_\xi=0$ for $\xi\ne0$; then $D^\alpha G$ has Fourier coefficients $1$ for $\xi\ne0$ and $0$ for $\xi=0$, i.e. $\delta_0-1$. $\square$

The formula is checked against direct finite character sums in `certify_output.txt` (§1d), e.g. $p=2$: $G(0)=1/2$, $G(2)=1/8$, $G(4)=5/16$; $p=3$: $G(0)=1/3$, $G(3)=5/27$.

---

## 5. Kaluza--Klein interpretation

For a massless scalar on $\mathbb R^{1,D-2}\times\mathbb Z_p$ with internal operator $D^\alpha$, the internal eigenvalues give a geometric mass tower
$$
m_j=p^{\alpha j/2}\quad(j\ge1),\qquad \text{degeneracy } \varphi(p^j),
\tag{5.1}
$$
plus a massless mode ($j=0$, multiplicity $1$).  For $\alpha=2$ the masses are $p^j$ with multiplicities $p^j-p^{j-1}$.  This is the p-adic analogue of the archimedean circle mass tower $m_k=|k|/R$ ($k\in\mathbb Z\setminus\{0\}$, multiplicity $2$).  The geometric tower is forced by the multiplicative self-similarity of $\mathbb Q_p$: momenta of norm $p^j$ form a shell of cardinality $\varphi(p^j)$.

The standard one-loop quantities are the zeta-regularised ones:
$$
\zeta_{D}(s)=\sum_j \varphi(p^j)m_j^{-2s},\quad
\det\nolimits_\zeta D^\alpha=p^{\alpha/(p-1)},\quad
E_{\rm Cas}=\frac12\zeta_D(-1/2)\quad(\alpha=2)=-\frac{p}{2(p+1)} .
$$
The internal radius $R\in\mathbb Q_p^\times$ enters through eigenvalues $|\xi/R|_p^\alpha=|R|_p^{-\alpha}|\xi|_p^\alpha$.  Since multiplication by a unit permutes $\mathbb Q_p/\mathbb Z_p$ and preserves $|\cdot|_p$, the spectrum depends only on $v_p(R)$:
$$
\zeta_{D,R}(s)=|R|_p^{\alpha s}\zeta_D(s)=p^{-\alpha v_p(R)s}\frac{p-1}{p^{\alpha s}-p}.
\tag{5.2}
$$
There is therefore **no continuous p-adic radius modulus**; only an integer $v_p(R)$ is physical.  This is a sharp difference from the archimedean circle, where $R>0$ multiplies all eigenvalues continuously.  It also parallels the restricted-product nature of adeles: the p-adic scale is quantised.

For comparison, the archimedean circle $S^1(L)$ has $\zeta_{S^1,L}(s)=2(L/2\pi)^{2s}\zeta_{\mathbb R}(2s)$, a single pole at $s=1/2$ with residue $L/(2\pi)$, Casimir energy $-1/(12R)$ (with $L=2\pi R$), and Weyl law $N(\Lambda)\sim L\sqrt{\Lambda}/\pi$.  The p-adic quantities have the same "dimension 1" exponent but a pole lattice, a nonconstant log-periodic heat coefficient, and a quantised radius.

---

## 6. Ihara zeta, edge zeta, and Newton polygons of finite circles

### 6.1 The cycle $C_N$

Let $C_N$ be the cycle graph with $N$ vertices and nearest-neighbour edges.  Its Ihara zeta is
$$
Z_{C_N}(u)=\prod_{\mathfrak p}\bigl(1-u^{|\mathfrak p|}\bigr)^{-1},
$$
where the product runs over prime reduced cycles.  For $C_N$ there are exactly two prime cycles of length $N$ (clockwise and counterclockwise), so
$$
Z_{C_N}(u)=(1-u^N)^{-2}.
\tag{6.1}
$$
The Hashimoto (edge) matrix $B$ on directed edges has two cycles of length $N$, so $\det(I-uB)=(1-u^N)^2$ and the unweighted edge zeta equals the Ihara zeta:
$$
\zeta_{E,C_N}(u)=\det(I-uB)^{-1}=(1-u^N)^{-2}.
\tag{6.2}
$$
The number of spanning trees is $\tau(C_N)=N$; the matrix-tree theorem gives
$$
\prod_{k=1}^{N-1}\lambda_k=N\,\tau(C_N)=N^2,
\tag{6.3}
$$
where $\lambda_k=2-2\cos(2\pi k/N)$ ($k=1,\dots,N-1$) are the nonzero eigenvalues of $\Delta_N$.

### 6.2 Profinite limit

**Theorem 6.1 (profinite Ihara zeta).**  Let $u\in\mathbb Q_p$ (or $\mathbb C_p$).  As $n\to\infty$,
$$
Z_{C_{p^n}}(u)=(1-u^{p^n})^{-2}\longrightarrow
\begin{cases}
1, & |u|_p<1,\\[1mm]
(1-\omega(u))^{-2}, & p\text{ odd},\ u\in\mathbb Z_p^\times,\ \omega(u)\ne1,\\[1mm]
\text{diverges }(|Z|\to\infty), & p\text{ odd},\ u\in\mathbb Z_p^\times,\ \omega(u)=1,\\[1mm]
\text{diverges}, & p=2,\ u\in\mathbb Z_2^\times .
\end{cases}
\tag{6.4}
$$
Here $\omega(u)=\lim_{n\to\infty}u^{p^n}$ is the Teichmüller lift ($\omega^{p-1}=1$ for $p$ odd, $\omega(u)=1$ for $p=2$).  On the open unit disc $|u|_p<1$ the limit is identically $1$; the boundary values are discontinuous and there is no analytic profinite Ihara zeta function extending them.

**Proof.**  If $|u|_p<1$, then $|u^{p^n}|_p=|u|_p^{p^n}\to0$, so $Z\to1$.  If $u\in\mathbb Z_p^\times$ and $p$ is odd, write $u=\omega(u)\langle u\rangle$ with $\langle u\rangle\in1+p\mathbb Z_p$.  Then $u^{p^n}=\omega(u)^{p^n}\langle u\rangle^{p^n}=\omega(u)\langle u\rangle^{p^n}\to\omega(u)$ because $p^n\equiv1\pmod{p-1}$ and $\langle u\rangle^{p^n}\to1$ in $\mathbb Z_p$.  If $\omega(u)\ne1$, the limit is $(1-\omega(u))^{-2}$; if $\omega(u)=1$, the denominator tends to $0$ and $|Z_n|_p\to\infty$.  For $p=2$, $\omega(u)=1$ for every odd $u$ (since the residue field is $\mathbb F_2$), so the same computation gives divergence for every $u\in\mathbb Z_2^\times$. $\square$

The numerical check in `certify_output.txt` §8 illustrates this: for $p=3$, $u=2$ (so $\omega(2)=-1$) has $1-u^{3^n}$ a unit for all $n$ and $Z_n$ bounded; $u=4=1+3$ has $v_3(1-u^{3^n})=n+1$, so $v_3(Z_n)=-2(n+1)\to-\infty$; for $p=2$, every odd $u$ diverges with $v_2(1-u^{2^n})=n+O(1)$.

### 6.3 Newton polygons: cycle Laplacian and Ihara numerator

**Theorem 6.2 (cycle Laplacian characteristic polynomial).**  For $N\ge1$, with $\alpha_N+\alpha_N^{-1}=2-T$,
$$
\chi_N(T)=\det(T-\Delta_N)=\prod_{k=0}^{N-1}\bigl(T-2+\zeta_N^k+\zeta_N^{-k}\bigr)
=(-1)^{N-1}\bigl(2-\alpha_N^N-\alpha_N^{-N}\bigr).
\tag{6.5}
$$
If $N=p^n$, then the multiset of valuations of the nonzero roots of $\chi_N$ is
$$
\Bigl\{\frac{2}{\varphi(p^m)}:\ m=1,\dots,n\Bigr\},
\qquad \frac{2}{\varphi(p^m)}\text{ with multiplicity }\varphi(p^m).
\tag{6.6}
$$
Equivalently, the Newton polygon of $\chi_N(T)/T$ (lower convex hull of the coefficient valuations, with $T$-adic variable) has slopes $-\frac{2}{\varphi(p^m)}$ with horizontal lengths $\varphi(p^m)$.  The total valuation is $\sum_m\varphi(p^m)\frac{2}{\varphi(p^m)}=2n=v_p(N^2)$, in agreement with (6.3).

**Proof.**  Set $\lambda(z)=2-z-z^{-1}=-(1-z)(1-z^{-1})$.  Then
$$
T-\lambda(z)=\frac{z^2+(T-2)z+1}{z}=\frac{(z-\alpha_N)(z-\alpha_N^{-1})}{z},
$$
where $\alpha_N+\alpha_N^{-1}=2-T$.  Taking the product over $z^N=1$ and using $\prod_{z^N=1}(z-\alpha)=\pm(\alpha^N-1)$ and $\prod z=(-1)^{N-1}$ gives (6.5).  For $N=p^n$ and $z=\zeta^k$ of exact order $p^m$, $\lambda(z)=-(1-z)(1-z^{-1})$ has valuation $2v_p(1-z)$.  For a primitive $p^m$-th root of unity,
$$
\Phi_{p^m}(1)=p=\prod_{(u,p)=1}(1-\zeta_{p^m}^u),
$$
and all $\varphi(p^m)$ conjugates have the same valuation by Galois invariance, so $v_p(1-\zeta_{p^m})=1/\varphi(p^m)$.  There are $\varphi(p^m)$ elements of order $p^m$ in $\mathbb Z/p^n\mathbb Z$.  This proves (6.6); the determinant statement follows from the matrix-tree theorem or by evaluating the product. $\square$

**Theorem 6.3 (shifted Ihara numerator).**  Let $M\ge1$ and write $M=p^A M_0$ with $p\nmid M_0$.  The polynomial
$$
\frac{(1+v)^M-1}{v}=\prod_{\substack{d\mid M\\d>1}}\Phi_d(1+v)
$$
has Newton polygon (in the $v$-variable) with slopes
$$
-\frac{1}{\varphi(p^a)}\quad\text{with multiplicity }\varphi(p^a),\qquad a=1,\dots,A,
\tag{6.7}
$$
and slope $0$ with multiplicity $M-p^A$.  The root $v=0$ corresponding to $\zeta=1$ is not seen after dividing by $v$ (it has valuation $\infty$).  For $M=p^n$ there is no slope $0$; for the squared polynomial $(1-u^{p^n})^2$ (the Ihara/edge zeta numerator) all finite multiplicities double.

**Proof.**  The roots of $(1+v)^M-1$ are $\zeta-1$, $\zeta^M=1$.  If $\zeta$ has order $d>1$, write $d=p^ad_0$ with $p\nmid d_0$.  If $d_0=1$, then $v_p(\zeta-1)=1/\varphi(p^a)$ by the cyclotomic argument above.  If $d_0>1$, write $\zeta=\zeta_{p^a}\zeta_{d_0}$; modulo a prime above $p$, $\zeta_{p^a}\equiv1$ while $\zeta_{d_0}$ has order $d_0$ prime to $p$ and is not $1$, so $\zeta-1$ is a unit: $v_p(\zeta-1)=0$.  There are $\varphi(d)$ roots of order $d$; summing over $d\mid M$ with $d=p^a$ gives (6.7), and the remaining $M-1-(p^A-1)=M-p^A$ nonzero roots have valuation $0$. $\square$

The theorem is verified exactly by symbolic characteristic-polynomial computation for $p=2$ ($n\le5$), $p=3$ ($n\le4$), $p=5$ ($n\le3$), $p=7$ ($n\le2$); see `certify_output.txt` §6.  For example, for $p=3,n=2$ the cycle-Laplacian root valuations are $1$ (multiplicity $2$) and $1/3$ (multiplicity $6$), and the shifted Ihara slopes are $-1/2$ (multiplicity $2$) and $-1/6$ (multiplicity $6$).

**Remark 6.4 (relation to the p-adic circle).**  The eigenvalues of the cyclic graph Laplacian are (up to a unit) squares of the shifted roots of unity: $\lambda(\zeta)=-\zeta^{-1}(1-\zeta)^2$.  Thus the cycle-Laplacian Newton polygon is obtained from the Ihara numerator polygon by doubling all slopes.  This is the precise sense in which the naive cycle Laplacian is a "square" of the tree/edge zeta structure, while the scale-invariant operator $D^\alpha$ is a different (non-degenerate) limit.

---

## 7. p-adic interpolation of $\zeta_D$ and Newton polygons

### 7.1 Setup and Eulerian coefficients

Fix a prime $\ell\ne p$.  Put $m_\ell=\ell-1$ for $\ell$ odd and $m_2=2$.  Every $a\in\mathbb Z_\ell^\times$ has a unique Teichmüller decomposition
$$
a=\omega_\ell(a)\langle a\rangle,\qquad
\omega_\ell(a)^{m_\ell}=1,\quad \langle a\rangle\in1+\ell\mathbb Z_\ell
$$
(for $\ell=2$: $\mathbb Z_2^\times=\{\pm1\}\times(1+4\mathbb Z_2)$ and $m_2=2$).  Write
$$
L_p=\log_\ell\langle p\rangle,\qquad c=\alpha m_\ell L_p,\qquad
B=p^{1-\alpha r},\qquad C=(p-1)p^{-\alpha r}\quad(p\text{ is an }\ell\text{-adic unit}).
$$
For $r\in\{0,\dots,m_\ell-1\}$ and $s=r+m_\ell t$, $t\in\mathbb Z_\ell$, define the $\ell$-adic interpolation
$$
F_r(t)=\frac{p-1}{p^{\alpha r}e^{ct}-p}
=\frac{C}{e^{ct}-B}.
\tag{7.1}
$$
For integer $s\equiv r\pmod{m_\ell}$ this equals $\zeta_D(s)=(p-1)/(p^{\alpha s}-p)$ (evaluated in $\mathbb Q_\ell$); this is the sense in which $F_r$ interpolates the values of $\zeta_D$ on that residue class.  Note that the real-analytic function $s\mapsto(p-1)/(p^{\alpha s}-p)$ and the $\ell$-adic function $F_r$ are different functions: the former uses the real logarithm $\log p$, the latter the $\ell$-adic logarithm $L_p$.

**Theorem 7.1 (Eulerian expansion).**  Assume $B\ne1$.  Then $F_r$ is meromorphic on $\mathbb Z_\ell$ (analytic unless $e^{ct}=B$ has a solution $t\in\mathbb Z_\ell$), and its Taylor series at $0$ is
$$
F_r(t)=\sum_{n\ge0}a_nt^n,\qquad
a_n=\frac{C(-c)^nA_n(B)}{(1-B)^{n+1}n!},
\tag{7.2}
$$
where $A_n$ is the Eulerian polynomial ($A_0=1$, $A_1=1$, $A_2=1+t$, $A_3=1+4t+t^2,\dots$), with generating function
$$
\sum_{n\ge0}A_n(t)\frac{x^n}{n!}=\frac{1-t}{e^{x(t-1)}-t}.
\tag{7.3}
$$

**Proof.**  The identity (7.3) is the standard Eulerian generating function (checked symbolically for $n\le7$ in `certify_output.txt` §9).  Put $y=ct/(B-1)$ in (7.3) and multiply by $C$; since $e^{ct}-B$ is the denominator of $F_r$, one obtains (7.2).  Equivalently, expand $1/(e^{ct}-B)$ in powers of $e^{ct}-1$ and use the Stirling expansion $(e^{ct}-1)^j=j!\sum_{n\ge j}S(n,j)c^nt^n/n!$. $\square$

### 7.2 The generic case $B\not\equiv1\pmod\ell$

**Theorem 7.2 (first Newton slope, $\ell$ odd).**  Let $\ell$ be odd, $\ell\ne p$, $\alpha\in\mathbb Z_{>0}$, $r\in\mathbb Z$, and assume
$$
B=p^{1-\alpha r}\not\equiv1\pmod\ell .
\tag{7.4}
$$
Then $v_\ell(1-B)=0$, $v_\ell(p-1)=0$ (so $a_0$ is an $\ell$-adic unit), $F_r$ is analytic on $\mathbb Z_\ell$, and
$$
\sigma:=v_\ell(c)-\frac1{\ell-1}=v_\ell(\alpha)+v_\ell(L_p)-\frac1{\ell-1}>0,\qquad
v_\ell(a_n)\ge n\sigma\quad(n\ge1).
\tag{7.5}
$$
Moreover, for every $k\ge1$,
$$
v_\ell(a_{\ell^k})=\ell^k\sigma+\frac1{\ell-1},
\tag{7.6}
$$
and consequently the first slope of the Newton polygon of $F_r$ (lower convex hull of $(n,v_\ell(a_n))$) is exactly $\sigma$:
$$
\inf_{n\ge1}\frac{v_\ell(a_n)-v_\ell(a_0)}{n}=\sigma .
\tag{7.7}
$$
The infimum is not attained at any finite $n$: since $s_\ell(n)\ge1$, all ratios are $>\sigma$, while the chords from $(0,0)$ to $(\ell^k,v_\ell(a_{\ell^k}))$ have slopes $\sigma+1/((\ell-1)\ell^k)\to\sigma$.

**Proof.**  From (7.2),
$$
v_\ell(a_n)=v_\ell(p-1)+n\,v_\ell(c)+v_\ell(A_n(B))-(n+1)v_\ell(1-B)-v_\ell(n!).
$$
In the case (7.4), $v_\ell(1-B)=0$ and $v_\ell(p-1)=0$ (if $p\equiv1\pmod\ell$ then $B\equiv1$).  Since $B\in\mathbb Z_\ell^\times$ and $A_n$ has integer coefficients, $v_\ell(A_n(B))\ge0$.  By Legendre's formula $v_\ell(n!)=(n-s_\ell(n))/(\ell-1)$, where $s_\ell(n)$ is the sum of the base-$\ell$ digits.  Hence
$$
v_\ell(a_n)\ge n\,v_\ell(c)-\frac{n-s_\ell(n)}{\ell-1}
=n\sigma+\frac{s_\ell(n)}{\ell-1}\ge n\sigma ,
$$
proving the lower bound.  For the exact values at $n=\ell^k$, use the congruence
$$
A_{\ell^k}(t)\equiv(1-t)^{\ell^k-1}\pmod\ell .
\tag{7.8}
$$
Indeed, by Worpitzky's identity $\sum_{m\ge0}m^n t^m=tA_n(t)/(1-t)^{n+1}$; for $n=\ell^k$ Fermat's little theorem gives $m^{\ell^k}\equiv m\pmod\ell$, so $tA_{\ell^k}(t)/(1-t)^{\ell^k+1}\equiv t/(1-t)^2\pmod\ell$, giving (7.8).  For $B\in\mathbb F_\ell^\times\setminus\{1\}$, $B^{\ell^k}=B$, hence
$$
A_{\ell^k}(B)\equiv (1-B)^{\ell^k-1}=\frac{1-B^{\ell^k}}{1-B}=1\pmod\ell,
$$
so $v_\ell(A_{\ell^k}(B))=0$.  Also $s_\ell(\ell^k)=1$ and $v_\ell((\ell^k)!)=(\ell^k-1)/(\ell-1)$.  Substituting into (7.2) gives
$$
v_\ell(a_{\ell^k})=v_\ell(p-1)+\ell^kv_\ell(c)-\frac{\ell^k-1}{\ell-1}
=\ell^k\sigma+\frac1{\ell-1},
$$
which is (7.6) (recall $v_\ell(p-1)=0$).  Dividing by $\ell^k$ gives $\sigma+1/((\ell-1)\ell^k)\to\sigma$, while the lower bound shows no ratio is below $\sigma$; hence (7.7). $\square$

**Remark 7.3 (cross-check with the note `padic_prime_zeta_note.md`).**  For $\alpha=1$ and odd $\ell$, $c=m_\ell L_p$ with $m_\ell=\ell-1$ an $\ell$-adic unit, so
$$
\sigma=v_\ell(L_p)-\frac1{\ell-1}=q_p-\frac1{\ell-1},
\qquad q_p=v_\ell(p^{\ell-1}-1)=v_\ell(\log_\ell\langle p\rangle).
$$
This is exactly the local Fermat-quotient slope of Proposition 2.1 of the note.  Taking the minimum over prime bases $p$ (primes in non-Teichmüller classes modulo $\ell^2$ have $q_p=1$) yields $1-1/(\ell-1)$, the universal stable slope of the note.  For $\ell=2$, $\alpha=1$, the single local factor $p^{-r-mt}$ has $c_p=2L_p$, $q_p=v_2(c_p)=1+v_2(L_p)\ge3$, hence slope $q_p-1=v_2(L_p)\ge2$; the minimum $2$ is attained for $p\equiv3,5\bmod8$, matching the note's $\sigma_2=2$.  For our global interpolation $F_r$ of $\zeta_D$, however, the additional denominator $1-B$ can lower the slope when $B\equiv1\pmod2$ (as happens for $p=5$ in §7.4, where the first slope is $1$), so the $\ell=2$ case is not uniform.  Thus Theorem 7.2 gives a single-factor proof of the lower bound behind the note's observed first slopes for odd $\ell$; the full Newton polygon of the Haar/Mellin average $H_\ell$ is a separate question (direction d1).

### 7.3 The boundary case $B\equiv1\pmod\ell$

Write $\delta=v_\ell(1-B)\ge1$ (so $B\in1+\ell\mathbb Z_\ell$ for $\ell$ odd) and $\gamma=v_\ell(c)$.  Then $\log_\ell B$ exists and
$$
e^{ct}=B \iff t=t_0:=\frac{\log_\ell B}{c}=\frac{1-\alpha r}{\alpha m_\ell}\in\mathbb Q_\ell
\tag{7.9}
$$
(provided $\ell$ is odd; for $\ell=2$ one uses $\exp:4\mathbb Z_2\to1+4\mathbb Z_2$).  Thus $F_r(t)=C/(e^{ct}-B)$ has at most one pole in $\mathbb Q_\ell$, at $t_0$.  Its valuation is
$$
v_\ell(t_0)=v_\ell(1-B)-v_\ell(c)=\delta-\gamma .
\tag{7.10}
$$

**Theorem 7.4 (trichotomy).**  Let $\ell$ be odd and suppose $B\equiv1\pmod\ell$ (i.e. $\delta\ge1$).  Then:
1. If $\delta>\gamma$, then $t_0\in\ell\mathbb Z_\ell$ is a simple pole of $F_r$ inside the open unit disc; the first Newton slope is
   $$
   \sigma_{\rm first}=-\ v_\ell(t_0)=\gamma-\delta<0,
   $$
   and $v_\ell(a_n)=-n v_\ell(t_0)+O(1)$ with slope $\gamma-\delta$.
2. If $\delta=\gamma$, then $t_0$ is a simple pole on the unit circle $|t_0|_\ell=1$; the Taylor series has radius $1$, the coefficients are bounded, and the first Newton slope is $0$.
3. If $\delta<\gamma$, then $t_0$ lies outside the closed unit disc; $F_r$ is analytic on $\mathbb Z_\ell$, all Newton slopes are $\ge0$, and the exact first slope depends on the Eulerian values $A_n(B)$ (examples below).  In particular the generic formula $\sigma=\gamma-1/(\ell-1)$ need not hold in this case.

**Proof.**  The unique zero of $e^{ct}-B$ in $\ell\mathbb Z_\ell$ is $t_0=\log_\ell B/c$; its valuation is $\delta-\gamma$ by (7.10).  If $v_\ell(t_0)>0$, the pole is inside the unit disc; expand $1/(t-t_0)$ at $0$ to get $a_n\sim -\mathrm{Res}\cdot t_0^{-n-1}$, so $v_\ell(a_n)$ is asymptotically linear with slope $-v_\ell(t_0)=\gamma-\delta$.  If $v_\ell(t_0)=0$, the pole is on the unit circle; the Taylor series converges on the open unit disc, and the coefficients are bounded above and below along the pole contribution, giving first slope $0$.  If $v_\ell(t_0)<0$, the pole is outside the closed unit disc, so $F_r$ is analytic on a disc of radius $>1$ and all coefficients satisfy $v_\ell(a_n)\ge -o(n)$, i.e. all slopes are nonnegative. $\square$

**Examples (exact valuations from `certify_output.txt` §7).**

| $\ell$ | $p$ | $\alpha$ | $r$ | $\delta=v_\ell(1-B)$ | $\gamma=v_\ell(c)$ | $v_\ell(t_0)$ | first slope | $v_\ell(a_n)$ pattern |
|---|---|---|---|---|---|---|---|---|
| 7 | 2 | 2 | 2 | 1 | 1 | 0 | 0 | $-1$ for all $n$ |
| 5 | 11 | 2 | 0 | 1 | 1 | 0 | 0 | $0$ for all $n$ |
| 5 | 11 | 2 | 3 | 2 | 1 | 1 | $-1$ | $-1-n$ |
| 3 | 7 | 2 | 0 | 1 | 1 | 0 | 0 | $0$ for all $n$ |
| 3 | 7 | 2 | 2 | 2 | 1 | 1 | $-1$ | $-1-n$ |

In the first, second and fourth rows the pole is on the boundary and the coefficients have constant valuation; in the third and fifth rows the pole is inside and the slope is $-1$.

### 7.4 The case $\ell=2$

For $\ell=2$ one always has $B$ odd, hence $\delta=v_2(1-B)\ge1$; the generic case $\delta=0$ never occurs.  The Eulerian formula (7.2) remains valid, with $c=2\alpha L_p$ and $L_p=\log_2\langle p\rangle\in4\mathbb Z_2$.  Exact computations give:

| $p$ | $\alpha$ | $r$ | $\delta$ | $\gamma$ | $v_2(a_n)$ pattern | first slope |
|---|---|---|---|---|---|---|
| 3 | 2 | 0,1,2 | 1 | 4 | $0,3,7,9,14,16,19,21,\dots$ | $3$ |
| 5 | 2 | 0,1,2 | 2 | 4 | $2n$ for all $n$ | $2$ |
| 7 | 2 | 0,1 | 1 | 5 | $0,4,10,12,19,21,\dots$ | $4$ |
| 3 | 1 | 0,2 | 1 | 3 | $0,2,5,6,10,11,\dots$ | $2$ |
| 5 | 1 | 0 | 2 | 3 | $n$ for all $n$ | $1$ |
| 7 | 1 | 0 | 1 | 4 | $0,3,8,9,15,16,\dots$ | $3$ |

For $p=5$ one can prove the pattern directly from the generating function (7.3).  Here $B=5^{1-\alpha r}\equiv5\pmod8$, so $d:=B-1$ has $v_2(d)=2$.  Putting $w=(e^{dx}-1)/d$, the Eulerian generating function gives
$$
\sum_{n\ge0}A_n(B)\frac{x^n}{n!}
=\frac{1-B}{e^{x(B-1)}-B}
=\frac{d}{B-e^{dx}}
=\frac{1}{1-w}.
$$
The coefficient of $x^n$ in $w$ is $d^{n-1}/n!$, whose $2$-adic valuation is $2(n-1)-v_2(n!)=n-2+s_2(n)$, equal to $0$ for $n=1$ and at least $1$ for $n\ge2$.  Hence $w\equiv x\pmod2$, so
$$
\sum_{n\ge0}A_n(B)\frac{x^n}{n!}\equiv\frac{1}{1-x}=\sum_{n\ge0}x^n\pmod2,
$$
and $A_n(B)/n!$ is a $2$-adic unit for every $n\ge0$, i.e. $v_2(A_n(B))=v_2(n!)$.  Therefore
$$
v_2(a_n)=v_2(p-1)+n\gamma-v_2(n!)-(n+1)\delta+v_2(A_n(B))
=2+4n-2(n+1)=2n\quad(\alpha=2),
$$
and similarly $v_2(a_n)=n$ for $\alpha=1$.  For $p=3,7$ the Eulerian values have extra $2$-adic divisibility; the first slopes are $3$ and $4$ for $\alpha=2$ (and $2,3$ for $\alpha=1$), matching $v_2(c)-1$ in these cases.  There is no single formula in terms of $\gamma,\delta$ alone for $\ell=2$.

### 7.5 Obstruction: the finite-level zetas have no $\ell$-adic limit

Although $\zeta_n(s)\to\zeta_D(s)$ archimedeanly for $\operatorname{Re}s>1/\alpha$ and every integer $s$, the convergence is not $\ell$-adic for any $\ell\ne p$.  Indeed, for integer $s$ with $B=p^{1-\alpha s}\ne1$,
$$
\zeta_D(s)-\zeta_n(s)=\sum_{j>n}\varphi(p^j)p^{-\alpha js}
=(1-p^{-1})\frac{B^{n+1}}{1-B}.
\tag{7.11}
$$
Since $B\in\mathbb Q_\ell^\times$ is a unit, $|B^{n+1}|_\ell=1$.  If $B\not\equiv1\pmod\ell$, then $|1-B|_\ell=1$, so the tail has constant nonzero absolute value; if $B\equiv1\pmod\ell$, then $|1-B|_\ell<1$, so the tail's absolute value grows like $\ell^{n\delta}$.  In neither case does the tail tend to $0$ in $\mathbb Q_\ell$.  Thus the p-adic interpolation $F_r$ of §7 is an interpolation of the limiting rational function $\zeta_D$, not the $\ell$-adic limit of the finite-level $\zeta_n$ (which does not exist).  This is the exact analogue of the non-convergence of the finite truncations $P_X$ in §2 of the note.

### 7.6 The finite-level zeta polynomial in $X=p^{-\alpha s}$

At finite level,
$$
\zeta_n(s)=(1-p^{-1})\sum_{j=1}^n (p^{1-\alpha s})^j
=(1-p^{-1})\frac{pX(1-(pX)^n)}{1-pX},\qquad X=p^{-\alpha s}.
\tag{7.12}
$$
As a polynomial in $X$, its roots are $X=0$ (simple) and $X=p^{-1}\eta$ with $\eta^n=1$, $\eta\ne1$.  All these roots have $v_p(X)=-1$ (or $\infty$ for $X=0$), so the Newton polygon in $X$ is flat of slope $1$ (in the convention of coefficient index) — the finite-level zeta polynomial is p-adically uniform.  The non-trivial Newton structure appears after the change of variable $X=p^{1-\alpha s}$ and interpolation in $s$ (Theorem 7.2), or in the eigenvalue variable (Theorem 6.2).

---

## 8. What is p-adic analogue, what is new, what fails

### 8.1 Analogy table (Laplacian, $\alpha=2$)

| | Archimedean circle $S^1(L)$, $L=2\pi R$ | p-adic circle $\mathbb Z_p$ |
|---|---|---|
| characters | $e^{2\pi ikx/L}$, $k\in\mathbb Z$ | $\chi_\xi(x)=e^{2\pi i\{\xi x\}_p}$, $\xi\in\mathbb Q_p/\mathbb Z_p$ |
| spectrum | $0$; $(2\pi k/L)^2$, mult $2$ | $0$; $p^{2j}$, mult $\varphi(p^j)$ |
| heat trace | $\theta(t)=\sum_{k\in\mathbb Z}e^{-t(2\pi k/L)^2}$ | $H(t)=1+\sum_{j\ge1}\varphi(p^j)e^{-tp^{2j}}$ |
| small $t$ | $R\sqrt{\pi/t}\sum_{m\in\mathbb Z}e^{-\pi^2R^2m^2/t}\sim R\sqrt{\pi}\,t^{-1/2}$ | $t^{-1/2}P(\log_p t)+\sum_{m\ge1}\frac{(-1)^m}{m!}\zeta_D(-m)t^m$ |
| spectral zeta | $2R^{2s}\zeta_{\mathbb R}(2s)$ | $(p-1)/(p^{2s}-p)$ |
| poles | $s=1/2$ only, residue $R$ | $s_k=(1+2\pi ik/\log p)/2$, $k\in\mathbb Z$, all residues $(1-p^{-1})/(2\log p)$ |
| zeros | trivial zeros of $\zeta_{\mathbb R}(2s)$ | none |
| functional equation | completed $\zeta$ symmetric $s\leftrightarrow1/2-s$ | none; periodicity $s\mapsto s+\pi i/\log p$ |
| Weyl law | $N(\Lambda)\sim L\sqrt{\Lambda}/\pi$ | $N(\Lambda)=p^{\lfloor(\log_p\Lambda)/2\rfloor}$; accumulation set $[1/p,1]$ |
| radius | continuous $R>0$ | only $v_p(R)\in\mathbb Z$ |
| determinant | $L^2=4\pi^2R^2$ | $p^{2/(p-1)}$ |
| Casimir energy | $-1/(12R)$ | $-p/(2(p+1))$ |
| finite-level zeta | finite sum (entire in $s$) | $\zeta_n(s)$ entire, all zeros on $\operatorname{Re}s=1/2$ |

### 8.2 New results in this report

- Explicit Plancherel/Fourier inversion with uniform partial sums for all four p-adic circles (§1), and the exact duality/spectrum table.
- Integral representation $D^\alpha=B^\alpha+I-P_0$ and the $\mathbb Q_p$-Vladimirov restriction formula (Theorem 2.2).
- Closed forms for the heat kernel $K_t(x)$ and Green kernel $G(x)$ in terms of $v_p(x)$ (Theorems 3.1, 4.5).
- Exact Mellin expansion (3.5)–(3.9) with a positive nonconstant periodic profile $P$, and certified intervals for its extrema (Table 1), yielding the sharp failure of a constant Weyl law (Theorem 3.5).
- Exact pole lattice, residues, determinant and Casimir energy of $\zeta_D$ (Theorem 4.1); all zeros of the finite-level zeta on the critical line (Theorem 4.3); meromorphic continuation and residues of the ball zeta $\zeta_B$ (Theorem 4.4).
- Ihara=unweighted edge zeta identity, profinite boundary limit (Theorem 6.1), exact Newton polygons for $\Delta_n$ (Theorem 6.2) and the shifted Ihara numerator (Theorem 6.3).
- Eulerian coefficient formula, first-slope theorem for the p-adic interpolation of $\zeta_D$ in the generic case (Theorem 7.2), trichotomy for the boundary case (Theorem 7.4), $\ell=2$ examples, and the non-commutation obstruction (7.11).

### 8.3 What fails to have a p-adic counterpart

1. **No constant Weyl law / no unique heat coefficient.**  The ratio $N(\Lambda)/\Lambda^{1/\alpha}$ has the full interval $[1/p,1]$ as accumulation set, and $t^{1/\alpha}H(t)$ oscillates between positive constants $\min P,\max P$; the archimedean Poisson dual sum is exponentially small, whereas the p-adic leading coefficient is a nonconstant Fourier series whose coefficients $\Gamma(s_k)$ decay only exponentially in $|k|$ (and the $k=0$ and $k=\pm1$ coefficients are of the same order for large $p$).
2. **No continuous radius.**  The p-adic circle spectrum depends only on $v_p(R)$; $R\mapsto\zeta_{D,R}$ is a discrete family.  There is no continuous analogue of the archimedean modulus $R$.
3. **No single pole and no functional equation.**  $\zeta_D$ has an infinite lattice of poles on $\operatorname{Re}s=1/\alpha$ and is periodic in the imaginary direction; there is no $s\leftrightarrow1/2-s$ symmetry and no trivial zeros.
4. **The naive finite-difference cycle Laplacian has no scale-invariant p-adic limit.**  On $C_{p^n}$ the eigenvalues $2-\zeta^k-\zeta^{-k}$ have p-adic valuation $2/\varphi(p^m)$ for $\zeta^k$ of order $p^m$; these valuations tend to $0$ as $m\to\infty$, so the eigenvalues approach the unit circle ($|\lambda|_p\to1$) and the Newton slopes accumulate at $0$ (while the complex spectrum fills $[0,4]$).  The scale-invariant Vladimirov operator $D^\alpha$ has eigenvalues $p^{\alpha m}$ with $v_p=-\alpha m\to-\infty$ (so $|p^{\alpha m}|_p\to\infty$); the two discretisations are genuinely different.
5. **No analytic profinite Ihara zeta.**  The pointwise limit (6.4) is $1$ on the open unit disc and discontinuous/divergent on the boundary; there is no analytic function on a p-adic disc extending it.  For $p=2$ every unit diverges.
6. **The finite-level zetas do not converge $\ell$-adically.**  Equation (7.11): the archimedean limit exists, but the $\ell$-adic tail has constant or growing absolute value.  The p-adic interpolation of $\zeta_D$ must be defined from the limiting rational function, not from the finite-level sequence.
7. **At $\ell=p$ there is no analytic interpolation in $s$.**  $p^{\alpha s}$ is not $p$-adically analytic in $s\in\mathbb Z_p$ because $p$ is not a unit; the interpolation of §7 requires $\ell\ne p$.  At negative integers, $\zeta_D(-m)\to0$ $p$-adically with $v_p=\alpha m$, but this does not extend to an analytic function of $s$ in the naive sense.

### 8.4 What is genuinely a p-adic analogue versus a new p-adic phenomenon

- The mass tower $m_j=p^{\alpha j/2}$ with multiplicity $\varphi(p^j)$ is a direct analogue of the KK mode tower; the heat trace, spectral zeta, determinant and Casimir energy are direct analogues of the archimedean formulas.
- The pole lattice, the log-periodic profile $P$, the quantised radius, the degeneracy of the cycle Laplacian and the failure of the $\ell$-adic finite-level limit are genuinely p-adic phenomena with no archimedean counterpart.
- The Eulerian slope theorem (Theorem 7.2) is a p-adic local statement; its relation to the Fermat quotient slope of the note is an analogue of the Kubota--Leopoldt/Fermat quotient mechanism, not an archimedean statement.

---

## 9. Proved / computed / open ledger

### 9.1 Proved (self-contained in this report)

| item | statement | location |
|---|---|---|
| Fourier-Plancherel on $C_n,\mathbb Z_p,\mathbb Q_p/\mathbb Z_p$, uniform partial sums | Theorem 1.1 | §1.3 |
| Spectrum of $D^\alpha$ and $D_n^\alpha$ | Theorems 2.1, §2.3 | §2 |
| Integral representation $D^\alpha=B^\alpha+I-P_0$ and $\mathbb Q_p$-restriction | Theorem 2.2 | §2.2 |
| Explicit heat kernel $K_t(x)$ and limits | Theorem 3.1 | §3.1 |
| Functional equation and finite iteration for $H(t)$ | Proposition 3.2 | §3.2 |
| Exact Mellin expansion, periodic positive profile $P$, nonconstant asymptotics | Theorem 3.3 | §3.3 |
| Weyl law and accumulation interval $[1/p,1]$ | Theorem 3.5 | §3.4 |
| Pole lattice, residues, determinant, Casimir, integer values of $\zeta_D$ | Theorem 4.1 | §4.1 |
| Finite-level zeta zeros all on $\operatorname{Re}s=1/\alpha$ | Theorem 4.3 | §4.2 |
| Meromorphic continuation and residues of $\zeta_B$ | Theorem 4.4 | §4.3 |
| Explicit Green kernel | Theorem 4.5 | §4.4 |
| Ihara=unweighted edge zeta, spanning trees | §6.1 | §6.1 |
| Profinite Ihara limit | Theorem 6.1 | §6.2 |
| Cycle Laplacian characteristic polynomial and Newton slopes | Theorem 6.2 | §6.3 |
| Shifted Ihara numerator Newton slopes | Theorem 6.3 | §6.3 |
| Eulerian coefficient formula | Theorem 7.1 | §7.1 |
| First Newton slope for $B\not\equiv1\pmod\ell$ | Theorem 7.2 | §7.2 |
| Trichotomy for $B\equiv1\pmod\ell$ | Theorem 7.4 | §7.3 |
| $\ell=2$ exact patterns (including $p=5$ identity) | §7.4 | §7.4 |
| Non-convergence of finite-level zetas $\ell$-adically | §7.5 | §7.5 |

### 9.2 Computed / certified (reproducible by `python3 certify.py`)

- Finite-level spectra, multiplicities, heat traces, spectral zeta partial sums and analytic tail bounds for $p=2,3,5$.
- Functional equation residual and Mellin residue expansion through $O(t^3)$ for $p=2,3,5$.
- Certified intervals for $\min P,\max P$ (Table 1) for $p=2,3,5,7,11$, $\alpha=1,2$, with explicit tail and Lipschitz bounds (grid 20001; floating safety $10^{-11}(1+80)$).
- Weyl law sample ratios; exact finite-level counting.
- $\zeta_B$ direct vs continuation, residues at $s=1/2,-1/2,-3/2,-5/2$, $\zeta_B(0)=-1$, $\zeta_B'(0)$ and determinant bounds.
- Finite-level zeta zeros (numerically at $10^{-71}$), boundary values, integer values, determinants, Casimir values.
- Exact characteristic polynomials of $\Delta_n$ and Newton slopes for $(p,n)$ in the tested range; exact shifted Ihara slopes; $Q(0)=\pm N^2$ and $v_p(Q(0))=2n$.
- Exact Eulerian coefficient valuations and stability checks for 30 interpolation cases; exact identities $v(a_{\ell^k})=\ell^k\sigma+1/(\ell-1)$ in the $\delta=0$ cases; residue/divergence patterns in the $\delta>0$ cases; $\ell=2$ patterns.
- Profinite Ihara valuations for $p=2,3,5$; Eulerian generating-function identities for $n\le7$ and $A_{\ell^k}(t)\equiv(1-t)^{\ell^k-1}\pmod\ell$ for $\ell=2,3,5$, $k\le2$.
- Heat kernel and Green kernel direct character sums vs shell formulas for $p=2,n=3$ and $p=3,n=2$.

### 9.3 Open questions

1. **Full Newton polygon of $\zeta_D$ interpolation for $\delta>0$.**  In Theorem 7.4(3), the first slope for $\delta<\gamma$ depends on the Eulerian values $A_n(B)$; a general formula in terms of $B$, $\ell$ and $\alpha$ is not proved here (examples suggest a case-dependent $p$-adic congruence problem).  For $\ell=2$ the $p=3,7$ patterns likewise need a general Eulerian valuation theorem.
2. **$\ell=p$ interpolation.**  Is there a natural $p$-adic analytic object interpolating $\zeta_D(-m)$ or the coefficients of $F_r$ at $\ell=p$ (e.g. in an Iwasawa algebra or over a ramified extension)?  The naive $s\mapsto p^{\alpha s}$ does not exist $p$-adically.
3. **Full Newton polygon of $H_\ell$ (note Question 2).**  We prove the single-factor slopes and explain the universal bound; the complete lower convex hull of the Haar/Mellin average $H_\ell$ (all subsequent slopes) is left to direction d1 and remains open here.
4. **Canonical renormalised $P(s)$.**  Our results give a clean local-factor theory and identify the exact obstruction to $\ell$-adic finite-level limits; whether a canonical finite-part/discrepancy renormalisation of the prime zeta exists is still open (as in the note).
5. **Relation to Bruhat--Tits tree and Hecke operators.**  The boundary $\mathbb Z_p$ of the $(p+1)$-regular tree carries $D^\alpha$; identifying the tree Hecke operator/Ihara zeta of tree quotients with the compact-circle spectral data is a separate direction (d7).
6. **Higher-dimensional p-adic tori.**  Replace $\mathbb Z_p$ by $\mathbb Z_p^d$; the dual is $\mathbb Q_p^d/\mathbb Z_p^d$, eigenvalues $|{\xi}|_p^\alpha$ with $|{\xi}|_p=\max_i|\xi_i|_p$; the pole lattice becomes multidimensional and the counting function involves a higher-dimensional Eulerian/geometric sum.  Not treated here.
7. **Berkovich/rigid geometry of the p-adic circle.**  The profinite limit and log-periodic heat trace should have a Berkovich skeleton interpretation; this is not developed here.

---

## 10. Files

- `certify.py` — self-contained Python script (mpmath 70 dps, sympy, exact `Fraction`/integer arithmetic) reproducing all computations.
- `certify_output.txt` — saved output of `python3 certify.py` (532 lines; sections 1, 1b, 1c, 1d, 2–9).
- `report.md` — this report.

*Honest note on certification.*  Exact rational identities (Newton slopes, valuations, Eulerian congruences, determinants) are proved symbolically/integer arithmetic.  The certified intervals for $\min P,\max P$ use exact analytic tail and Lipschitz bounds together with 70-digit floating-point evaluation; the only non-interval-arithmetic step is the floating evaluation of $\Gamma(\frac12+iy)$ and trigonometric sums, for which a conservative $10^{-11}$ margin is added.  The residue checks at poles use a finite step $\varepsilon=10^{-7}$ and are agreement checks, not interval enclosures; the exact residue formulas are proved analytically.
