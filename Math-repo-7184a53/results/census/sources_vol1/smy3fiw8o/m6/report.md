# Fractional calculus in the Hardy–Beurling–Nyman space: sharp Hadamard–Sobolev thresholds, fractional-difference smoothing, and no-go results for RH

## Abstract

We study two natural fractional-calculus families acting on the Hardy-space form of the Beurling–Nyman–Báez-Duarte criterion for the Riemann hypothesis (RH):

1. the shifted Hadamard–Mellin fractional integral/derivative family \(J^\alpha=(1+z\partial_z)^{-\alpha}\) on the Hardy–Hilbert space \(H^2(\mathbb D)\);
2. the Grünwald–Letnikov fractional backward-difference family \(L^\beta=(I-S)^\beta\), multiplication by the principal branch of \((1-z)^\beta\).

Let
\[
h_k(z)=\frac1{1-z}\log\!\left(\frac{1+z+\cdots+z^{k-1}}{k}\right),\qquad k\ge2,
\]
and \(N=\operatorname{span}\{h_k:k\ge2\}\). By the Nyman–Beurling–Báez-Duarte–Noor theorem, RH is equivalent to the density of \(N\) in \(H^2(\mathbb D)\).

Our main findings are exact, not heuristic.

* Every \(h_k\) belongs to the Hadamard–Sobolev space \(H^{2,\alpha}\) exactly for \(0\le\alpha<1/2\), and at the critical order \(\alpha=1/2\) one has the exact divergence
  \[
  \sum_{n\le N}(n+1)^{2\alpha}|c_n(k)|^2
  =\frac{k^2-1}{12}\log N+O_k(1)
  \quad(\alpha=\tfrac12).
  \]
  Every nonzero finite linear combination of the \(h_k\)'s has a logarithmic boundary singularity and therefore lies in no \(H^{2,\alpha}\) with \(\alpha\ge1/2\).
* Consequently, for \(\alpha\ge1/2\), the fractional derivative \(D_H^\alpha\) cannot be applied to any nonzero element of \(N\) inside \(H^2\); fractional-derivative criteria of order \(\ge1/2\) on these generators are therefore ill-posed or vacuous.
* Any hypothetical orthogonal obstruction \(w\in N^\perp\setminus\{0\}\) has Hadamard–Sobolev regularity at most \(1/2\): for every \(\alpha>1/2\),
  \[
  N^\perp\cap H^{2,\alpha}=\{0\}
  \]
  unconditionally. Hence the fractional integrals \(J^\alpha N\) are dense in \(H^2\) for every \(\alpha>1/2\) **without any RH hypothesis**, so density of \(J^\alpha N\) for \(\alpha>1/2\) cannot characterize RH.
* For \(0\le\alpha<1/2\), density of the fractional derivatives \(D_H^\alpha N\) in \(H^2\) is a sufficient condition for RH; more precisely, failure of RH implies every \(D_H^\alpha N\), \(0\le\alpha<1/2\), is non-dense. Whether RH implies density of \(D_H^\alpha N\) is left open.
* For the fractional difference \(L^\beta=(I-S)^\beta\), density of \(L^\beta N\) is equivalent to RH at \(\beta=0\), follows from RH for every \(\beta>0\), and is **unconditional for every \(\beta\ge1\)**; thus all \(\beta\ge1\) density criteria are vacuous. The exact status at the endpoints \(0<\beta<1\) and at the critical Hadamard order \(\alpha=1/2\) remains open.
* Finite truncations \(N_K=\operatorname{span}\{h_2,\dots,h_K\}\) never contain the constant \(1\), and in fact \(N_K\cap H^{2,1/2}=\{0\}\); finite fractional data at or above order \(1/2\) cannot certify RH.

RH itself is never proved here and remains an open hypothesis wherever invoked. All numerical checks in the accompanying script are corroborative only.

---

## 1. Function spaces, fractional operators, and branch conventions

### 1.1. Hardy space

Let \(\mathbb D=\{z\in\mathbb C:|z|<1\}\), \(\mathbb T=\partial\mathbb D\), and let \(S\) denote the unilateral shift \(Sf(z)=zf(z)\). The Hardy–Hilbert space is
\[
H^2(\mathbb D)=\left\{f(z)=\sum_{n=0}^{\infty}a_n z^n:\ \|f\|_2^2:=\sum_{n=0}^{\infty}|a_n|^2<\infty\right\}.
\]
We identify functions in \(H^2(\mathbb D)\) with their radial boundary values in \(L^2(\mathbb T)\). The inner product is
\[
\langle f,g\rangle=\sum_{n=0}^{\infty}a_n\overline{b_n}.
\]
All analytic branches below are principal. In particular, for \(w=1-z\) with \(\operatorname{Re}(1-z)>0\) inside \(\mathbb D\), \(\arg(1-z)\in(-\pi/2,\pi/2)\), and \((1-z)^\beta=e^{\beta\log(1-z)}\).

### 1.2. Shifted Hadamard–Mellin fractional operators

Let \(E=z\frac{d}{dz}\) be the dilation generator, \(Ez^n=nz^n\). We use the shifted Hadamard–Mellin integral of order \(\alpha\ge0\):
\[
\mathcal J^\alpha f(z):=\sum_{n=0}^{\infty}(n+1)^{-\alpha}a_nz^n,
\qquad
\mathcal D_H^\alpha f(z):=\sum_{n=0}^{\infty}(n+1)^\alpha a_nz^n .
\tag{1.1}
\]
Thus \(\mathcal J^\alpha=(1+E)^{-\alpha}\) and \(\mathcal D_H^\alpha=(1+E)^\alpha\) wherever the series lies in \(H^2\). On monomials \(z^n\) with \(n\ge1\), \(\mathcal J^\alpha z^n=n^{-\alpha}z^n\), which is precisely the action of the Hadamard fractional integral
\[
(I_{0+}^{\alpha;H}f)(x)=\frac1{\Gamma(\alpha)}\int_0^x\left(\log\frac{x}{t}\right)^{\alpha-1}f(t)\frac{dt}{t}
\]
from the survey [S, eq. (2.5)]. The shift \(n\mapsto n+1\) is the standard regularization of the zero mode; it preserves the semigroup law and all exponent thresholds and avoids the logarithmic divergence of the Hadamard integral at the constant mode.

For \(\alpha\ge0\) define the fractional Hardy–Sobolev spaces
\[
H^{2,\alpha}:=\left\{f(z)=\sum_{n\ge0}a_nz^n:\ 
\|f\|_{H^{2,\alpha}}^2:=\sum_{n=0}^{\infty}(n+1)^{2\alpha}|a_n|^2<\infty\right\},
\tag{1.2}
\]
so \(H^{2,0}=H^2\). Its dual is denoted \(H^{-2,\alpha}\), with norm
\[
\|f\|_{H^{-2,\alpha}}^2=\sum_{n=0}^{\infty}(n+1)^{-2\alpha}|a_n|^2 .
\tag{1.3}
\]
Because \((n+1)\) is dimensionless in the unit disk, no physical units enter these norms. If a scaling radius \(R\) is introduced, \(n+1\asymp |\xi|\) is the boundary frequency and the operator has dimension frequency\(^\alpha\).

For \(\alpha\ge0\), \(\mathcal J^\alpha:H^2\to H^2\) is bounded, injective, self-adjoint, compact when \(\alpha>0\), and satisfies
\[
\mathcal J^\alpha\mathcal J^\beta=\mathcal J^{\alpha+\beta},\qquad
\mathcal J^\alpha(H^2)=H^{2,\alpha}.
\tag{1.4}
\]
Its inverse on \(H^{2,\alpha}\) is \(\mathcal D_H^\alpha\).

### 1.3. Grünwald–Letnikov fractional backward difference

For \(\beta\ge0\) define
\[
L^\beta f:=(I-S)^\beta f,\qquad
L^\beta f(z)=(1-z)^\beta f(z)=\sum_{j=0}^{\infty}(-1)^j\binom{\beta}{j}z^j f(z).
\tag{1.5}
\]
Since \(|1-z|\le2\) in \(\mathbb D\), \((1-z)^\beta\in H^\infty(\mathbb D)\) and
\[
L^\beta L^\gamma=L^{\beta+\gamma},\qquad \|L^\beta\|\le2^\beta .
\tag{1.6}
\]
This is the analytic generating-function form of the Grünwald–Letnikov fractional backward difference of order \(\beta\).

### 1.4. The Beurling–Nyman generators

For \(k\ge2\), set
\[
h_k(z):=\frac1{1-z}\log\!\left(\frac{1+z+\cdots+z^{k-1}}{k}\right)
=\frac1{1-z}\log\!\left(\frac{1-z^k}{k(1-z)}\right),
\tag{1.7}
\]
and
\[
N:=\operatorname{span}_{\mathbb C}\{h_k:k\ge2\}\subset H^2(\mathbb D).
\tag{1.8}
\]
Both \(h_k\in H^2(\mathbb D)\) and the following criterion hold.

### 1.5. Classical external inputs

We use the following established results as external tools; none is reproved here except where an elementary calculation is included.

**Classical Theorem 1.1 (Beurling–Nyman–Báez-Duarte–Noor).**
The Riemann hypothesis holds if and only if the constant function \(1\) belongs to the closure of \(N\) in \(H^2(\mathbb D)\), equivalently if and only if \(N\) is dense in \(H^2(\mathbb D)\). See Nyman [N], Beurling [B], Báez-Duarte [BD], and Noor [No1, Theorems 6 and 8].

**Classical Theorem 1.2 (Noor).**
Let \(g_k:=(I-S)h_k\). Then
\[
\operatorname{span}\{g_k:k\ge2\}\ \text{is dense in }H^2(\mathbb D)
\tag{1.9}
\]
without any hypothesis on RH. This is Noor [No1, Theorem 9 and Lemma 11]. Its proof uses the convergent prime-number-theorem series
\[
\sum_{m=1}^{\infty}\frac{\mu(m)}{m}=0,
\qquad
\sum_{m=1}^{\infty}\frac{\mu(m)\log m}{m}=-1.
\tag{1.10}
\]

We shall also use the same classical Möbius series (1.10) directly; these are equivalent to the prime number theorem [MV, Chapter 4], [Ti, §3].

---

## 2. An exact Mellin representation of the Beurling class

Although the Hardy-space criterion above is what we use for fractional calculus, it is useful to record the exact Mellin obstruction which connects these generators to zeros of \(\zeta\).

For \(0<\theta\le1\), put \(\rho_\theta(x)=\{\theta/x\}\) on \(0<x<1\), where \(\{u\}\) is the fractional part. The Beurling class consists of finite sums
\[
f(x)=\sum_j c_j\rho_{\theta_j}(x),\qquad 0<\theta_j\le1,\qquad \sum_jc_j\theta_j=0.
\]
Its Mellin transform is \(Mf(s)=\int_0^1 f(x)x^{s-1}dx\).

**Proposition 2.1.**
For \(0<\theta\le1\),
\[
M\rho_\theta(s)
=\theta^s\left(\frac1{s-1}-\frac{\zeta(s)}s+\frac{1-\theta^{1-s}}{1-s}\right),
\qquad \Re s>0,\ s\ne1,
\tag{2.1}
\]
with the removable limiting interpretation at \(s=1\). Consequently, if \(\sum_j c_j\theta_j=0\) and \(A(s)=\sum_j c_j\theta_j^s\), then
\[
Mf(s)=-\frac{\zeta(s)}s\,A(s),\qquad \Re s>0,
\tag{2.2}
\]
initially for \(s\ne1\) and by analytic continuation at \(s=1\), where \(A(1)=0\) cancels the pole of \(\zeta\).

**Proof.**
Substituting \(u=\theta/x\) gives
\[
M\rho_\theta(s)=\theta^s\int_\theta^\infty \{u\}u^{-s-1}\,du.
\]
For \(\theta<u<1\), \(\{u\}=u\), hence
\[
M\rho_\theta(s)=\theta^s\left[\int_\theta^1u^{-s}\,du+\int_1^\infty\{u\}u^{-s-1}\,du\right].
\]
The first integral is \((1-\theta^{1-s})/(1-s)\). For the second, Euler summation on the zeta function gives, for \(0<\Re s\),
\[
\int_1^\infty\{u\}u^{-s-1}\,du=\frac1{s-1}-\frac{\zeta(s)}s.
\tag{2.3}
\]
This proves (2.1). Summing over \(j\) and using \(\sum_jc_j\theta_j=0\) yields
\[
\begin{aligned}
Mf(s)
&=A(s)\left(\frac1{s-1}-\frac{\zeta(s)}s\right)
  +\frac{A(s)-\sum_jc_j\theta_j^s\theta_j^{1-s}}{1-s}\\
&=A(s)\left(\frac1{s-1}-\frac{\zeta(s)}s\right)+\frac{A(s)}{1-s}
=-\frac{\zeta(s)}s A(s),
\end{aligned}
\]
because \(\sum_j c_j\theta_j^{1}=0\). \(\square\)

Proposition 2.1 is not needed for the fractional proofs below, but it explains why RH enters through a threshold at \(\Re s=1/2\) and isolates the distinction between adding more \(\theta\)-modes and applying fractional operators to the hardened Hardy-space generators.

---

## 3. Exact coefficients and the sharp Hadamard–Sobolev order \(1/2\)

### 3.1. Maclaurin coefficients

Let
\[
H_n:=\sum_{j=1}^n\frac1j\quad(n\ge1),\qquad H_0:=0.
\]

**Lemma 3.1 (Noor, explicit coefficients).**
For \(k\ge2\) and \(n\ge0\),
\[
h_k(z)=\sum_{n=0}^{\infty}c_n(k)z^n,
\qquad
c_n(k)=H_n-H_{\lfloor n/k\rfloor}-\log k .
\tag{3.1}
\]
Moreover, writing \(n=qk+r\) with \(q\ge0\), \(0\le r<k\),
\[
c_n(k)=\frac{r-\frac{k-1}{2}}{n}+O_k(n^{-2})
\qquad(n\to\infty).
\tag{3.2}
\]
In particular
\[
c_n(k)=O_k(n^{-1}),\qquad
\frac1k\sum_{r=0}^{k-1}\left(r-\frac{k-1}{2}\right)^2=\frac{k^2-1}{12}.
\tag{3.3}
\]

**Proof.**
Since
\[
h_k(z)=\frac{1}{1-z}\bigl[\log(1-z^k)-\log(1-z)-\log k\bigr],
\]
and
\[
\log(1-z)=-\sum_{n\ge1}\frac{z^n}{n},\qquad
\log(1-z^k)=-\sum_{m\ge1}\frac{z^{mk}}{m}
=-\sum_{n\ge1}\frac{k\,\mathbf 1_{k\mid n}}{n}z^n,
\]
we have
\[
\log(1-z^k)-\log(1-z)-\log k
=-\log k+\sum_{n\ge1}\frac{1-k\mathbf 1_{k\mid n}}{n}z^n.
\]
Dividing by \(1-z=\sum_{j\ge0}z^j\) and summing coefficients gives
\[
c_n(k)=-\log k+\sum_{j=1}^{n}\frac{1-k\mathbf 1_{k\mid j}}{j}
=H_n-k\sum_{r=1}^{\lfloor n/k\rfloor}\frac1{k r}-\log k
=H_n-H_{\lfloor n/k\rfloor}-\log k.
\]
For the asymptotic, use \(H_m=\log m+\gamma+\frac1{2m}+O(m^{-2})\) with \(m=\lfloor n/k\rfloor=q=(n-r)/k\). Then
\[
\begin{aligned}
H_q&=\log\frac{n-r}{k}+\gamma+\frac{k}{2(n-r)}+O(n^{-2})\\
&=\log n-\log k+\gamma+\frac{k/2-r}{n}+O_k(n^{-2}),
\end{aligned}
\]
while \(H_n=\log n+\gamma+\frac1{2n}+O(n^{-2})\). Subtraction yields (3.2). The identity in (3.3) is the mean square of the centred arithmetic progression \(r=0,\dots,k-1\). \(\square\)

### 3.2. Sharp fractional Sobolev membership

**Theorem 3.2.**
For every integer \(k\ge2\) and every real \(\alpha\ge0\):
\[
h_k\in H^{2,\alpha}\quad\Longleftrightarrow\quad \alpha<\frac12.
\tag{3.4}
\]
At the critical exponent \(\alpha=1/2\),
\[
\sum_{n=1}^{N}(n+1)^{2\alpha}|c_n(k)|^2
=\frac{k^2-1}{12}\log N+O_k(1)\qquad(\alpha=\tfrac12,\ N\to\infty).
\tag{3.5}
\]
For \(0<\alpha<1/2\) the limit \(\|h_k\|_{H^{2,\alpha}}\) is finite; for \(\alpha>1/2\) the partial sums diverge like \(N^{2\alpha-1}\).

**Proof.**
From (3.2), for \(n=qk+r\) with \(r=r(n)\),
\[
c_n(k)=\frac{A_k(r(n))}{n}+O_k(n^{-2}),
\qquad A_k(r):=r-\frac{k-1}{2}.
\]
Because \(A_k(r(n))\) is periodic of period \(k\),
\[
(n+1)^{2\alpha}|c_n(k)|^2
=(n+1)^{2\alpha}\frac{A_k(r(n))^2}{n^2}+O_k(n^{2\alpha-3}).
\]
For \(\alpha=1/2\), this is
\[
\frac{A_k(r(n))^2}{n}+O_k(n^{-2}),
\]
and summing over complete periods gives
\[
\sum_{n\le N}\frac{A_k(r(n))^2}{n}
=\frac1k\sum_{r=0}^{k-1}A_k(r)^2\,\log N+O_k(1)
=\frac{k^2-1}{12}\log N+O_k(1),
\]
which is (3.5). For \(\alpha<1/2\), \(2\alpha-2<-1\), so both terms are summable; for \(\alpha>1/2\), the periodic averages are strictly positive because \(k^2-1>0\), so the sums diverge like \(N^{2\alpha-1}\). At \(\alpha=1/2\) the harmonic divergence persists. \(\square\)

For a finite linear combination, a singularity argument strengthens Theorem 3.2 to exclude cancellation at \(\alpha=1/2\).

**Lemma 3.3 (Logarithmic boundary singularity is not \(H^{1/2}\)).**
Let \(f\in H^2(\mathbb D)\) extend holomorphically across all of \(\mathbb T\) except finitely many points. Suppose at some \(\zeta\in\mathbb T\),
\[
f(z)=A\log(z-\zeta)+g_\zeta(z)
\tag{3.6}
\]
with \(A\ne0\) and \(g_\zeta\) holomorphic in a neighborhood of \(\zeta\). Then \(f\notin H^{1/2}(\mathbb T)=H^{2,1/2}\).

**Proof.**
Multiplication by a smooth cutoff \(\chi\equiv1\) near \(\zeta\) is bounded on \(H^{1/2}(\mathbb T)\), so if \(f\in H^{1/2}\) then \(\chi f\in H^{1/2}\). The boundary trace of \(\log(z-\zeta)\) near \(e^{it}=\zeta e^{i\theta}\) is \(\log|2\sin(\theta/2)|+i\cdot(\text{bounded argument})\). Its periodic Fourier coefficients satisfy
\[
\widehat{\log|e^{it}-1|}(n)=-\frac{1}{2|n|}+O(|n|^{-2})\qquad(|n|\to\infty),
\]
and the same asymptotic with the phase \(e^{-in\theta_\zeta}\) holds at any \(\zeta\in\mathbb T\). The smooth cutoff changes Fourier coefficients by \(O(|n|^{-M})\) for every \(M\) away from the singularity and leaves the \(1/(2|n|)\) leading term. Hence \(\chi f\notin H^{1/2}\), because
\[
\sum_{n\in\mathbb Z}(1+n^2)^{1/2}|\widehat{\chi f}(n)|^2
\asymp \sum_{|n|\ge1}|n|\cdot\frac{|A|^2}{n^2}
=|A|^2\sum_{|n|\ge1}\frac1{|n|}=+\infty.
\]
This contradicts \(f\in H^{1/2}\). \(\square\)

**Theorem 3.4 (Sharp threshold for every nonzero finite combination).**
Every nonzero element of \(N\) has a genuine logarithmic boundary singularity and consequently
\[
N\cap H^{2,\alpha}=\{0\}\qquad\text{for every }\alpha\ge\frac12.
\tag{3.7}
\]
In particular, for \(\alpha\ge1/2\) there is no nonzero \(f\in N\) for which \(\mathcal D_H^\alpha f\) can be defined as an element of \(H^2\) by the coefficient multiplier (1.1).

**Proof.**
Let
\[
f=\sum_{k=2}^{K}\lambda_k h_k\ne0,
\]
and choose the largest \(k_0\) such that \(\lambda_{k_0}\ne0\). Let \(\zeta\ne1\) be a primitive \(k_0\)-th root of unity. Then \(P_{k_0}(\zeta)=1+\zeta+\cdots+\zeta^{k_0-1}=0\), and this zero is simple because the \(k_0\)-th roots of unity are distinct. Hence
\[
\log\frac{P_{k_0}(z)}{k_0}=\log(z-\zeta)+g(z)
\]
near \(\zeta\), with \(g\) holomorphic. Since \(1-z\) is holomorphic and nonvanishing at \(\zeta\ne1\),
\[
h_{k_0}(z)=\frac{1}{1-\zeta}\log(z-\zeta)+\widetilde g(z)
\]
near \(\zeta\). For \(k<k_0\), \(\zeta^k\ne1\), so \(P_k(\zeta)\ne0\) and \(h_k\) is holomorphic near \(\zeta\). There are no terms with \(k>k_0\). Therefore
\[
f(z)=\frac{\lambda_{k_0}}{1-\zeta}\log(z-\zeta)+g_\zeta(z),\qquad
\frac{\lambda_{k_0}}{1-\zeta}\ne0,
\]
with \(g_\zeta\) holomorphic near \(\zeta\). Lemma 3.3 gives \(f\notin H^{2,1/2}\). Since \(H^{2,\alpha}\subset H^{2,1/2}\) for \(\alpha\ge1/2\), \(f\notin H^{2,\alpha}\) for all \(\alpha\ge1/2\). \(\square\)

**Corollary 3.5.**
For \(\alpha\ge1/2\), every finite linear combination \(\sum_{k=2}^K\lambda_k\mathcal D_H^\alpha h_k\) interpreted by coefficientwise multiplication has infinite \(H^2\)-norm unless all \(\lambda_k=0\). Thus fractional-differentiability tests of order at least \(1/2\) on the Nyman–Beurling generators are not defined within \(H^2\).

---

## 4. Hadamard fractional calculus on \(N\): sharp transition at \(1/2\)

### 4.1. A Möbius inversion lemma

**Lemma 4.1.**
Let \((b_n)_{n\ge1}\) be a complex sequence with \(b_n=O(n^{-1-\delta})\) for some \(\delta>0\). Define
\[
C(k):=\sum_{m=1}^{\infty}b_{mk}\qquad(k\ge1),
\]
the series being absolutely convergent. Then
\[
b_n=\sum_{d=1}^{\infty}\mu(d)\,C(nd)\qquad(n\ge1),
\tag{4.1}
\]
with the series convergent.

**Proof.**
For finite \(D\),
\[
\sum_{d\le D}\mu(d)\,C(nd)
=\sum_{d\le D}\mu(d)\sum_{m\ge1}b_{nmd}
=\sum_{r\ge1}b_{nr}\sum_{\substack{d\mid r\\ d\le D}}\mu(d),
\tag{4.2}
\]
where the double sum is absolutely convergent because \(|b_{nr}|\ll r^{-1-\delta}\) and \(D\) is finite. Let \(\tau(r)\) be the divisor function. The inner coefficient is bounded by \(\tau(r)\), and
\[
\sum_{r\ge1}\tau(r)|b_{nr}|<\infty
\]
because \(\tau(r)=O_\varepsilon(r^\varepsilon)\) and \(\delta>0\). Dominated convergence as \(D\to\infty\) is therefore valid. For \(r=1\) the inner sum is \(1\); for each fixed \(r\ge2\) it is zero for all \(D\ge r\). Hence the limit is \(b_n\), proving (4.1). \(\square\)

### 4.2. Orthogonal obstructions cannot be smooth beyond order \(1/2\)

**Theorem 4.2.**
Let \(N^\perp\) be the orthogonal complement of \(N\) in \(H^2(\mathbb D)\). Then, unconditionally,
\[
N^\perp\cap H^{2,\alpha}=\{0\}\qquad\text{for every }\alpha>\frac12.
\tag{4.3}
\]
Equivalently, every nonzero \(w\in N^\perp\) (if one exists) has Hadamard–Sobolev regularity at most \(1/2\).

**Proof.**
Assume \(g(z)=\sum_{n=0}^{\infty}g_nz^n\in N^\perp\cap H^{2,\alpha}\) with \(\alpha>1/2\). Put
\[
G_n:=\sum_{m=n}^{\infty}\overline{g_m}\quad(n\ge1),
\qquad
G_0:=\sum_{m=0}^{\infty}\overline{g_m}.
\tag{4.4}
\]
These series converge absolutely because \(\sum_{n\ge0}(n+1)^{2\alpha}|g_n|^2<\infty\) and \(2\alpha>1\) imply \(\sum|g_n|<\infty\) and even \(\sum|g_n|\log(n+2)<\infty\) by Cauchy–Schwarz. Moreover, Cauchy–Schwarz again gives, with \(\|g\|_{H^{2,\alpha}}\),
\[
|G_n|
\le \left(\sum_{m\ge n}(m+1)^{2\alpha}|g_m|^2\right)^{1/2}
   \left(\sum_{m\ge n}(m+1)^{-2\alpha}\right)^{1/2}
\ll n^{\frac12-\alpha}.
\tag{4.5}
\]
Thus \(G_n\to0\) and \(G_n/n=O(n^{-1-\delta})\) with \(\delta=\alpha-\frac12>0\).

We now use the coefficient representation (3.1). Since \(g\in H^2\), the orthogonality sum \(\langle h_k,g\rangle=0\) is absolutely convergent. Substituting \(c_n(k)=-\log k+\sum_{j=1}^n(1-k\mathbf1_{k\mid j})/j\) and interchanging the finite-sum and absolutely convergent \(\bar g_n\)-series gives
\[
\begin{aligned}
0=\langle h_k,g\rangle
&=-\log k\sum_{n\ge0}\overline{g_n}
  +\sum_{j\ge1}\frac{1-k\mathbf1_{k\mid j}}{j}
     \sum_{n\ge j}\overline{g_n}\\
&=-\log k\,G_0
  +\sum_{j\ge1}\frac{G_j}{j}
  -k\sum_{m\ge1}\frac{G_{mk}}{mk}.
\end{aligned}
\tag{4.6}
\]
Put
\[
A:=\sum_{j\ge1}\frac{G_j}{j}.
\]
The series converges absolutely since \(G_j/j=O(j^{-1-\delta})\). Equation (4.6) becomes
\[
\sum_{m=1}^{\infty}\frac{G_{mk}}{m}=A-G_0\log k
\qquad(k\ge2),
\tag{4.7}
\]
and (4.7) is also true for \(k=1\) because both sides equal \(A\).

Set \(b_n:=G_n/n\). Then \(|b_n|\ll n^{-1-\delta}\), and (4.7) divided by \(k\) says
\[
C(k):=\sum_{m=1}^{\infty}b_{mk}
=\frac{A}{k}-G_0\frac{\log k}{k}
\qquad(k\ge1).
\tag{4.8}
\]
Lemma 4.1 applies and yields
\[
b_n=\sum_{d=1}^{\infty}\mu(d)
\left[\frac{A}{nd}-G_0\frac{\log(nd)}{nd}\right].
\tag{4.9}
\]
Using the classical prime-number-theorem series (1.10),
\[
\begin{aligned}
b_n
&=\frac{A}{n}\sum_{d\ge1}\frac{\mu(d)}{d}
-\frac{G_0}{n}\left(
 \log n\sum_{d\ge1}\frac{\mu(d)}{d}
 +\sum_{d\ge1}\frac{\mu(d)\log d}{d}
 \right)\\
&=\frac{A}{n}\cdot0-\frac{G_0}{n}\bigl(\log n\cdot0+(-1)\bigr)
=\frac{G_0}{n}.
\end{aligned}
\]
Therefore \(G_n=n b_n=G_0\) for every \(n\ge1\). But \(G_n\to0\) as \(n\to\infty\) by (4.5), so \(G_0=0\). Hence \(G_n=0\) for every \(n\ge1\), and then \(\overline{g_n}=G_n-G_{n+1}=0\) for \(n\ge1\), while \(\overline{g_0}=G_0-G_1=0\). Thus \(g\equiv0\), proving (4.3). \(\square\)

### 4.3. Fractional integral and derivative criteria

Recall \(N^\perp\) is the orthogonal complement of \(N\) in \(H^2\).

**Theorem 4.3 (Hadamard fractional criteria).**
Let \(0\le\alpha<\infty\).

1. (**Order \(0\).**) \(\mathcal J^0N=N\) is dense in \(H^2\) if and only if RH holds.
2. (**Fractional integrals, RH direction.**) If RH holds, then \(\mathcal J^\alpha N\) is dense in \(H^2\) for every \(\alpha\ge0\).
3. (**Fractional integrals, unconditional high-order regime.**) For every \(\alpha>1/2\), \(\mathcal J^\alpha N\) is dense in \(H^2\) **without any hypothesis on RH**. Equivalently, \(N\) is dense in the weaker normed space \(H^{-2,\alpha}\) for every \(\alpha>1/2\).
4. (**Fractional derivatives, sufficient condition.**) For \(0\le\alpha<1/2\), if \(\mathcal D_H^\alpha N\) is dense in \(H^2\), then RH holds. More precisely, if RH fails, then for every \(0\le\alpha<1/2\) there exists a nonzero \(g_\alpha\in H^2\) orthogonal to all \(\mathcal D_H^\alpha h_k\), so \(\mathcal D_H^\alpha N\) is not dense.
5. (**Critical and supercritical derivatives.**) For \(\alpha\ge1/2\), Theorem 3.4 gives \(N\cap H^{2,\alpha}=\{0\}\), so the only element of \(N\) on which \(\mathcal D_H^\alpha\) is \(H^2\)-valued is \(0\).

**Proof.**
(1) is Classical Theorem 1.1.

For (2), suppose \(g\in H^2\) is orthogonal to \(\mathcal J^\alpha N\). Since \(\mathcal J^\alpha\) is bounded and self-adjoint on \(H^2\),
\[
0=\langle \mathcal J^\alpha h,g\rangle
=\langle h,\mathcal J^\alpha g\rangle
\qquad(h\in N).
\]
Thus \(\mathcal J^\alpha g\in N^\perp\). If RH holds, \(N^\perp=\{0\}\) by Classical Theorem 1.1, so \(\mathcal J^\alpha g=0\). Since \(\mathcal J^\alpha\) is injective, \(g=0\). Hence \(\mathcal J^\alpha N\) is dense.

For (3), we first prove an exact orthogonal-complement identity. For \(g\in H^2\),
\[
g\perp \mathcal J^\alpha N
\iff
\mathcal J^\alpha g\in N^\perp.
\tag{4.10}
\]
Because \(\mathcal J^\alpha(H^2)=H^{2,\alpha}\) and \(\mathcal J^\alpha\) is injective, (4.10) implies
\[
(\mathcal J^\alpha N)^\perp=\{0\}
\iff
N^\perp\cap H^{2,\alpha}=\{0\}.
\tag{4.11}
\]
Now (4.3) immediately gives (3). The equivalent statement in the weaker norm \(H^{-2,\alpha}\) follows because a continuous linear functional on \(H^{-2,\alpha}\) is represented by an element of \(H^{2,\alpha}\); hence density fails exactly when \(N^\perp\cap H^{2,\alpha}\ne\{0\}\).

For (4), let \(0\le\alpha<1/2\) and suppose RH fails. By Classical Theorem 1.1 there exists \(0\ne w\in N^\perp\subset H^2\). Define
\[
g_\alpha:=\mathcal J^\alpha w\in H^2,
\]
so \((g_\alpha)_n=(n+1)^{-\alpha}w_n\) and \(g_\alpha\ne0\) by injectivity. For every \(k\ge2\), Theorem 3.2 gives \(h_k\in H^{2,\alpha}\), so \(\mathcal D_H^\alpha h_k\in H^2\) with coefficients
\[
(\mathcal D_H^\alpha h_k)_n=(n+1)^\alpha c_n(k).
\]
The pairing is absolutely convergent (both vectors lie in \(H^2\)) and
\[
\langle \mathcal D_H^\alpha h_k,g_\alpha\rangle
=\sum_{n=0}^{\infty}(n+1)^\alpha c_n(k)\,
  \overline{(n+1)^{-\alpha}w_n}
=\sum_{n=0}^{\infty}c_n(k)\overline{w_n}
=\langle h_k,w\rangle=0.
\]
Thus \(g_\alpha\ne0\) is orthogonal to every \(\mathcal D_H^\alpha h_k\). Hence \(\mathcal D_H^\alpha N\) is not dense. Contrapositively, density of \(\mathcal D_H^\alpha N\) implies RH.

Part (5) is Corollary 3.5. \(\square\)

**Remark 4.4.**
Theorem 4.3(3) is a genuine no-go statement: for every \(\alpha>1/2\), the density assertion is true unconditionally and therefore cannot be equivalent to RH unless RH itself is proved by other means. In particular, no argument of the form “the fractional integrals \(\mathcal J^\alpha h_k\), \(\alpha>1/2\), span a dense subspace, hence RH” can work: the hypothesis is automatic.

**Remark 4.5.**
At the critical value \(\alpha=1/2\), the Möbius proof fails because \(G_n\) need not decay as \(n^{-\delta}\) with \(\delta>0\). We leave the status of \(\mathcal J^{1/2}N\) and \(\mathcal D_H^{1/2}N\) open; see Section 8.

---

## 5. Fractional backward differences \(L^\beta=(I-S)^\beta\)

The second fractional family is multiplication by \((1-z)^\beta\), i.e. a fractional power of the backward shift difference. Its density behavior has a different sharp endpoint.

### 5.1. Outer multipliers preserve density

Recall that a bounded analytic function \(\varphi\in H^\infty(\mathbb D)\) is outer if it is the outer factor in its canonical factorization, equivalently if the shift-invariant subspace generated by \(\varphi\) is all \(H^2\). The functions
\[
\varphi_\beta(z):=(1-z)^\beta,\qquad \beta\ge0,
\tag{5.1}
\]
are outer for every \(\beta>0\): \(\log(1-z)\) is analytic in \(\mathbb D\), and its real part is the Poisson integral of the integrable boundary function \(\log|1-e^{it}|\); hence \(\exp(\beta\log(1-z))=(1-z)^\beta\) is outer. For \(\beta=0\), \(\varphi_0\equiv1\).

**Lemma 5.1 (Density preservation by outer multipliers).**
Let \(\varphi\in H^\infty(\mathbb D)\) be outer, and let \(M\subset H^2\) be a linear subspace. If \(M\) is dense in \(H^2\), then \(\varphi M=\{\varphi f:f\in M\}\) is also dense in \(H^2\).

**Proof.**
Suppose \(g\in H^2\) satisfies \(\langle\varphi f,g\rangle=0\) for all \(f\in M\). Define the Toeplitz operator \(T_{\bar\varphi}g=P_+(\bar\varphi g)\in H^2\), where \(P_+\) is the orthogonal projection of \(L^2(\mathbb T)\) onto \(H^2\). Then for every \(f\in H^2\),
\[
\langle\varphi f,g\rangle=\langle f,T_{\bar\varphi}g\rangle
\]
(initially for \(f\in M\), and by boundedness of multiplication by \(\varphi\) for all \(f\in H^2\) once \(T_{\bar\varphi}g\) is known). Since \(M\) is dense, we get \(T_{\bar\varphi}g=0\), i.e.
\[
\langle g,\varphi h\rangle=0\qquad\text{for all }h\in H^2.
\]
Thus \(g\) is orthogonal to the closure of \(\varphi H^2\). Because \(\varphi\in H^2\) and multiplication by \(\varphi\) is bounded, the closure of the shift-invariant span of \(\varphi\) is an invariant subspace containing \(\varphi\). By Beurling's theorem its inner factor is the inner factor of \(\varphi\), which is \(1\) because \(\varphi\) is outer. Hence the closure is \(H^2\), so \(g=0\). Therefore \(\varphi M\) is dense. \(\square\)

### 5.2. Fractional-difference density theorem

**Theorem 5.2 (Fractional difference criterion).**
Let \(\beta\ge0\) and \(L^\beta=(I-S)^\beta\).

1. For \(\beta=0\), \(L^0N=N\) is dense in \(H^2\) if and only if RH holds.
2. If RH holds, then \(L^\beta N\) is dense in \(H^2\) for every \(\beta\ge0\).
3. For every \(\beta\ge1\), \(L^\beta N\) is dense in \(H^2\) **unconditionally**, i.e. without assuming RH.
4. For \(0<\beta<1\), RH implies density by (2), but the converse implication \(L^\beta N\) dense \(\Rightarrow\) RH is open.

**Proof.**
Part (1) is Classical Theorem 1.1.

Part (2): Assume RH. Then \(N\) is dense in \(H^2\). Since \(L^\beta f=\varphi_\beta f\) and \(\varphi_\beta\in H^\infty\) is outer for \(\beta>0\) (and the identity for \(\beta=0\)), Lemma 5.1 implies \(L^\beta N=\varphi_\beta N\) is dense.

Part (3): Let \(g_k=(I-S)h_k=L^1h_k\). By Classical Theorem 1.2, \(M_1:=\operatorname{span}\{g_k:k\ge2\}\) is dense in \(H^2\). For \(\beta\ge1\),
\[
L^\beta h_k=L^{\beta-1}(L^1h_k)=L^{\beta-1}g_k.
\]
Thus \(L^\beta N=L^{\beta-1}M_1\). The multiplier \(\varphi_{\beta-1}=(1-z)^{\beta-1}\) is bounded; it is outer for \(\beta>1\) and equal to \(1\) for \(\beta=1\). By Lemma 5.1, \(L^{\beta-1}M_1\) is dense unconditionally. This proves (3). \(\square\)

**Remark 5.3.**
Part (3) shows that every fractional backward-difference test of order \(\beta\ge1\) is vacuous as a criterion for RH. The transition is sharp within the argument: at \(\beta=0\) we have exact equivalence with RH, and at \(\beta=1\) we have unconditional density by Noor's theorem. The open interval \(0<\beta<1\) remains genuinely intermediate.

**Corollary 5.4 (Persistence of the Sobolev singularity under \(L^\beta\)).**
For any \(\beta\ge0\), every nonzero element of \(L^\beta N\) still has a logarithmic singularity at some boundary point \(\zeta\ne1\), and hence
\[
L^\beta N\cap H^{2,\alpha}=\{0\}\qquad(\alpha\ge\tfrac12).
\]
Indeed, at the maximal \(k_0\) in a finite combination, choose a primitive \(k_0\)-th root \(\zeta\ne1\); the multiplier \((1-\zeta)^\beta\) is finite and nonzero because \(\beta\ge0\) and \(1-\zeta\ne0\). Thus the singularity of \(h_{k_0}\) persists.

---

## 6. Finite truncations and rigorous no-go statements

For \(K\ge2\) put
\[
N_K:=\operatorname{span}\{h_2,\dots,h_K\}\subset H^2.
\tag{6.1}
\]
Each \(N_K\) is finite-dimensional and closed.

**Theorem 6.1 (Finite-data obstruction).**
For every \(K\ge2\):

1. \(1\notin N_K\); consequently \(\operatorname{dist}_{H^2}(1,N_K)>0\).
2. \(N_K\cap H^{2,1/2}=\{0\}\).
3. For every \(\alpha\ge1/2\), every nonzero finite combination \(\sum_{k=2}^K\lambda_k\mathcal D_H^\alpha h_k\) fails to lie in \(H^2\).

**Proof.**
If \(1\in N_K\), then \(1\) is a nonzero finite combination of the \(h_k\)'s, contradicting Theorem 3.4 (or Lemma 3.3, since a nonzero combination has a logarithmic boundary singularity whereas \(1\) is entire). Thus \(1\notin N_K\). Since \(N_K\) is finite-dimensional, it is closed, so the distance from \(1\) to \(N_K\) is positive. Part (2) is exactly the statement that a nonzero element of \(N_K\subset N\) would be in \(H^{2,1/2}\), contradicting Theorem 3.4. Part (3) is Corollary 3.5. \(\square\)

**Consequences.**

* No single finite truncation \(N_K\) can even contain the target \(1\); only the infinite closed span \(\overline{N}\) can. Thus any numerical test using finitely many generators \(h_2,\dots,h_K\) cannot certify RH in the sense of exact membership.
* At and above fractional order \(1/2\), every nonzero finite combination is outside the domain \(H^{2,\alpha}\); numerical fractional derivatives must therefore either regularize/modify the generator or work with truncated series, and such regularizations are not covered by the exact criterion.
* Passing to fractional integrals \(\mathcal J^\alpha\) with \(\alpha>1/2\) cannot help: by Theorem 4.3(3), their span is dense for every possible truth value of RH.
* Passing to fractional differences \(L^\beta\) with \(\beta\ge1\) cannot help: by Theorem 5.2(3), their span is dense unconditionally.

These statements are rigorous no-go results about what finite-order fractional data and over-smoothing can establish; they do not assert that no other argument involving infinite-dimensional fractional data could ever prove RH.

---

## 7. Executable verification

The script `verify_fractional_nyman.py` (in this directory) performs symbolic and numerical diagnostics; its saved output is `verification_output.txt`.

It checks:

1. The exact Taylor coefficients (3.1) against symbolic `sympy.series` for \(k=2,3,5\) up to order \(12\) (maximal difference \(0\) to machine display precision).
2. The periodic \(1/n\) asymptotic (3.2): for \(N=200\,000\), the errors \(|n c_n(k)-(r-(k-1)/2)|\) are of order \(10^{-6}\) for \(k=2,3,5\).
3. The critical logarithmic coefficient (3.5): values \(\bigl(\sum_{n\le N}(n+1)|c_n(k)|^2\bigr)/\log N\) approach \((k^2-1)/12\) as \(N=10^4,5\times10^4,2\times10^5\) increase (e.g. for \(k=2\): \(0.25638,0.25543,0.25481\) versus \(0.25\); for \(k=5\): \(1.8886,1.9051,1.9159\) versus \(2.0\)). At \(\alpha=1/4\) partial sums stabilize, while at \(\alpha=3/4\), dividing by \(\sqrt N\) approaches \(2(k^2-1)/12\), confirming growth \(N^{2\alpha-1}\).
4. A nontrivial combination \(h_2-2h_3\) still has logarithmic divergence at \(\alpha=1/2\) (quotient by \(\log N\) tends to about \(2.98\)).
5. The semigroup law for \((1-z)^\beta\) in truncated binomial series to order \(30\) agrees to \(10^{-16}\).
6. The Mellin identity (2.2) is checked by direct numerical quadrature for \(s=2.3+1.1i\) and the valid Beurling combination \(f=\{1/x\}-2\{1/(2x)\}\), with error \(8.3\times10^{-9}\) consistent with unresolved oscillations near \(x=0\).

The numerical tests corroborate formulas; none is used in the proofs.

---

## 8. Open points and scope limitations

We did not prove RH, and no result here should be read as approaching a proof.

1. **Critical Hadamard order \(\alpha=1/2\).** Theorem 4.2 proves \(N^\perp\cap H^{2,\alpha}=\{0\}\) for \(\alpha>1/2\), while Theorem 3.4 shows \(N\cap H^{2,1/2}=\{0\}\). Neither argument covers \(H^{2,1/2}\). It would be interesting to decide whether \(N^\perp\cap H^{2,1/2}\) must vanish, or whether a nonzero orthogonal obstruction of Sobolev regularity exactly \(1/2\) can exist. This question is independent of our proof technique but is not resolved here.

2. **Derivative density for \(\alpha<1/2\) under RH.** We proved \(\mathcal D_H^\alpha N\) dense \(\Rightarrow\) RH for \(0\le\alpha<1/2\), and that failure of RH forces non-density at every such \(\alpha\). Whether RH implies density of \(\mathcal D_H^\alpha N\) is open. If it failed under RH, that would identify a stronger-than-RH condition, not a new proof of RH.

3. **Integral density for \(0<\alpha\le1/2\).** RH implies \(\mathcal J^\alpha N\) dense for every \(\alpha>0\), and density holds unconditionally for \(\alpha>1/2\). The range \(0<\alpha\le1/2\) is unresolved. In particular, at \(\alpha=0\) density is RH, so there is some transition, but this work does not locate it exactly.

4. **Fractional backward differences \(0<\beta<1\).** RH implies density of \(L^\beta N\), and \(\beta\ge1\) gives unconditional density. The converse for \(0<\beta<1\) is open.

5. **Relation to zero-free regions and zeta zeros.** The Nyman–Beurling criterion is RH-exact at \(H^2\). We have not translated the \(\alpha>1/2\) or \(\beta\ge1\) unconditional regimes into statements about zeros of \(\zeta\); they are statements about automatically dense smoothed subspaces and do not imply zero-free regions. Any such translation would require a separate theorem about annihilators in weighted Sobolev spaces.

6. **Reality of numerical finite truncations.** The verification truncates at \(N=200\,000\); it illustrates rates and constants and cannot certify any infinite-series statement, in line with Theorem 6.1.

---

## References

See `references.md`.
