# Vanishing of Sobolev-regularity \(1/2\) obstructions in the Hardy–Beurling–Nyman space

## Abstract

Let \(N=\operatorname{span}\{h_k:k\ge2\}\subset H^2(\mathbb D)\) be the Hardy-space Beurling–Nyman space and \(H^{2,\alpha}\) the shifted Hadamard–Sobolev scale. The archived Volume I, Part VIII (`smy3fiw8o/m6`) proved unconditionally that \(N^\perp\cap H^{2,\alpha}=\{0\}\) for every \(\alpha>\tfrac12\), and explicitly left the critical endpoint \(\alpha=\tfrac12\) open: it asked whether \(N^\perp\cap H^{2,1/2}\) must vanish or whether a nonzero orthogonal obstruction of Sobolev regularity exactly \(1/2\) can exist. The follow-up reports `smy578f5e/m7`, `smy58ipnt_m2` and `smy594pev/m7` also left the general intersection \(N^\perp\cap H^{2,1/2}\) open. We settle this endpoint unconditionally: \(N^\perp\cap H^{2,1/2}=\{0\}\). Equivalently, \(N\) is dense in \(H^{2,-1/2}\), and the critical fractional integral subspace \(\mathcal J^{1/2}N\) is dense in \(H^2\) unconditionally. The proof constructs explicit finite Möbius-cutoff combinations of the generators and shows that they converge to the constant function \(1\) in \(H^{2,-1/2}\); a quantitative classical prime-number-theorem error estimate controls the weighted coefficient norm. Together with the elementary identity \(W_n h_k=h_{kn}-h_n\) and the boundedness of \(W_n\) on \(H^{2,-1/2}\), this yields density of \(N\). No RH hypothesis is used; the only external input is the classical prime-number-theorem error (coming from the classical zero-free region away from \(\Re s=1\)), and no assertion about individual zeta zeros or about zero-free lines approaching \(\Re s=\tfrac12\) is used. For every \(\alpha<\tfrac12\), vanishing of \(N^\perp\cap H^{2,\alpha}\) would imply the open zero-free half-plane \(\Re s>\tfrac12+\alpha\) (archived `smy578f5e/m7`); hence the endpoint \(\alpha=\tfrac12\) is the sharp unconditional boundary of this method and of the unconditional statement. No literature-priority claim is made.

---

## 1. Setting and archived inputs

Let \(\mathbb D\) be the unit disk. Write
\[
H^2(\mathbb D)=\Bigl\{f(z)=\sum_{n\ge0}a_nz^n:\ \|f\|_2^2:=\sum_{n\ge0}|a_n|^2<\infty\Bigr\},
\qquad \widehat f(n)=a_n .
\]
For real \(\alpha\ge0\) the shifted Hadamard–Sobolev space is
\[
H^{2,\alpha}
 :=\Bigl\{f(z)=\sum_{n\ge0}a_nz^n:\
   \|f\|_{H^{2,\alpha}}^2:=\sum_{n\ge0}(n+1)^{2\alpha}|a_n|^2<\infty\Bigr\}.
\tag{1.1}
\]
We also use the dual weighted space
\[
H^{2,-1/2}:=\Bigl\{f(z)=\sum_{n\ge0}a_nz^n:\
   \|f\|_{H^{2,-1/2}}^2:=\sum_{n\ge0}\frac{|a_n|^2}{n+1}<\infty\Bigr\}.
\tag{1.2}
\]
For \(k\ge2\) the Beurling–Nyman generators are
\[
h_k(z)=\frac1{1-z}\log\!\left(\frac{1+z+\cdots+z^{k-1}}{k}\right)
      =\frac1{1-z}\log\!\left(\frac{1-z^k}{k(1-z)}\right),
\qquad
N:=\operatorname{span}_{\mathbb C}\{h_k:k\ge2\}\subset H^2(\mathbb D).
\tag{1.3}
\]
We set \(h_1:=0\), which agrees with the same formula. The Taylor coefficients of \(h_k\) are (archived Part VIII, Lemma 3.1; `smy578f5e/m7`, (1.3))
\[
h_k(z)=\sum_{n=0}^{\infty}c_n(k)z^n,
\qquad
c_n(k)=H_n-H_{\lfloor n/k\rfloor}-\log k,
\tag{1.4}
\]
where \(H_m=\sum_{j=1}^m\frac1j\) and \(H_0=0\). In particular \(c_n(1)=0\) for every \(n\ge0\).

We quote the following archived facts.

* **(A1) Archived supercritical theorem** (`smy3fiw8o/m6`, Theorem 4.2; also `smy578f5e/m7`, (P3)). Unconditionally,
  \[
  N^\perp\cap H^{2,\alpha}=\{0\}\qquad\text{for every }\alpha>\frac12.
  \tag{1.5}
  \]
* **(A2) Critical open point** (`smy3fiw8o/m6`, §8, open points 1 and 3). Part VIII proved \(N\cap H^{2,1/2}=\{0\}\) and (1.5), and wrote that neither argument covers \(H^{2,1/2}\): it asked whether \(N^\perp\cap H^{2,1/2}\) must vanish or whether a nonzero orthogonal obstruction of Sobolev regularity exactly \(1/2\) can exist, and left the density of \(\mathcal J^\alpha N\) for \(0<\alpha\le\frac12\) unresolved. The later reports `smy578f5e/m7` (§5), `smy58ipnt_m2` (§6) and `smy594pev/m7` (§5) repeat that the general critical intersection \(N^\perp\cap H^{2,1/2}\) is not decided.
* **(A3) Zero-free consequence below the endpoint** (`smy578f5e/m7`, Corollary 2.2). For \(0<\alpha<\frac12\), if \(N^\perp\cap H^{2,\alpha}=\{0\}\), then \(\zeta(s)\ne0\) whenever \(\Re s>\frac12+\alpha\). This is quoted only for the endpoint discussion; it is not used in the proof.

We use no other project result. RH is neither assumed nor used.

---

## 2. Main results

### 2.1. Classical prime-number-theorem input

We use the following standard unconditional theorem of analytic number theory.

**(C1) Prime number theorem with de la Vallée Poussin error.** There exist absolute constants \(c_0>0\), \(C_0<\infty\) such that
\[
M(x):=\sum_{k\le x}\mu(k)=O\bigl(xe^{-c_0\sqrt{\log x}}\bigr)\qquad(x\ge2),
\tag{2.1}
\]
and
\[
\sum_{k=1}^{\infty}\frac{\mu(k)}{k}=0,
\qquad
\sum_{k=1}^{\infty}\frac{\mu(k)\log k}{k}=-1.
\tag{2.2}
\]
Here \(\mu\) is the Möbius function. Statement (2.1) follows from the classical zero-free region of \(\zeta\) (de la Vallée Poussin), and (2.2) is equivalent to the prime number theorem. Both are used as classical external inputs; no RH or zero-free statement on \(\Re s=\frac12\) is involved.

We shall need a standard consequence of (2.1)–(2.2), stated as Lemma 2.1 below. It is elementary Abel summation, included for completeness.

### 2.2. Critical endpoint theorem

**Theorem 2.2 (Critical Sobolev endpoint of the Beurling–Nyman annihilator).** Unconditionally:
\[
N^\perp\cap H^{2,1/2}=\{0\}.
\tag{2.3}
\]
Consequently, for every real \(\alpha\ge\frac12\),
\[
N^\perp\cap H^{2,\alpha}=\{0\},
\tag{2.4}
\]
and equivalently:
1. \(N\) is dense in the weighted space \(H^{2,-1/2}\) of (1.2);
2. the critical fractional integral image \(\mathcal J^{1/2}N\) is dense in \(H^2(\mathbb D)\), where
   \[
   \mathcal J^{\alpha}\Bigl(\sum_{n\ge0}a_nz^n\Bigr):=\sum_{n\ge0}(n+1)^{-\alpha}a_nz^n .
   \tag{2.5}
   \]

In particular, there exists no nonzero element of \(N^\perp\) of shifted Hadamard–Sobolev regularity exactly \(1/2\): every nonzero element of \(N^\perp\), if any exists, has regularity strictly below \(1/2\).

### 2.3. Endpoint discussion

The exponent \(\frac12\) is the exact unconditional endpoint of this statement. Indeed, for any \(0<\alpha<\frac12\), the conclusion \(N^\perp\cap H^{2,\alpha}=\{0\}\) would imply the currently open zero-free half-plane \(\zeta(s)\ne0\) for \(\Re s>\frac12+\alpha\) by (A3). Conversely, if \(\zeta\) had a zero \(\rho\) with \(\frac12<\Re\rho<1\) and \(\Re\rho>\frac12+\alpha\), the archived zeta kernel \(\kappa_\rho\) (`smy578f5e/m7`) would be a nonzero element of \(N^\perp\cap H^{2,\alpha}\) of regularity exactly \(\Re\rho-\frac12<\frac12\). The new theorem (2.3) proves that no obstruction reaches the borderline exponent \(\frac12\); it does not prove \(N^\perp=\{0\}\) and therefore does not prove RH.

---

## 3. Proofs

### 3.1. Mertens cutoff estimates

Let \(\chi\in C^1([0,\infty))\) satisfy
\[
0\le\chi\le1,\qquad
\chi(t)=1\ \text{ for }0\le t\le\frac12,\qquad
\chi(t)=0\ \text{ for }t\ge1 ,
\tag{3.1}
\]
and \(|\chi'(t)|\le B\) for some finite constant \(B\). For \(K\ge2\) define
\[
s(x):=\sum_{k\le x}\frac{\mu(k)}k,\qquad
t(x):=\sum_{k\le x}\frac{\mu(k)\log k}{k},
\tag{3.2}
\]
and
\[
S(x):=\sum_{k\le x}\frac{\mu(k)}k\chi(k/K),\qquad
L_K:=\sum_{k\le K}\frac{\mu(k)\log k}{k}\chi(k/K),
\qquad
S_K:=S(K),\qquad
\Delta_K(x):=S(x)-s(x).
\tag{3.3}
\]
Here \(S(x)=S(\lfloor x\rfloor)\), and we set \(s(x)=0\) for \(0<x<1\). We use \(H_n\le1+\log n\) for \(n\ge1\).

**Lemma 3.1 (Abel summation from the prime number theorem error).** There exist absolute constants \(c>0\), \(C<\infty\) such that for every \(K\ge2\),
\[
|s(x)|\le C\sqrt{\log x}\,e^{-c\sqrt{\log x}}\quad(x\ge2),
\qquad
|t(x)+1|\le C(\log x)^2 e^{-c\sqrt{\log x}}\quad(x\ge2),
\tag{3.4}
\]
and, with
\[
\eta_K:=C(\log K)^2e^{-c\sqrt{\log K}},
\tag{3.5}
\]
one has
\[
|S_K|+|1+L_K|+\sup_{x\ge K/2}|\Delta_K(x)|\le\eta_K .
\tag{3.6}
\]
In particular \(\eta_K\to0\) as \(K\to\infty\).

**Proof.** From (2.1), for \(x\ge2\),
\[
\int_x^\infty\frac{e^{-c_0\sqrt{\log t}}}{t}\,dt
=O\bigl(\sqrt{\log x}\,e^{-c_0\sqrt{\log x}}\bigr),
\tag{3.7}
\]
as follows by the substitution \(u=\sqrt{\log t}\). Partial summation (Abel summation) applied to \(\sum_{k\le x}\mu(k)/k\), using \(s(\infty)=0\) from (2.2), gives
\[
s(x)=-\sum_{k>x}\frac{\mu(k)}k
=\frac{M(x)}x-\int_x^\infty\frac{M(t)}{t^2}\,dt,
\]
so (2.1) and (3.7) give the first bound in (3.4). Similarly, using \(t(x)+1=-\sum_{k>x}\mu(k)\log k/k\) and \(|(1-\log t)/t^2|\le(1+\log t)/t^2\),
\[
t(x)+1=\frac{M(x)\log x}{x}
+\int_x^\infty M(t)\frac{1-\log t}{t^2}\,dt
=O\bigl((\log x)^2e^{-c_0\sqrt{\log x}}\bigr),
\]
which proves the second bound in (3.4).

For (3.6), note first that \(\Delta_K(x)=0\) for \(x\le K/2\), because \(\chi(k/K)=1\) for \(k\le x\le K/2\). For \(K/2<x\le K\), write
\[
\Delta_K(x)=\sum_{K/2<k\le x}\frac{\mu(k)}k\bigl(\chi(k/K)-1\bigr).
\]
Applying discrete Abel summation with the partial sums \(s(u)\) and using \(|\chi'|\le B\) and (3.4) on \(u\ge K/2\) gives
\[
|\Delta_K(x)|\le C'\sqrt{\log K}\,e^{-c_0'\sqrt{\log K}}\le \eta_K .
\]
For \(x>K\), \(\chi(k/K)=0\) for \(k>K\), so \(S(x)=S_K\) and \(\Delta_K(x)=S_K-s(x)\); with \(|s(x)|\le C\varepsilon(x)\le C'\varepsilon(K)\) and \(S_K=s(K/2)+\sum_{K/2<k\le K}(\mu(k)/k)\chi(k/K)\), the same Abel estimate gives \(|S_K|\le \eta_K\) and \(|\Delta_K(x)|\le\eta_K\) for \(x\ge K\). Finally,
\[
1+L_K
=\sum_{k\le K}\frac{\mu(k)\log k}{k}\bigl(\chi(k/K)-1\bigr)+\sum_{k>K}\frac{\mu(k)\log k}{k},
\]
and Abel summation on the first sum (supported on \((K/2,K]\)) together with the second bound in (3.4) gives \(|1+L_K|\le\eta_K\). Adjusting the constant in \(\eta_K\) gives (3.6). \(\square\)

### 3.2. Möbius-cutoff approximation of the constant function

For \(K\ge2\) define the finite linear combination
\[
f_K(z):=\sum_{k=1}^{K}\lambda_{k,K}\,h_k(z),
\qquad
\lambda_{k,K}:=\frac{\mu(k)}k\,\chi(k/K).
\tag{3.8}
\]
Since \(h_1=0\) and \(\chi(k/K)=0\) for \(k>K\), we have \(f_K\in N\). Let
\[
\hat f_K(n)=P_K(n)=\sum_{k=1}^{K}\lambda_{k,K}\,c_n(k)\qquad(n\ge0).
\tag{3.9}
\]

**Lemma 3.2 (Coefficient error formula).** For \(n\ge1\),
\[
P_K(n)
=H_n S_K-(1+L_K)
-\sum_{j=1}^{n}\frac{\Delta_K(\lfloor n/j\rfloor)}{j},
\tag{3.10}
\]
and
\[
P_K(0)=-L_K.
\tag{3.11}
\]

**Proof.** By (1.4) and \(H_{\lfloor n/k\rfloor}=\sum_{j=1}^{\lfloor n/k\rfloor}1/j\),
\[
\begin{aligned}
P_K(n)
&=\sum_{k\le K}\frac{\mu(k)}k\chi(k/K)\Bigl(H_n-H_{\lfloor n/k\rfloor}-\log k\Bigr)\\
&=H_n S_K-L_K-\sum_{j=1}^{n}\frac1j\sum_{k\le n/j}\frac{\mu(k)}k\chi(k/K)\\
&=H_n S_K-L_K-\sum_{j=1}^{n}\frac{S(\lfloor n/j\rfloor)}j .
\end{aligned}
\]
The elementary Möbius identity
\[
\sum_{j=1}^{n}\frac{s(\lfloor n/j\rfloor)}j
=\sum_{j,k:\,jk\le n}\frac{\mu(k)}{jk}
=\sum_{m=1}^{n}\frac1m\sum_{k\mid m}\mu(k)=1
\tag{3.12}
\]
holds for every \(n\ge1\). Substituting \(S=s+\Delta_K\) in the previous display gives (3.10). Formula (3.11) is \(P_K(0)=\sum_{k\le K}\lambda_{k,K}(-\log k)=-L_K\). \(\square\)

**Lemma 3.3 (Elementary coefficient bound for large \(n\)).** There is an absolute constant \(C_1<\infty\) such that for all integers \(k\ge1\) and \(n\ge k\),
\[
|c_n(k)|\le C_1\frac{k}{n}.
\tag{3.13}
\]

**Proof.** For \(k=1\), \(c_n(1)=0\). For \(k\ge2\) and \(n\ge k\), put \(q=\lfloor n/k\rfloor\ge1\) and \(r=n-qk\in\{0,\dots,k-1\}\). Then \(r/n\le\frac12\) (because either \(q\ge2\), so \(r<k\le n/2\), or \(q=1\), so \(n\in[k,2k-1]\) and \(r=n-k<n/2\)). Using \(H_m=\log m+\gamma+O(1/m)\) for \(m\ge1\),
\[
\begin{aligned}
c_n(k)
&=H_n-H_q-\log k
=\log\frac nq-\log k+O\!\left(\frac1n+\frac1q\right)\\
&=-\log\left(1-\frac r n\right)+O\!\left(\frac{k}{n}\right)
=O\!\left(\frac{k}{n}\right),
\end{aligned}
\]
since \(0\le r/n\le\frac12\) and \(1/q\le k/n\). \(\square\)

**Theorem 3.4 (Convergence in \(H^{2,-1/2}\)).** For the finite combinations \(f_K\in N\) of (3.8),
\[
\|1-f_K\|_{H^{2,-1/2}}\longrightarrow0\qquad(K\to\infty).
\tag{3.14}
\]
In particular \(1\in\overline{N}^{\,H^{2,-1/2}}\).

**Proof.** We estimate the coefficient errors \(e_0:=1-P_K(0)=1+L_K\) and \(e_n:=-P_K(n)\) for \(n\ge1\), with respect to the norm (1.2):
\[
\|1-f_K\|_{H^{2,-1/2}}^2=|e_0|^2+\sum_{n=1}^{\infty}\frac{|e_n|^2}{n+1}.
\tag{3.15}
\]

By (3.6), \(|e_0|=|1+L_K|\le\eta_K\).

For \(1\le n\le K/2\), every \(\lfloor n/j\rfloor\le n\le K/2\), so \(\Delta_K(\lfloor n/j\rfloor)=0\). Hence (3.10) and (3.6) give
\[
|e_n|\le |H_n||S_K|+|1+L_K|\le \eta_K(1+\log K+1)\le C\eta_K(1+\log K).
\tag{3.16}
\]
Therefore
\[
\sum_{1\le n\le K/2}\frac{|e_n|^2}{n+1}
\le C^2\eta_K^2(1+\log K)^2\sum_{n\le K/2}\frac1{n+1}
\le C'\eta_K^2(1+\log K)^3.
\tag{3.17}
\]

For \(K/2<n\le K^4\), (3.6) and (3.10) give
\[
|e_n|\le |H_n||S_K|+|1+L_K|
 +\eta_K\sum_{j:\,\lfloor n/j\rfloor>K/2}\frac1j .
\]
The condition \(\lfloor n/j\rfloor>K/2\) implies \(j<2n/K\), so the last sum is at most \(H_{\lfloor2n/K\rfloor}\le1+\log(2n/K)\) (and \(n>K/2\) makes \(2n/K>1\)). Also \(H_n\le1+\log n\le C(1+\log(2n/K)+\log K)\). Thus
\[
|e_n|\le C\eta_K(1+\log K)\bigl(1+\log(2n/K)\bigr).
\tag{3.18}
\]
Consequently
\[
\sum_{K/2<n\le K^4}\frac{|e_n|^2}{n+1}
\le C^2\eta_K^2(1+\log K)^2
\int_{1}^{2K^3}\frac{(1+\log u)^2}{u}\,du
\le C'\eta_K^2(1+\log K)^5.
\tag{3.19}
\]

For \(n>K^4\) (hence \(n\ge k\) for every \(k\le K\)) we use (3.13) with the boundedness \(|\lambda_{k,K}|\le1/k\):
\[
|e_n|=|P_K(n)|
\le \sum_{k\le K}|\lambda_{k,K}|\,|c_n(k)|
\le \frac{C_1}{n}\sum_{k\le K}\frac{|\mu(k)|}{k}\chi(k/K)\,k
\le \frac{C_1K}{n}.
\]
Therefore
\[
\sum_{n>K^4}\frac{|e_n|^2}{n+1}
\le C_1^2K^2\sum_{n>K^4}\frac1{n^2(n+1)}
\le \frac{C_2}{K^6}.
\tag{3.20}
\]
Combining (3.15), (3.17), (3.19) and (3.20) yields
\[
\|1-f_K\|_{H^{2,-1/2}}^2
\le C_3\left[\eta_K^2(1+\log K)^5+K^{-6}\right]\longrightarrow0,
\]
because \(\eta_K=C(\log K)^2e^{-c\sqrt{\log K}}\) decays faster than any power of \(\log K\). This proves (3.14). \(\square\)

### 3.3. The dilation semigroup \(W_n\) on \(H^{2,-1/2}\)

For \(n\ge1\) define
\[
(W_n f)(z):=\bigl(1+z+\cdots+z^{n-1}\bigr)f(z^n).
\tag{3.21}
\]

**Lemma 3.5.** For every \(n\ge1\):

1. \(W_n\) is bounded on \(H^{2,-1/2}\), with
   \[
   \|W_n f\|_{H^{2,-1/2}}^2\le (H_n+2)\|f\|_{H^{2,-1/2}}^2 .
   \tag{3.22}
   \]
2. For every \(k\ge2\),
   \[
   W_n h_k=h_{kn}-h_n.
   \tag{3.23}
   \]
   In particular \(W_n N\subset N\).

**Proof.** If \(f(z)=\sum_{m\ge0}a_mz^m\), then \(W_nf(z)=\sum_{m\ge0}\sum_{j=0}^{n-1}a_mz^{nm+j}\). Hence
\[
\begin{aligned}
\|W_nf\|_{H^{2,-1/2}}^2
&=\sum_{m\ge0}|a_m|^2\sum_{j=0}^{n-1}\frac1{nm+j+1}\\
&\le H_n|a_0|^2+\sum_{m\ge1}|a_m|^2\frac{n}{nm+1}
\le (H_n+2)\sum_{m\ge0}\frac{|a_m|^2}{m+1}.
\end{aligned}
\]
For (3.23), using (1.3),
\[
W_nh_k(z)
=\frac{1-z^n}{1-z}\cdot\frac1{1-z^n}
 \log\!\left(\frac{1-z^{kn}}{k(1-z^n)}\right)
=\frac1{1-z}\log\!\left(\frac{1-z^{kn}}{k(1-z^n)}\right),
\]
while
\[
h_{kn}(z)-h_n(z)
=\frac1{1-z}\log\!\left(
\frac{1-z^{kn}}{kn(1-z)}\cdot\frac{n(1-z)}{1-z^n}
\right)
=\frac1{1-z}\log\!\left(\frac{1-z^{kn}}{k(1-z^n)}\right).
\]
Thus (3.23) holds. Since \(h_n,h_{kn}\in N\) (with \(h_1=0\)) for \(n\ge2\), and \(W_1\) is the identity, the inclusion follows. \(\square\)

### 3.4. Proof of Theorem 2.2

By Theorem 3.4, \(1\in\overline{N}^{\,H^{2,-1/2}}\). Fix \(n\ge1\). Since \(W_n\) is bounded on \(H^{2,-1/2}\) by Lemma 3.5, \(W_n1=1+z+\cdots+z^{n-1}\) belongs to the closed subspace \(\overline{N}^{\,H^{2,-1/2}}\). Hence
\[
z^n=W_{n+1}1-W_n1\in\overline{N}^{\,H^{2,-1/2}}\qquad(n\ge1).
\]
Together with \(1\in\overline{N}^{\,H^{2,-1/2}}\), this shows that every monomial belongs to \(\overline{N}^{\,H^{2,-1/2}}\). Therefore every polynomial belongs to the closure. Finite sequences are dense in the weighted Hilbert space \(H^{2,-1/2}\) because for \(f\in H^{2,-1/2}\) the tail \(\sum_{n>N}|a_n|^2/(n+1)\to0\). Consequently
\[
\overline{N}^{\,H^{2,-1/2}}=H^{2,-1/2}.
\tag{3.24}
\]

Now let \(g(z)=\sum_{n\ge0}g_nz^n\in N^\perp\cap H^{2,1/2}\). For every \(f(z)=\sum_{n\ge0}a_nz^n\in H^{2,-1/2}\), Cauchy–Schwarz gives
\[
\left|\sum_{n=0}^{\infty}a_n\overline{g_n}\right|
\le \|f\|_{H^{2,-1/2}}\,\|g\|_{H^{2,1/2}}<\infty.
\tag{3.25}
\]
Thus \(\ell_g(f):=\sum_{n\ge0}a_n\overline{g_n}\) is a continuous linear functional on \(H^{2,-1/2}\). For every \(k\ge2\), both \(h_k\) and \(g\) lie in \(H^2(\mathbb D)\), so this pairing is the \(H^2\)-inner product and equals \(\langle h_k,g\rangle=0\) because \(g\in N^\perp\). Since \(N\) is dense in \(H^{2,-1/2}\) by (3.24), we get \(\ell_g(f)=0\) for every \(f\in H^{2,-1/2}\). Testing on the monomials \(z^n\) (which belong to \(H^{2,-1/2}\)) gives \(\overline{g_n}=0\) for every \(n\ge0\), hence \(g=0\). Therefore
\[
N^\perp\cap H^{2,1/2}=\{0\}.
\]
Since \(H^{2,\alpha}\subset H^{2,1/2}\) for every \(\alpha\ge\frac12\), this also proves (2.4).

The map \(J^{1/2}:H^{2,-1/2}\to H^2(\mathbb D)\) defined by \((J^{1/2}f)\widehat{\ }(n)=(n+1)^{-1/2}a_n\) is an isometric isomorphism:
\[
\|J^{1/2}f\|_{H^2}^2=\sum_{n\ge0}\frac{|a_n|^2}{n+1}=\|f\|_{H^{2,-1/2}}^2,
\]
and every element of \(H^2(\mathbb D)\) has a preimage \((n+1)^{1/2}g_n\in H^{2,-1/2}\). Thus density of \(N\) in \(H^{2,-1/2}\) is equivalent to density of \(J^{1/2}N\) in \(H^2(\mathbb D)\). This proves (2.5) and completes the proof of Theorem 2.2. \(\square\)

---

## 4. Deterministic numerical verification

The script `verify.py` (output saved in `verify_output.txt`, ending with `ALL CHECKS PASSED`) performs deterministic corroborative checks using Python/NumPy/mpmath; no randomness is used. It checks:

1. the identity \(W_nh_k=h_{kn}-h_n\) coefficientwise for several \((n,k)\) up to order \(600\), and the operator bound (3.22) on deterministic test sequences;
2. the smoothing identity (3.12) and the coefficient error formula (3.10) against direct coefficient summation;
3. the classical Mertens estimates (3.4) and the cutoff bounds (3.6) numerically for the smoothstep cutoff up to \(K=2000\);
4. the elementary large-\(n\) coefficient bound (3.13);
5. the decay of \(\|1-f_K\|_{H^{2,-1/2}}\) for the explicit finite Möbius-cutoff combinations \(f_K\in N\) for \(K=100,200,500,1000,2000\), together with the predicted error decomposition.

These numerical checks illustrate the proof and are not used as substitutes for it.

---

## 5. Scope, limitations, and what is not claimed

* **What is proved.** Unconditionally, \(N^\perp\cap H^{2,1/2}=\{0\}\), hence \(N^\perp\cap H^{2,\alpha}=\{0\}\) for every \(\alpha\ge\frac12\). (Under RH, \(N^\perp=\{0\}\), so the statement is trivial; without RH it says that every nonzero obstruction, if one exists, has Sobolev regularity strictly below \(1/2\).) Equivalently, \(N\) is dense in \(H^{2,-1/2}\), and \(\mathcal J^{1/2}N\) is dense in \(H^2(\mathbb D)\). This settles open point 1 of Volume I, Part VIII (`smy3fiw8o/m6`, §8), and the endpoint \(\alpha=\frac12\) of its open point 3, as well as the general critical intersection left open in `smy578f5e/m7`, `smy58ipnt_m2` and `smy594pev/m7`.
* **What is not claimed.** We do not prove \(N^\perp=\{0\}\), do not prove density of \(N\) in \(H^2\), and do not prove RH. We do not decide \(N^\perp\cap H^{2,\alpha}\) for \(0<\alpha<\frac12\); by (A3) that would yield new zero-free half-planes beyond the classical ones. We do not address the derivative-density question for \(\alpha<\frac12\), the fractional backward-difference question for \(0<\beta<1\), or any statement about individual zeta zeros. We do not claim that every element of \(N^\perp\) is a combination of zeta kernels, or conversely.
* **Sharpness of the endpoint.** The statement at \(\alpha=\frac12\) is unconditional; for \(\alpha<\frac12\) the vanishing of \(N^\perp\cap H^{2,\alpha}\) implies an open zero-free statement, so \(\frac12\) is the sharp unconditional endpoint for this scale. If RH fails, \(N^\perp\) may still contain nonzero elements of regularity strictly below \(\frac12\); the theorem only excludes regularity \(\ge\frac12\).
* **Classical input.** The only non-project input is the classical prime number theorem with the de la Vallée Poussin error (C1), stated explicitly in §2.1 and used through Abel summation in Lemma 3.1. All other arguments are elementary.
* **Priority.** No literature-priority claim is made.
