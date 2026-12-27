# Infinite zeta-kernel series with a real-part gap in the Hardy–Beurling–Nyman space

## Abstract

Let \(H^{2,\alpha}(\mathbb D)\) be the shifted Hadamard–Sobolev scale on the Hardy space of the unit disk, let \(N=\operatorname{span}\{h_k:k\ge2\}\) be the Beurling–Nyman space, and let \(\kappa_s\) be the zeta kernel of the archived report `smy578f5e/m7`.  The archived report `smy58ipnt_m2` determined the exact Sobolev threshold of every **finite** linear combination of zeta kernels: if \(\beta\) is the minimum real part among its exponents, then the combination lies in \(H^{2,\alpha}\) exactly for \(\alpha<\beta-\frac12\), and its critical partial sums have a strictly positive \(\log N\) coefficient; moreover no nonzero finite combination of kernels belongs to \(N^\perp\cap H^{2,1/2}\).  It explicitly left infinite kernel series open.

In this report we extend the threshold law to a large class of **countably infinite** zeta-kernel series.  Assume the infimum \(\beta>1/2\) of the real parts is attained on a finite nonempty set \(J_0\), the remaining real parts stay at least a fixed \(\delta>0\) above \(\beta\), and the tail series converges in some \(H^{2,\alpha_0}\) with \(\beta-\frac12<\alpha_0<\beta+\delta-\frac12\).  Then for the sum \(g\):

\[
g\in H^{2,\alpha}\quad\Longleftrightarrow\quad 0\le \alpha<\beta-\tfrac12 ,
\tag{A}
\]

and at the critical exponent the exact logarithmic coefficient is still the finite sum over the minimal-real-part block,

\[
\sum_{n=1}^{N}(n+1)^{2\beta-1}\bigl|\widehat g(n)\bigr|^2
 =
 \left(\sum_{j\in J_0}|c_j|^2\frac{|s_j-1|^2}{|s_j|^2}\right)\log N+O(1).
\tag{B}
\]

We give an explicit norm bound which yields a concrete coefficient summability condition sufficient for the tail hypothesis, and explicit bounds for the \(O(1)\) remainder.  As a corollary, no nonzero infinite series of this kind supported at zeros of \(\zeta\) (with \(\Re s>1/2\)) can be an element of the critical annihilator slice \(N^\perp\cap H^{2,1/2}\).  This extends the finite-combination exclusion of `smy58ipnt_m2` to infinite series with a real-part gap.  RH is neither assumed nor proved.  No literature-priority claim is made.

---

## 1. Setting and archived inputs

Let \(\mathbb D=\{z\in\mathbb C:|z|<1\}\) and
\[
H^2(\mathbb D)=\Bigl\{f(z)=\sum_{n\ge0}a_nz^n:\ \|f\|_2^2:=\sum_{n\ge0}|a_n|^2<\infty\Bigr\},
\qquad
\langle f,g\rangle=\sum_{n\ge0}a_n\overline{b_n}.
\]
For real \(\alpha\ge0\),
\[
H^{2,\alpha}:=\Bigl\{f(z)=\sum_{n\ge0}a_nz^n:\
 \|f\|_{H^{2,\alpha}}^2:=\sum_{n\ge0}(n+1)^{2\alpha}|a_n|^2<\infty\Bigr\}.
\tag{1.1}
\]
For \(k\ge2\) set
\[
h_k(z)=\frac1{1-z}\log\!\left(\frac{1+z+\cdots+z^{k-1}}{k}\right)
      =\frac1{1-z}\log\!\left(\frac{1-z^k}{k(1-z)}\right),
\qquad
N:=\operatorname{span}_{\mathbb C}\{h_k:k\ge2\}\subset H^2(\mathbb D).
\tag{1.2}
\]
Write \(N^\perp\) for the orthogonal complement of \(N\) in \(H^2(\mathbb D)\).

We quote the following archived inputs; they are not re-proved here.

* **(K1) Zeta kernels** (`smy578f5e/m7`, also used in `smy58ipnt_m2`).  For
  \(\sigma=\Re s>\frac12\), \(s\ne0\), the zeta kernel is
  \[
  \kappa_s(z)=\sum_{n=0}^{\infty}\overline{\phi_n(s)}\,z^n\in H^2(\mathbb D),
  \qquad
  \phi_0(s)=-\frac1s,\quad
  \phi_n(s)=\frac{n^{1-s}-(n+1)^{1-s}}s
  =\frac{s-1}{s}\int_n^{n+1}t^{-s}\,dt\quad(n\ge1).
  \tag{1.3}
  \]
  In particular \(\widehat{\kappa_s}(0)=-1/\bar s\) and, for \(n\ge1\),
  \[
  \widehat{\kappa_s}(n)=\overline{\phi_n(s)}
  =\frac{\bar s-1}{\bar s}\int_n^{n+1}t^{-\bar s}\,dt,
  \qquad
  \bigl|\widehat{\kappa_s}(n)\bigr|\le \frac{|s-1|}{|s|}\,n^{-\sigma}.
  \tag{1.4}
  \]
  Also \(\kappa_1\equiv-1\), because \(\phi_0(1)=-1\) and \(\phi_n(1)=0\) for \(n\ge1\).

* **(K2) Reproducing identity** (`smy578f5e/m7`).  For every \(k\ge2\),
  \[
  \langle h_k,\kappa_s\rangle
  =\frac{\zeta(s)}s\bigl(1-k^{\,1-s}\bigr)
  \qquad(\Re s>\tfrac12),
  \tag{1.5}
  \]
  with removable value \(\log k\) at \(s=1\).  In particular, if \(\zeta(s)=0\) and \(\Re s>\frac12\), then \(\kappa_s\in N^\perp\).

* **(K3) Coefficient expansion and single-kernel threshold** (`smy578f5e/m7`, `smy58ipnt_m2`).  Writing
  \[
  C_s:=\frac{\bar s-1}{\bar s},\qquad
  \widehat{\kappa_s}(n)=C_s\,n^{-\bar s}+R_n(s)\quad(n\ge1),
  \tag{1.6}
  \]
  one has
  \[
  |R_n(s)|\le |s-1|\,n^{-\sigma-1}\quad(n\ge1).
  \tag{1.7}
  \]
  For \(s\ne1\),
  \[
  \kappa_s\in H^{2,\alpha}\iff \alpha<\sigma-\frac12,
  \qquad
  \sum_{n=1}^{N}(n+1)^{2\sigma-1}|\widehat{\kappa_s}(n)|^2
  =\frac{|s-1|^2}{|s|^2}\log N+O_s(1).
  \tag{1.8}
  \]

* **(K4) Finite-combination endpoint law** (`smy58ipnt_m2`, Theorem 2.1).  If
  \(s_1,\dots,s_r\) are distinct with \(\Re s_j>\frac12\), \(s_j\ne1\), and \(c_j\ne0\), and
  \[
  f=\sum_{j=1}^{r}c_j\kappa_{s_j},\qquad
  \beta=\min_{1\le j\le r}\Re s_j,
  \]
  then
  \[
  f\in H^{2,\alpha}\iff 0\le\alpha<\beta-\frac12,
  \tag{1.9}
  \]
  and at \(\alpha=\beta-\frac12\),
  \[
  \sum_{n=1}^{N}(n+1)^{2\beta-1}|\widehat f(n)|^2
  =\left(\sum_{\Re s_j=\beta}|c_j|^2\frac{|s_j-1|^2}{|s_j|^2}\right)\log N+O(1).
  \tag{1.10}
  \]
  The logarithmic coefficient is strictly positive.

* **(K5) Closedness and zero-free half-plane.**  \(N^\perp\) is a closed subspace of \(H^2(\mathbb D)\), and the Euler product gives \(\zeta(s)\ne0\) for \(\Re s>1\).

---

## 2. Main results

### Theorem 2.1 (Infinite zeta-kernel series with a real-part gap)

Let \(J\) be a countable index set, and for every \(j\in J\) let
\[
s_j=\sigma_j+i\tau_j,\qquad c_j\in\mathbb C\setminus\{0\},
\]
where the \(s_j\) are pairwise distinct, \(s_j\notin\{0,1\}\), and \(\sigma_j>\frac12\).  Put
\[
\beta:=\inf_{j\in J}\sigma_j,\qquad
J_0:=\{j\in J:\sigma_j=\beta\}.
\]
Assume:

1. \(J_0\) is finite and nonempty;
2. there exists \(\delta>0\) such that \(\sigma_j\ge\beta+\delta\) for every \(j\in J\setminus J_0\);
3. there exists a real \(\alpha_0\) with
   \[
   \beta-\frac12<\alpha_0<\beta+\delta-\frac12
   \tag{2.1}
   \]
   such that the tail series
   \[
   h:=\sum_{j\in J\setminus J_0}c_j\kappa_{s_j}
   \tag{2.2}
   \]
   converges in \(H^{2,\alpha_0}(\mathbb D)\).

Then \(g:=\sum_{j\in J}c_j\kappa_{s_j}\in H^2(\mathbb D)\) is well defined, and:

1. **Exact Sobolev threshold.**  For every real \(\alpha\ge0\),
   \[
   g\in H^{2,\alpha}
   \quad\Longleftrightarrow\quad
   0\le\alpha<\beta-\frac12.
   \tag{2.3}
   \]
2. **Exact critical logarithmic divergence.**  With
   \[
   C_0:=\sum_{j\in J_0}|c_j|^2\frac{|s_j-1|^2}{|s_j|^2}>0,
   \tag{2.4}
   \]
   one has, as \(N\to\infty\),
   \[
   \sum_{n=1}^{N}(n+1)^{2\beta-1}\bigl|\widehat g(n)\bigr|^2
   =C_0\log N+O(1).
   \tag{2.5}
   \]
   An explicit bound for the \(O(1)\) term is given in (3.13) below.
3. **Pole kernel.**  A finite number of additional terms \(c\kappa_1\) affects only the \(n=0\) coefficient and leaves (2.3)–(2.5) unchanged.

### Corollary 2.2 (Concrete coefficient summability criterion)

Assume hypotheses 1–2 of Theorem 2.1 (so \(J_0\) is finite and nonempty and \(\sigma_j\ge\beta+\delta\) for \(j\notin J_0\)), and put \(\alpha_0:=\beta-\frac12+\frac{\delta}{2}\).  If
\[
\sum_{j\in J\setminus J_0}|c_j|
\left(
\frac{1}{|s_j|^2}
+\frac{|s_j-1|^2}{|s_j|^2}\,2^{2\alpha_0}\,
\frac{2\sigma_j-2\alpha_0}{2\sigma_j-2\alpha_0-1}
\right)^{1/2}
<\infty,
\tag{2.6}
\]
then the tail series (2.2) converges absolutely in \(H^{2,\alpha_0}\); hence the hypotheses of Theorem 2.1 hold and all its conclusions follow.

### Corollary 2.3 (No such infinite kernel series in the critical annihilator slice)

In the setting of Theorem 2.1, suppose in addition that
\[
\zeta(s_j)=0\qquad\text{for every }j\in J.
\tag{2.7}
\]
Then
\[
g\in N^\perp,\qquad g\ne0,\qquad g\notin H^{2,1/2}.
\tag{2.8}
\]
In particular, no nonzero convergent infinite series of this kind whose terms are zeta kernels at zeros with \(\Re s_j>\frac12\) and whose real parts have a finite minimum separated from the rest can belong to \(N^\perp\cap H^{2,1/2}\).

---

## 3. Proofs

### 3.1. Explicit norm bound and finite-block estimates

**Lemma 3.1 (Explicit \(H^{2,\alpha}\) norm bound).**  Let \(\sigma=\Re s>\frac12\), \(s\ne0\), and let \(\alpha\ge0\) satisfy \(\sigma>\alpha+\frac12\).  Then
\[
\|\kappa_s\|_{H^{2,\alpha}}^2
\le
\frac1{|s|^2}
+\frac{|s-1|^2}{|s|^2}\,2^{2\alpha}\,
\frac{2\sigma-2\alpha}{2\sigma-2\alpha-1}.
\tag{3.1}
\]

**Proof.**  By (1.4), the \(n=0\) coefficient contributes \(|s|^{-2}\).  For \(n\ge1\),
\[
(n+1)^{2\alpha}\bigl|\widehat{\kappa_s}(n)\bigr|^2
\le \frac{|s-1|^2}{|s|^2}(n+1)^{2\alpha}n^{-2\sigma}
\le \frac{|s-1|^2}{|s|^2}\,2^{2\alpha}\,n^{2\alpha-2\sigma},
\]
because \((n+1)^{2\alpha}\le(2n)^{2\alpha}\) for \(\alpha\ge0\), \(n\ge1\).  Since \(2\sigma-2\alpha>1\),
\[
\sum_{n=1}^{\infty}n^{2\alpha-2\sigma}
=\zeta(2\sigma-2\alpha)
\le 1+\int_1^\infty x^{2\alpha-2\sigma}\,dx
=\frac{2\sigma-2\alpha}{2\sigma-2\alpha-1}.
\]
This proves (3.1). \(\square\)

**Lemma 3.2 (Finite minimal block).**  Let \(J_0\) be finite, \(s_j=\beta+i\tau_j\) with \(\beta>\frac12\), \(s_j\ne1\), and \(c_j\ne0\).  Put
\[
f:=\sum_{j\in J_0}c_j\kappa_{s_j},\qquad
A_j:=c_j\,\frac{\bar s_j-1}{\bar s_j},\qquad
K_A:=\sum_{j\in J_0}|A_j|,\qquad
K_R:=\sum_{j\in J_0}|c_j|\,|s_j-1|,
\qquad K_f:=K_A+K_R.
\tag{3.2}
\]
Then, for \(n\ge1\),
\[
\widehat f(n)=P_n+E_n,\qquad
P_n:=n^{-\beta}\sum_{j\in J_0}A_j\,n^{i\tau_j},
\qquad
|E_n|\le K_R\,n^{-\beta-1},
\qquad
|\widehat f(n)|\le K_f\,n^{-\beta}.
\tag{3.3}
\]
Moreover, with \(C_0=\sum_{j\in J_0}|A_j|^2>0\) and \(p:=2\beta-1>0\),
\[
Q_N(f):=\sum_{n=1}^{N}(n+1)^{p}|\widehat f(n)|^2
\]
satisfies, for every \(N\ge1\),
\[
\bigl|Q_N(f)-C_0\log N\bigr|\le K_{\mathrm{fin}},
\tag{3.4}
\]
where
\[
\begin{aligned}
K_{\mathrm{fin}}:={}&
C_p K_f^2\frac{\pi^2}{6}
+2K_AK_R\frac{\pi^2}{6}
+K_R^2\zeta(3)
+C_0(\gamma+1)\\
&+\sum_{\substack{j,k\in J_0\\ j\ne k}}|A_jA_k|
\left(\frac{\pi^2\bigl(1+|\tau_j-\tau_k|\bigr)}{6}
+\frac{2}{|\tau_j-\tau_k|}\right),
\end{aligned}
\tag{3.5}
\]
with \(C_p:=p\max(1,2^{p-1})\) and \(\gamma\) the Euler–Mascheroni constant.

**Proof.**  Formula (3.3) is immediate from (1.6)–(1.7), because \(n^{-\bar s_j}=n^{-\beta+i\tau_j}\) and \(|C_{s_j}|=|s_j-1|/|s_j|\).  For (3.4), write \(w_n=(n+1)^p\).  Since the derivative of \(x\mapsto(1+x)^p\) on \([0,1]\) is at most \(C_p\), we have
\[
0\le w_n-n^p=n^p\bigl((1+1/n)^p-1\bigr)\le C_p\,n^{p-1}.
\]
Hence
\[
\left|\sum_{n=1}^{N}\bigl(w_n-n^p\bigr)|\widehat f(n)|^2\right|
\le C_p K_f^2\sum_{n=1}^{\infty}n^{p-1-2\beta}
=C_pK_f^2\sum_{n=1}^{\infty}n^{-2}
\le C_pK_f^2\frac{\pi^2}{6}.
\tag{3.6}
\]
Next, using \(P_n\) and \(E_n\),
\[
\sum_{n=1}^{N}n^p|\widehat f(n)|^2
=\sum_{n=1}^{N}n^p|P_n|^2
+2\operatorname{Re}\sum_{n=1}^{N}n^p P_n\overline{E_n}
+\sum_{n=1}^{N}n^p|E_n|^2.
\tag{3.7}
\]
Since \(|P_n|\le K_A n^{-\beta}\) and \(|E_n|\le K_R n^{-\beta-1}\), the last two sums are bounded in absolute value by
\[
2K_AK_R\sum_{n\ge1}n^{-2}+K_R^2\sum_{n\ge1}n^{-3}
\le 2K_AK_R\frac{\pi^2}{6}+K_R^2\zeta(3).
\tag{3.8}
\]
Finally,
\[
\sum_{n=1}^{N}n^p|P_n|^2
=\sum_{j,k\in J_0}A_j\overline{A_k}
\sum_{n=1}^{N}n^{-1+i(\tau_j-\tau_k)}.
\tag{3.9}
\]
For \(j=k\), the inner sum is \(H_N=\log N+\gamma+O(1/N)\), so its total contribution is \(C_0\log N+O(C_0(\gamma+1))\).  For \(\delta_0:=\tau_j-\tau_k\ne0\), the archived bound (proved in `smy58ipnt_m2`, eq. (3.15))
\[
\left|\sum_{n=1}^{N}n^{-1+i\delta_0}\right|
\le \frac{\pi^2(1+|\delta_0|)}{6}+\frac{2}{|\delta_0|}
\tag{3.10}
\]
gives the last line of (3.5).  Combining (3.6)–(3.10) proves (3.4). \(\square\)

**Lemma 3.3 (Explicit tail cross estimate).**  Let \(p=2\beta-1\) and let \(h\in H^{2,\alpha_0}\) with \(\alpha_0>\beta-\frac12\).  Then for every \(N\ge1\),
\[
\left|\sum_{n=1}^{N}(n+1)^p|\widehat f(n)+\widehat h(n)|^2
      -\sum_{n=1}^{N}(n+1)^p|\widehat f(n)|^2\right|
\le
2^{p+1}K_f\|h\|_{H^{2,\alpha_0}}
\left(\frac{2\alpha_0-2\beta+2}{2\alpha_0-2\beta+1}\right)^{1/2}
+\|h\|_{H^{2,\alpha_0}}^2.
\tag{3.11}
\]
**Proof.**  Since \((n+1)^p\le 2^pn^p\) for \(n\ge1\) and \(|\widehat f(n)|\le K_fn^{-\beta}\), the cross term is at most
\[
2\sum_{n=1}^{N}(n+1)^p|\widehat f(n)|\,|\widehat h(n)|
\le 2^{p+1}K_f\sum_{n\ge1}n^{\beta-1}|\widehat h(n)|.
\]
By Cauchy–Schwarz,
\[
\sum_{n\ge1}n^{\beta-1}|\widehat h(n)|
=\sum_{n\ge1}\frac{n^{\beta-1}}{(n+1)^{\alpha_0}}\,
      (n+1)^{\alpha_0}|\widehat h(n)|
\le \|h\|_{H^{2,\alpha_0}}
\left(\sum_{n\ge1}n^{2\beta-2-2\alpha_0}\right)^{1/2}.
\]
The exponent \(2\beta-2-2\alpha_0<-1\), so the sum is at most
\(\zeta(2\alpha_0-2\beta+2)\le \frac{2\alpha_0-2\beta+2}{2\alpha_0-2\beta+1}\).
The \(\widehat h\)-squared term is at most
\(\sum_{n\ge1}(n+1)^{2\alpha_0}|\widehat h(n)|^2\le\|h\|_{H^{2,\alpha_0}}^2\),
because \(2\beta-1<2\alpha_0\). \(\square\)

### 3.2. Proof of Theorem 2.1

By Lemma 3.2 the finite block \(f=\sum_{j\in J_0}c_j\kappa_{s_j}\) lies in \(H^2\).  The tail \(h\) lies in \(H^{2,\alpha_0}\subset H^2\) by hypothesis, so \(g=f+h\in H^2\) is well defined.

**Membership \(\alpha<\beta-\frac12\).**  Since \(\alpha<\beta-\frac12<\alpha_0\), we have
\(\|h\|_{H^{2,\alpha}}\le\|h\|_{H^{2,\alpha_0}}<\infty\).  The finite block \(f\) lies in \(H^{2,\alpha}\) by (1.9).  Hence \(g=f+h\in H^{2,\alpha}\).

**Critical divergence and threshold.**  Set \(p=2\beta-1\).  By Lemma 3.3 with \(h\in H^{2,\alpha_0}\),
\[
\sum_{n=1}^{N}(n+1)^{p}|\widehat g(n)|^2
=\sum_{n=1}^{N}(n+1)^{p}|\widehat f(n)|^2+O_{f,h}(1)
=C_0\log N+O_{f,h}(1)
\tag{3.12}
\]
by Lemma 3.2.  More explicitly, by (3.4) and (3.11),
\[
\left|\sum_{n=1}^{N}(n+1)^{p}|\widehat g(n)|^2-C_0\log N\right|
\le
K_{\mathrm{fin}}
+2^{p+1}K_f\|h\|_{H^{2,\alpha_0}}
 \left(\frac{2\alpha_0-2\beta+2}{2\alpha_0-2\beta+1}\right)^{1/2}
+\|h\|_{H^{2,\alpha_0}}^2 .
\tag{3.13}
\]
In particular the partial sums at \(\alpha=\beta-\frac12\) tend to \(+\infty\), so \(g\notin H^{2,\beta-1/2}\).  For \(\alpha\ge\beta-\frac12\) the weights \((n+1)^{2\alpha}\) dominate \((n+1)^{2\beta-1}\), so the \(H^{2,\alpha}\) partial sums diverge as well.  Together with the previous paragraph, this proves (2.3), and (2.5) follows from (3.12).  The coefficient \(C_0\) is strictly positive because \(J_0\ne\varnothing\), \(c_j\ne0\), and \(s_j\ne1\).

Finally, adding finitely many terms \(c\kappa_1\) changes only \(\widehat g(0)\), since \(\kappa_1=-1\) has no coefficients \(n\ge1\); this proves part 3. \(\square\)

### 3.3. Proof of Corollary 2.2

Set \(\alpha_0=\beta-\frac12+\frac{\delta}{2}\).  Then
\[
\beta-\frac12<\alpha_0<\beta+\delta-\frac12,
\]
as required by (2.1).  For \(j\in J\setminus J_0\), \(\sigma_j\ge\beta+\delta\), hence
\[
\sigma_j-\alpha_0-\tfrac12
\ge \beta+\delta-\Bigl(\beta-\frac12+\frac{\delta}{2}\Bigr)-\frac12
=\frac{\delta}{2}>0.
\]
Thus Lemma 3.1 applies to every tail kernel and gives
\(\|c_j\kappa_{s_j}\|_{H^{2,\alpha_0}}\le |c_j|\times\) the square root in (2.6).  The sum condition (2.6) therefore implies the absolute convergence of \(\sum_{j\notin J_0}c_j\kappa_{s_j}\) in the Banach space \(H^{2,\alpha_0}\).  This is precisely hypothesis 3 of Theorem 2.1. \(\square\)

### 3.4. Proof of Corollary 2.3

Assume \(\zeta(s_j)=0\) for all \(j\in J\).  By (1.5), \(\kappa_{s_j}\in N^\perp\) for every \(j\).  Since the finite block belongs to \(N^\perp\) and the tail converges in \(H^{2,\alpha_0}\subset H^2\) and \(N^\perp\) is closed in \(H^2\), we get \(g\in N^\perp\).  By (2.5), \(g\ne0\).

Because \(\Re s_j>\frac12\) and \(\zeta(s_j)=0\), the Euler product implies \(\sigma_j\le1\) for every \(j\); hence \(\beta\le1\).  If \(\beta<1\), then \(\beta-\frac12<\frac12\), so \(g\notin H^{2,\beta-1/2}\) from (2.3) implies \(g\notin H^{2,1/2}\).  If \(\beta=1\), then \(g\notin H^{2,\beta-1/2}=H^{2,1/2}\) directly.  Thus \(g\notin H^{2,1/2}\). \(\square\)

---

## 4. Deterministic numerical verification

The script `verify.py` (output saved in `verify_output.txt`, ending with `ALL CHECKS PASSED`) checks the following, using double precision for arrays and high-precision `mpmath` for individual coefficient/identity evaluations:

1. the coefficient formula (1.3) and the remainder bound (1.7) at sample \(s,n\);
2. the explicit norm bound (3.1) against partial sums for several \((s,\alpha)\);
3. the archived reproducing identity (1.5) at a generic \(s\) with \(\Re s>1\);
4. a concrete infinite series with two minimal terms at \(\beta=0.8\) and a geometrically decaying tail at \(\sigma_j\ge1.2\), verifying:
   - the tail coefficient condition (2.6);
   - convergence of the \(H^{2,\alpha_0}\) tail partial sums;
   - the explicit bound (3.13);
   - the empirical critical logarithmic slope and bounded residual (2.5);
   - convergence of partial sums below threshold and divergence at/above threshold;
5. a second instance with \(\beta=1\) (critical exponent \(1/2\)) confirming the same bounded residual and log growth.

Numerical checks are corroborative, not part of the proof.

---

## 5. Scope, limitations, and relation to archived work

* **Relation to `smy58ipnt_m2`.**  That report proved the finite-combination threshold theorem (K4) and showed that the algebraic span of all zeta kernels has trivial intersection with \(N^\perp\cap H^{2,1/2}\).  It explicitly stated that infinite kernel series were not covered because cancellation could occur in the infinite case.  The present report proves that a countable infinite series still obeys the finite threshold law whenever the infimum of the real parts is attained finitely, the rest of the spectrum is separated by a gap \(\delta>0\), and the tail converges in some \(H^{2,\alpha_0}\) above the minimal critical exponent \(\beta-\frac12\).  Corollary 2.3 extends the exclusion from finite combinations to this class of infinite series.
* **Relation to `smy578f5e/m7` and archived Part VIII (`smy3fiw8o/m6`).**  The kernel definition, reproducing identity, coefficient expansion, and single-kernel Sobolev law are taken from `smy578f5e/m7`; the Hardy–Beurling–Nyman space and its \(N^\perp\) notation come from archived Part VIII.  The unconditional theorem \(N^\perp\cap H^{2,\alpha}=\{0\}\) for \(\alpha>\frac12\) is not re-proved and is not needed here.
* **What is not claimed.**
  - The general critical intersection \(N^\perp\cap H^{2,1/2}\) is not decided; no non-kernel obstruction is constructed or excluded.
  - The theorem does not cover infinite series whose real parts accumulate at their infimum \(\beta\) (no gap), nor tails that do not converge in any \(H^{2,\alpha_0}\) with \(\alpha_0>\beta-\frac12\).  Such series may exhibit additional cancellation not treated here.
  - No assertion is made that the kernels span \(N^\perp\), nor that every element of \(N^\perp\) has a kernel expansion.
  - RH is neither assumed nor proved.  If RH holds, \(N^\perp=\{0\}\) and Corollary 2.3 is vacuous; if RH fails, the corollary restricts only the gap-separated infinite-kernel part of \(N^\perp\).
  - All numerical checks are corroborative; no literature-priority claim is made.
