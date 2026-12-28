# Critical Sobolev endpoint of finite zeta-kernel combinations in the Hardy–Beurling–Nyman annihilator

## Abstract

Let \(h_k\) \((k\ge 2)\) be the Hardy-space Nyman–Beurling generators, \(N=\operatorname{span}\{h_k:k\ge2\}\), and let \(\kappa_s\in H^2(\mathbb D)\) be the zeta kernel at \(s\), defined for \(\Re s>\frac12\).  The archived report `smy578f5e/m7` determined the exact Hadamard–Sobolev order of each individual kernel:
\[
\kappa_s\in H^{2,\alpha}\iff \alpha<\Re s-\tfrac12.
\]
In this report we determine the corresponding endpoint law for every **finite linear combination** of kernels.  If
\[
g=\sum_{j=1}^r c_j\kappa_{s_j},\qquad s_j\ne1,\quad c_j\ne0,
\]
with distinct \(s_j\) satisfying \(\Re s_j>\frac12\), put
\[
\beta:=\min_{1\le j\le r}\Re s_j .
\]
Then, unconditionally,
\[
g\in H^{2,\alpha}\iff 0\le \alpha<\beta-\tfrac12,
\tag{A}
\]
and at the critical exponent \(\alpha=\beta-\frac12\),
\[
\sum_{n=1}^{N}(n+1)^{2\beta-1}\bigl|\widehat g(n)\bigr|^2
=
\left(\sum_{\Re s_j=\beta}|c_j|^2\frac{|s_j-1|^2}{|s_j|^2}\right)\log N
+O_{s_j,c_j}(1).
\tag{B}
\]
Thus it is the **smallest**, not the largest, real part in a finite combination that controls the Sobolev threshold, and distinct critical-real-part exponents add their logarithmic coefficient without cancellation.  Adding a multiple of the pole kernel \(\kappa_1\equiv-1\) changes only the \(n=0\) coefficient and has no effect on (A)–(B).

As an application, we prove that the whole algebraic span of all zeta kernels has trivial intersection with the critical annihilator slice:
\[
(\operatorname{span}_{\mathbb C}\{\kappa_s:\Re s>\tfrac12,\ s\ne0\})
   \cap N^\perp\cap H^{2,1/2}=\{0\}.
\tag{C}
\]
Equivalently, no nonzero finite linear combination of zeta kernels can be an \(H^{2,1/2}\)-regular orthogonal obstruction in the Beurling–Nyman space.  This does not settle the general critical intersection \(N^\perp\cap H^{2,1/2}\), nor any question involving infinite kernel series or non-kernel obstructions; those limitations are stated explicitly in Section 5.

---

## 1. Setting and archived inputs

Let \(\mathbb D=\{z\in\mathbb C:|z|<1\}\), and write
\[
H^2(\mathbb D)=\Bigl\{f(z)=\sum_{n\ge0}a_nz^n:\ \|f\|_2^2=\sum_{n\ge0}|a_n|^2<\infty\Bigr\},
\qquad
\langle f,g\rangle=\sum_{n\ge0}a_n\overline{b_n}.
\]
For real \(\alpha\ge0\), define the shifted Hadamard–Sobolev space
\[
H^{2,\alpha}:=\Bigl\{f(z)=\sum_{n\ge0}a_nz^n:\ 
   \|f\|_{H^{2,\alpha}}^2:=\sum_{n\ge0}(n+1)^{2\alpha}|a_n|^2<\infty\Bigr\}.
\tag{1.1}
\]
For \(k\ge2\), put
\[
h_k(z)=\frac{1}{1-z}\log\!\left(\frac{1+z+\cdots+z^{k-1}}{k}\right)
      =\frac{1}{1-z}\log\!\left(\frac{1-z^k}{k(1-z)}\right),
\qquad
N:=\operatorname{span}_{\mathbb C}\{h_k:k\ge2\}\subset H^2(\mathbb D).
\tag{1.2}
\]

We use the following results from the archived report `smy578f5e/m7`, which in turn uses the coefficient formula of archived Part VIII (`smy3fiw8o/m6`); they are quoted as inputs and are not re-proved as new results:

* **(K1)** For \(\Re s=\sigma>\frac12\) and \(s\ne0\), the zeta kernel
  \[
  \kappa_s(z)=\sum_{n=0}^{\infty}\overline{\phi_n(s)}\,z^n,
  \quad
  \phi_0(s)=-\frac1s,
  \quad
  \phi_n(s)=\frac{n^{1-s}-(n+1)^{1-s}}{s}
  =\frac{s-1}{s}\int_n^{n+1}t^{-s}\,dt\quad(n\ge1),
  \tag{1.3}
  \]
  belongs to \(H^2(\mathbb D)\).  Also \(\kappa_1\equiv-1\): the coefficients \(\phi_n(1)\) vanish for \(n\ge1\).
* **(K2)** For every integer \(k\ge2\),
  \[
  \langle h_k,\kappa_s\rangle
  =\frac{\zeta(s)}{s}\bigl(1-k^{\,1-s}\bigr),
  \qquad \Re s>\frac12,
  \tag{1.4}
  \]
  with the removable limiting value \(\log k\) at \(s=1\).
* **(K3)** For a single kernel and \(s\ne1\),
  \[
  \kappa_s\in H^{2,\alpha}\iff \alpha<\sigma-\frac12,
  \qquad
  \sum_{n=1}^{N}(n+1)^{2\sigma-1}\bigl|\widehat{\kappa_s}(n)\bigr|^2
  =\frac{|s-1|^2}{|s|^2}\log N+O_s(1).
  \tag{1.5}
  \]

We also use the elementary fact that \(\zeta(s)\ne0\) for \(\Re s>1\) (Euler product); no zero-free input on \(\Re s\le1\) is required.

---

## 2. Main results

### Theorem 2.1 (Exact threshold and critical logarithm for finite kernel combinations)

Let \(r\ge1\), let \(s_1,\dots,s_r\) be distinct complex numbers with
\[
\Re s_j>\frac12,\qquad s_j\ne1,
\]
and let \(c_1,\dots,c_r\in\mathbb C\) be not all zero.  Define
\[
g(z):=\sum_{j=1}^{r} c_j\,\kappa_{s_j}(z),
\qquad
\beta:=\min_{1\le j\le r}\Re s_j.
\tag{2.1}
\]
Then:

1. **Membership threshold.**  For every real \(\alpha\ge0\),
   \[
   g\in H^{2,\alpha}
   \quad\Longleftrightarrow\quad
   \alpha<\beta-\frac12.
   \tag{2.2}
   \]
2. **Exact critical logarithmic divergence.**  At \(\alpha=\beta-\frac12\),
   \[
   \sum_{n=1}^{N}(n+1)^{2\beta-1}\bigl|\widehat g(n)\bigr|^2
   =
   \left(\sum_{\substack{1\le j\le r\\ \Re s_j=\beta}}
      |c_j|^2\,\frac{|s_j-1|^2}{|s_j|^2}\right)\log N
   +O_{s_j,c_j}(1)
   \qquad(N\to\infty).
   \tag{2.3}
   \]
   The coefficient of \(\log N\) is strictly positive.
3. **Pole kernel and pure constant.**  Adding \(c_0\kappa_1\) to \(g\) changes only \(\widehat g(0)\), so (2.2)–(2.3) are unchanged.  If all \(c_1,\dots,c_r\) are zero and only \(c_0\kappa_1\ne0\) remains, the resulting function is a nonzero constant and lies in every \(H^{2,\alpha}\).

### Theorem 2.2 (No finite zeta-kernel combination reaches the critical annihilator endpoint)

Let \(N^\perp\) be the orthogonal complement of \(N\) in \(H^2(\mathbb D)\), and let
\[
\mathcal K:=\{\kappa_s:\ \Re s>\tfrac12,\ s\ne0\}
\subset H^2(\mathbb D).
\]
Then
\[
\bigl(\operatorname{span}_{\mathbb C}\mathcal K\bigr)
   \cap N^\perp\cap H^{2,1/2}=\{0\}.
\tag{2.4}
\]
In particular, if a finite linear combination \(g=\sum_j c_j\kappa_{\rho_j}\) of kernels at zeros \(\rho_j\) of \(\zeta\) with \(\Re\rho_j>\frac12\) belongs to \(H^{2,1/2}\), then all \(c_j=0\).

Equivalently: every nonzero finite combination of zeta kernels supported at zeros with \(\Re\rho>\frac12\) fails to belong to \(H^{2,1/2}\), and in fact has exact Sobolev threshold \(\beta-\frac12\), where \(\beta\) is the smallest real part of the participating zeros.

---

## 3. Proof of Theorem 2.1

### 3.1. A two-sided coefficient expansion

Write \(s=\sigma+i\tau\) with \(\sigma>\frac12\).  By (1.3),
\[
\widehat{\kappa_s}(n)=\overline{\phi_n(s)}
 =\frac{\bar s-1}{\bar s}\int_n^{n+1}t^{-\bar s}\,dt
 \qquad(n\ge1).
\tag{3.1}
\]
Set
\[
C_s:=\frac{\bar s-1}{\bar s},
\qquad
R_n(s):=\widehat{\kappa_s}(n)-C_s n^{-\bar s}.
\tag{3.2}
\]
For \(u\in[0,1]\), the function \(u\mapsto(n+u)^{-\bar s}\) has derivative
\[
\partial_u (n+u)^{-\bar s}=-\bar s\,(n+u)^{-\bar s-1},
\]
whose modulus is at most \(|s|(n+u)^{-\sigma-1}\le |s|\,n^{-\sigma-1}\).  Hence
\[
\left|\int_n^{n+1}t^{-\bar s}\,dt-n^{-\bar s}\right|
\le \sup_{0\le u\le1}\left|(n+u)^{-\bar s}-n^{-\bar s}\right|
\le |s|\,n^{-\sigma-1}.
\]
Multiplying by \(|C_s|=|s-1|/|s|\) gives the explicit remainder bound
\[
\bigl|R_n(s)\bigr|\le |s-1|\,n^{-\sigma-1},
\qquad n\ge1.
\tag{3.3}
\]
Consequently
\[
\widehat{\kappa_s}(n)=C_s n^{-\bar s}+R_n(s),
\qquad
|R_n(s)|\le |s-1|\,n^{-\sigma-1}.
\tag{3.4}
\]

Now form the finite combination \(g=\sum_{j=1}^r c_j\kappa_{s_j}\).  Let
\[
J:=\{j:\Re s_j=\beta\},
\qquad
A_j:=c_j C_{s_j}
     =c_j\,\frac{\bar s_j-1}{\bar s_j}\quad(j\in J).
\tag{3.5}
\]
For each \(j\), write \(s_j=\beta_j+i\tau_j\) and recall \(n^{-\bar s_j}=n^{-\beta_j+i\tau_j}\).  Choose
\[
\delta_0:=\min\bigl(\{1\}\cup\{\beta_j-\beta:\beta_j>\beta\}\bigr)>0,
\tag{3.6}
\]
where the second set is omitted if empty.  Then (3.4) yields, for all \(n\ge1\),
\[
\widehat g(n)=P_n+E_n,
\qquad
P_n:=n^{-\beta}\sum_{j\in J}A_j\,n^{i\tau_j},
\tag{3.7}
\]
with
\[
|E_n|\le K\,n^{-\beta-\delta_0}
\tag{3.8}
\]
for a finite constant \(K=K(s_j,c_j)\).  Indeed, terms with \(\beta_j>\beta\) are \(O(n^{-\beta-\delta_0})\), and all remainder terms are \(O(n^{-\beta-1})\subseteq O(n^{-\beta-\delta_0})\) because \(\delta_0\le1\).  In particular,
\[
\bigl|\widehat g(n)\bigr|\le C\,n^{-\beta}
\qquad(n\ge1)
\tag{3.9}
\]
for some finite \(C\).

### 3.2. Summation of the critical group

Assume first that \(r\ge1\) and all \(s_j\ne1\), so all \(A_j\ne0\).  At the critical weight exponent \(2\beta-1\), consider
\[
Q_N:=\sum_{n=1}^{N}(n+1)^{2\beta-1}\bigl|\widehat g(n)\bigr|^2.
\tag{3.10}
\]
Because \(2\beta-1>0\), the mean value theorem gives
\[
\left|(n+1)^{2\beta-1}-n^{2\beta-1}\right|
 \le C_\beta\,n^{2\beta-2}
 \qquad(n\ge1)
\]
(with the factor \(2^{2\beta-2}\) absorbed if \(\beta>1\)).  Combining this with (3.9) gives
\[
\sum_{n=1}^{N}\left|(n+1)^{2\beta-1}-n^{2\beta-1}\right|
   \bigl|\widehat g(n)\bigr|^2
\le C_\beta C^2\sum_{n=1}^{N}n^{-2}<\infty,
\]
so uniformly in \(N\),
\[
Q_N=\sum_{n=1}^{N}n^{2\beta-1}\bigl|\widehat g(n)\bigr|^2+O(1).
\tag{3.11}
\]
Put
\[
w_n:=n^{-\beta}\sum_{j\in J}A_j\,n^{i\tau_j}=P_n .
\]
Then
\[
n^{2\beta-1}|P_n|^2
 =n^{-1}\left|\sum_{j\in J}A_j n^{i\tau_j}\right|^2
 =\sum_{j,k\in J}A_j\overline{A_k}\,
   n^{-1+i(\tau_j-\tau_k)}.
\tag{3.12}
\]
For diagonal terms \(j=k\),
\[
\sum_{n=1}^{N}n^{-1}=\log N+O(1).
\tag{3.13}
\]
For a non-zero frequency difference \(\delta:=\tau_j-\tau_k\ne0\), we use the elementary estimate
\[
\sum_{n=1}^{N}n^{-1+i\delta}=O_\delta(1).
\tag{3.14}
\]
For completeness, write
\[
n^{-1+i\delta}-\int_n^{n+1}x^{-1+i\delta}\,dx
 =\int_n^{n+1}\bigl(n^{-1+i\delta}-x^{-1+i\delta}\bigr)\,dx .
\]
Since \(\bigl|\frac{d}{dx}x^{-1+i\delta}\bigr|\le(1+|\delta|)x^{-2}\), the \(n\)-th error has modulus at most \((1+|\delta|)n^{-2}\), whose series converges.  Moreover,
\[
\int_1^{N+1}x^{-1+i\delta}\,dx
 =\frac{(N+1)^{i\delta}-1}{i\delta}
 =O_\delta(1).
\]
This proves (3.14), with the explicit bound
\[
\left|\sum_{n=1}^{N}n^{-1+i\delta}\right|
 \le \frac{(1+|\delta|)\pi^2}{6}+\frac{2}{|\delta|}.
\tag{3.15}
\]
Inserting (3.13)–(3.15) into (3.12) yields
\[
\sum_{n=1}^{N}n^{2\beta-1}|P_n|^2
 =\left(\sum_{j\in J}|A_j|^2\right)\log N+O_{A_j,\tau_j}(1).
\tag{3.16}
\]
Here distinct \(\tau_j\) for \(j\in J\) give distinct \(s_j\), and equal \(\tau_j\) were already combined into one index.

Next we control \(E_n\).  From (3.7)–(3.8) and \(n^{2\beta-1}|P_n|^2=O(n^{-1})\),
\[
n^{2\beta-1}|P_n\,E_n|
 \le C K\, n^{2\beta-1}\,n^{-\beta}\,n^{-\beta-\delta_0}
 =C K\,n^{-1-\delta_0},
\]
and
\[
n^{2\beta-1}|E_n|^2\le K^2 n^{-1-2\delta_0}.
\]
Both series converge.  Hence
\[
\sum_{n=1}^{N}n^{2\beta-1}|\widehat g(n)|^2
 =\sum_{n=1}^{N}n^{2\beta-1}|P_n|^2+O(1)
 =\left(\sum_{j\in J}|A_j|^2\right)\log N+O(1),
\tag{3.17}
\]
which, together with (3.11) and \(|A_j|^2=|c_j|^2|s_j-1|^2/|s_j|^2\), proves (2.3).  The coefficient is strictly positive because \(J\ne\varnothing\), \(c_j\ne0\), and \(s_j\ne1\).

### 3.3. Membership threshold

If \(0\le\alpha<\beta-\frac12\), then by (3.9)
\[
\sum_{n=1}^{\infty}(n+1)^{2\alpha}|\widehat g(n)|^2
\le C'\sum_{n=1}^{\infty}n^{2\alpha-2\beta}<\infty,
\]
because \(2\alpha-2\beta<-1\).  The \(n=0\) term is finite, so \(g\in H^{2,\alpha}\).

Conversely, if \(\alpha\ge\beta-\frac12\), then for every \(N\ge1\)
\[
\sum_{n=1}^{N}(n+1)^{2\alpha}|\widehat g(n)|^2
\ge
\sum_{n=1}^{N}(n+1)^{2\beta-1}|\widehat g(n)|^2
\longrightarrow+\infty
\]
by (2.3), since \((n+1)^{2\alpha}\ge(n+1)^{2\beta-1}\).  Thus \(g\notin H^{2,\alpha}\).  This proves (2.2).

Finally, \(\kappa_1\equiv-1\) has coefficient \(n=0\) only, and additions of a multiple of it affect only the \(n=0\) term in the norm; part 3 of Theorem 2.1 follows immediately.

---

## 4. Proof of Theorem 2.2

### 4.1. A finite exponential-polynomial lemma

**Lemma 4.1.** Let \(q_1,\dots,q_r\) be distinct complex numbers with \(q_j\ne0,1\), and let
\[
P(m)=a_0+a_1m+\cdots+a_dm^d
\]
be a polynomial.  If
\[
P(m)+\sum_{j=1}^{r}b_jq_j^m=0
\qquad\text{for every integer }m\ge1,
\tag{4.1}
\]
then \(P\equiv0\) and \(b_1=\cdots=b_r=0\).

**Proof.** Choose \(\rho>0\) so small that \(|z|<\rho\) lies inside all disks \(|q_jz|<1\) and \(|z|<1\).  For \(|z|<\rho\), summing (4.1) multiplied by \(z^m\) over \(m\ge1\) gives identically zero:
\[
\sum_{m\ge1}P(m)z^m+\sum_{j=1}^{r}b_j\frac{q_jz}{1-q_jz}=0.
\tag{4.2}
\]
The first series is a rational function whose only pole is at \(z=1\) (of order at most \(d+1\)); the \(j\)-th term has a simple pole at \(z=1/q_j\), and these poles are distinct and different from \(1\).  Letting \(z\to1/q_j\) in (4.2) shows \(b_j=0\) for every \(j\).  Then the first sum is identically zero, which forces \(P\equiv0\). \(\square\)

### 4.2. Finite combinations in \(N^\perp\)

Let now
\[
g=\sum_{s\in F}c_s\kappa_s\in N^\perp,
\tag{4.3}
\]
where \(F\) is a finite set of distinct complex numbers with \(\Re s>\frac12\), \(s\ne0\), and \(c_s\) not all zero.  We allow \(s=1\) in \(F\); write \(c_1\) for its coefficient if \(1\in F\), and otherwise set \(c_1:=0\).

By (K2) and the limiting value at \(s=1\), orthogonality to every \(h_k\) gives, for all integers \(k\ge2\),
\[
0=\langle h_k,g\rangle
 =\overline{c_1}\log k+\sum_{\substack{s\in F\\s\ne1}}
   \frac{\overline{c_s}\,\zeta(s)}{s}\bigl(1-k^{1-s}\bigr).
\tag{4.4}
\]
Put
\[
A_s:=\frac{\overline{c_s}\,\zeta(s)}{s}\quad(s\ne1),\qquad
B:=\sum_{\substack{s\in F\\s\ne1}}A_s.
\]
Choose an integer \(K\ge2\) such that the numbers \(q_s:=K^{1-s}\) for \(s\in F\setminus\{1\}\) are pairwise distinct and different from \(1\).  Such a \(K\) exists: for a fixed \(d\in\mathbb C\setminus\{0\}\), the equation \(K^d=1\) forces \(\Re d=0\) and \(\log K\in \frac{2\pi}{|\Im d|}\mathbb Z\), a discrete exceptional set; there are only finitely many differences \(d=s-s'\) and \(d=s-1\), and their finite union cannot contain all integers \(K\ge2\).

Restrict (4.4) to the integers \(k=K^m\), \(m=1,2,\dots\).  Then
\[
0=\overline{c_1}\,m\log K+B-\sum_{\substack{s\in F\\s\ne1}}
   A_s\,q_s^{\,m}.
\tag{4.5}
\]
The numbers \(q_s\) are distinct, non-zero, and \(q_s\ne1\) by the choice of \(K\).  Applying Lemma 4.1 to (4.5) with polynomial \(P(m)=B+(\overline{c_1}\log K)m\) yields
\[
c_1=0,\qquad B=0,\qquad A_s=0\quad\text{for every }s\in F,\ s\ne1.
\tag{4.6}
\]
Since \(s\ne0\), \(A_s=0\) means
\[
c_s=0\quad\text{or}\quad \zeta(s)=0.
\tag{4.7}
\]
In particular, \(1\notin F\) effectively (\(c_1=0\)).

Now suppose additionally that \(g\in H^{2,1/2}\).  By (4.7), every active coefficient \(s\) with \(c_s\ne0\) is a zero of \(\zeta\).  The Euler product excludes zeros with \(\Re s>1\); hence all active \(s\) satisfy \(\frac12<\Re s\le1\).  If at least one active coefficient remains, let
\[
\beta:=\min\{\Re s:\ s\in F,\ c_s\ne0,\ s\ne1\}.
\]
Then \(\beta\le1\).  Theorem 2.1(1) gives
\[
g\in H^{2,\alpha}\quad\text{only if}\quad
\alpha<\beta-\frac12\le\frac12.
\]
Thus \(g\notin H^{2,\alpha}\) for \(\alpha=\frac12\), contradicting \(g\in H^{2,1/2}\).  Therefore no active coefficient remains, i.e. \(g=0\).

This proves (2.4).  The statement about finite combinations supported at zeros is immediate from the same argument. \(\square\)

---

## 5. Verification

The deterministic script `verify.py` performs high-precision and double-precision numerical checks of every quantitative formula in Theorems 2.1–2.2.  Its output is saved in `verify_output.txt` and ends with `ALL CHECKS PASSED`.

The script checks:

1. the coefficient expansion (3.4) and the explicit error bound (3.3) for several complex \(s\) and \(n\);
2. the archived reproducing identity (1.4) against direct coefficient summation for \(k=2,3,5\) at a generic \(s\) with \(\Re s>\frac32\), where the series converges rapidly;
3. the exact logarithmic coefficient in (2.3) for several finite combinations, including:
   - distinct real parts (only the minimal-real-part group contributes),
   - equal real parts with distinct imaginary parts (their squared moduli add),
   - a summand with \(\Re s>1\) that must not affect the minimal threshold,
   - a multiple of the pole kernel \(\kappa_1\);
4. convergence of the \(H^{2,\alpha}\) partial sums below the threshold and divergence at/above it;
5. the bound (3.15) for the oscillatory harmonic sums \(\sum_{n\le N}n^{-1+i\delta}\);
6. the exact vanishing of the \(n\ge1\) coefficients of \(\kappa_1\) and the constant-kernel identity.

Numerical checks are corroborative only and are not used as proofs.

---

## 6. Scope, limitations, and relation to archived work

* **Relation to `smy578f5e/m7`.**  That report proved (K3) for a single kernel \(\kappa_s\) and left the critical endpoint \(N^\perp\cap H^{2,1/2}\) open.  The new content here is Theorem 2.1 for arbitrary finite linear combinations (identifying the **minimum** real part as the threshold and summing the exact critical logarithmic constants) and Theorem 2.2 showing that the entire algebraic span of all zeta kernels has trivial intersection with \(N^\perp\cap H^{2,1/2}\).
* **Relation to archived Part VIII (`smy3fiw8o/m6`).**  Part VIII proved unconditionally \(N^\perp\cap H^{2,\alpha}=\{0\}\) for every \(\alpha>\frac12\).  That result is not re-proved or needed in the arguments above; it explains why the endpoint \(\alpha=\frac12\) is the sole remaining Hadamard–Sobolev slice.
* **What is not claimed.**
  - The general intersection \(N^\perp\cap H^{2,1/2}\) is **not** decided.  Theorem 2.2 only excludes elements lying in the algebraic span of the zeta kernels.
  - No statement is made about infinite convergent series of kernels \(\sum_j c_j\kappa_{s_j}\).  Infinite combinations can exhibit cancellation not present in the finite case and are not covered by Theorem 2.1.
  - We do not claim that the kernels generate, span densely, or exhaust \(N^\perp\); nor that every nonzero obstruction has a kernel representation.
  - RH is neither assumed nor proved.  If RH holds, \(N^\perp=\{0\}\), and Theorem 2.2 is trivially true; if RH fails, the theorem restricts only the finite-kernel part of \(N^\perp\).
  - No literature-priority claim is made.  The single-kernel identity and Sobolev order are taken from the archived report and its cited sources; the finite-combination endpoint theorem and its annihilator corollary are proved here from elementary estimates and a confluent Vandermonde argument.
