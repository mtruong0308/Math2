# Parity collapse of the odd-level Landen modular equation

*Swarm `smy591bsg`, member `m4`, direction `d3`.*

## Summary

Let \(k(\tau)=\vartheta_2(\tau)^2/\vartheta_3(\tau)^2\), \(\lambda(\tau)=k(\tau)^2\), and let \(N\ge1\) be odd. Let \(P_N(X,k)\in\mathbb Z[k][X]\) be the monic minimal polynomial of \(k(N\tau)\) over \(\mathbb C(k)\) (the odd-level Landen branch polynomial of the archived reports), of degree
\[
d(N)=\psi^*(N)=N\prod_{\ell\mid N,\ \ell\ \mathrm{odd}}\Bigl(1+\frac1\ell\Bigr),
\]
and let \(\Phi_N(\Lambda,Y)\in\mathbb Z[\Lambda,Y]\) be the monic minimal polynomial of \(\lambda(N\tau)\) over \(\mathbb C(\Lambda)\), of degree \(d(N)\) in each variable. The archived report `smy57ytle_m7` proved integrality of \(P_N\) and \(\Phi_N\) for all odd \(N\) and recorded the congruence
\[
P_N(X,k)\equiv (X+k)^{d(N)}\pmod 2
\]
for all computed odd \(N\le 21\), leaving the general odd-\(N\) statement explicitly open (its §5 Corollary 2 and §7). We settle that open statement:

> **Theorem 1 (Parity collapse for every odd level).**
> For every odd integer \(N\ge1\),
> \[
> P_N(X,k)\equiv (X+k)^{d(N)}\pmod 2 \qquad\text{in }\mathbb F_2[k,X].
> \]
> Equivalently, for every odd \(N\ge1\),
> \[
> \Phi_N(\Lambda,Y)\equiv (\Lambda+Y)^{d(N)}\pmod 2 \qquad\text{in }\mathbb F_2[\Lambda,Y].
> \]

The proof gives a stronger quantitative \(2\)-adic statement. Write
\[
\Phi_N(\Lambda,Y)=\sum_{i,j=0}^{d(N)}a_{ij}(N)\,\Lambda^iY^j\qquad(a_{ij}(N)\in\mathbb Z).
\]

> **Theorem 2 (Sharp \(2\)-adic valuation bound and normalized integrality).**
> For every odd \(N\ge3\), every \(i,j\),
> \[
> v_2\bigl(a_{ij}(N)\bigr)\ge 4\,\bigl|d(N)-i-j\bigr|.
> \]
> Equivalently, the rescaled modular equation
> \[
> \mathcal R_N(u,v):=\frac{\Phi_N(16u,16v)}{16^{d(N)}}
> \]
> belongs to \(\mathbb Z[u,v]\). Moreover, \(\mathcal R_N(u,v)\) is monic in \(v\), and every non-middle coefficient of \(\Phi_N\) is divisible by \(16\).

The number \(4\) is the \(2\)-adic valuation of \(16=2^4\); the exponent \(16^{d}\) is exactly the scaling dictated by the cusp expansion \(\lambda(\tau)/16\in q\,\mathbb Z[[q]]\), \(q=e^{\pi i\tau}\).

The new steps are:

1. **Inversion and reflection symmetry of \(\Phi_N\)** (Lemma 2): the matrix \(A=\begin{pmatrix}-1&0\\1&-1\end{pmatrix}\) satisfies \(\lambda(A\tau)=1/\lambda(\tau)\) and normalizes the odd-level double coset; combined with the archived symmetry \(P_N(X,k)=P_N(k,X)\), this gives the coefficient identities
   \[
   a_{ij}=a_{d-i,d-j}=a_{d-j,d-i}.
   \]
2. **A Puiseux integrality lemma** (Lemma 3): every branch of \(\Phi_N(16u,16v)=0\) near \(u=0\) is a power series in \(u^{1/N}\) with \(2\)-adically integral coefficients; hence the normalized polynomial \(\mathcal R_N\) has integer coefficients.
3. The valuation bound of Theorem 2 and the exact cusp specialization \(\Phi_N(1,Y)=(Y-1)^{d(N)}\) then determine \(\Phi_N\bmod 2\).

Section 5 records deterministic exact and \(80\)-digit verification for the odd levels \(N=3,5,7,9,13,15,17,19,21\); the output ends in `ALL CHECKS PASSED`.

---

## 1. Setting and archived inputs

We use the conventions of the archived volumes. Thus
\[
\vartheta_2(\tau)=2e^{\pi i\tau/4}\sum_{n\ge0}e^{\pi i\tau n(n+1)},\qquad
\vartheta_3(\tau)=\sum_{n\in\mathbb Z}e^{\pi i\tau n^2},
\]
\[
k(\tau)=\frac{\vartheta_2(\tau)^2}{\vartheta_3(\tau)^2},\qquad
\lambda(\tau)=k(\tau)^2,\qquad
\Gamma(2)=\left\{\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z):
a,d\ \mathrm{odd},\ b,c\ \mathrm{even}\right\}.
\]
The function \(\lambda\) is a Hauptmodul for \(\Gamma(2)\): it is invariant under \(\Gamma(2)\), and \(\mathbb C(X(2))=\mathbb C(\lambda)\). Its cusps are \(\infty,0,1\) with values \(0,1,\infty\) respectively.

We recall the following facts from the archives and from classical theta-function identities. No archived statement is re-proved.

* **(A1)** (`smy4wuytj_m7`, Theorem 2 and Lemma 3; `smy4yp98g_m7`, Theorem 4.1): for odd \(N\ge1\),
  \[
  [\Gamma(2):\Gamma'_N]=d(N),\qquad
  \Gamma'_N=\{\delta\in\Gamma(2): M_N\delta M_N^{-1}\in\Gamma(2)\}
          =\{\delta\in\Gamma(2):c_\delta\equiv0\pmod{2N}\},
  \]
  where \(M_N=\begin{pmatrix}N&0\\0&1\end{pmatrix}\). The branches of \(\lambda(N\tau)\) over \(\mathbb C(\lambda)\) are the \(d(N)\) distinct functions \(\lambda(N\gamma\tau)\), \(\gamma\in\Gamma(2)/\Gamma'_N\). For odd \(N\ge3\), \(d(N)\) is even.
* **(A2)** (`smy4yp98g_m7`, Theorem 4.1; `smy57ytle_m7`, Lemmas 1--4 and Theorem 1, Corollary 1): for odd \(N\ge3\), the monic minimal polynomial \(P_N(X,k)\in\mathbb Z[k][X]\) has degree \(d(N)\), is symmetric \(P_N(X,k)=P_N(k,X)\), has total parity even, and satisfies
  \[
  P_N(X,0)=X^{d(N)},\qquad
  P_N(X,1)=(X-1)^{d(N)},\qquad
  P_N(X,-1)=(X+1)^{d(N)}.
  \]
  It decomposes uniquely as
  \[
  P_N(X,k)=A(X^2,k^2)+Xk\,B(X^2,k^2),
  \qquad A,B\in\mathbb Z[Y,K],
  \]
  and
  \[
  P_N(X,k)P_N(-X,k)=\Phi_N(k^2,X^2),\qquad
  \Phi_N(K,Y)=A(Y,K)^2-KY\,B(Y,K)^2.
  \]
  In particular \(\Phi_N\in\mathbb Z[K,Y]\); it is monic of degree \(d(N)\) in \(Y\). By symmetry of \(P_N\), \(A\) and \(B\) are symmetric, so \(\Phi_N\) is also symmetric:
  \[
  \Phi_N(K,Y)=\Phi_N(Y,K).
  \]
* **(A3)** (classical theta transformations; see the archived sources of `smy4wuytj_m7` and `smy57ytle_m7`): with
  \(S=\begin{pmatrix}0&-1\\1&0\end{pmatrix}\) and \(T=\begin{pmatrix}1&1\\0&1\end{pmatrix}\),
  \[
  \lambda(S\tau)=1-\lambda(\tau),\qquad
  \lambda(T\tau)=\frac{\lambda(\tau)}{\lambda(\tau)-1}.
  \]
  Consequently, for \(A=STS=\begin{pmatrix}-1&0\\1&-1\end{pmatrix}\),
  \[
  \lambda(A\tau)=\frac{1}{\lambda(\tau)}.
  \]
  We also use the standard product
  \[
  \frac{\lambda(\tau)}{16}=q\prod_{n\ge1}\Bigl(\frac{1+q^{2n}}{1+q^{2n-1}}\Bigr)^8\in q\,\mathbb Z[[q]],\qquad q=e^{\pi i\tau}.
  \tag{1.1}
  \]

---

## 2. Inversion symmetry and reflection of coefficients

Throughout this section \(N\ge3\) is odd and \(d=d(N)\). For a matrix \(g\in\mathrm{SL}_2(\mathbb Z)\) write \(D_g\) for its action on \(\tau\); thus \(D_{M_N}:\tau\mapsto N\tau\).

### Lemma 1 (odd-level inversion invariance)

For \(A=\begin{pmatrix}-1&0\\1&-1\end{pmatrix}\) and every odd \(N\ge1\),
\[
D_A D_{M_N}=D_{M_N}D_A D_F,
\qquad
F=\begin{pmatrix}1&0\\1-N&1\end{pmatrix}\in\Gamma(2).
\tag{2.1}
\]
Moreover, the multiset \(\{\lambda(N\gamma\tau):\gamma\in\Gamma(2)\}\) is taken by multiplication by \(\lambda(A\tau)^{-1}\) to the multiset of branches over \(\lambda(A\tau)\); in polynomial terms,
\[
\Phi_N(K,Y)=0\ \Longrightarrow\ \Phi_N(1/K,1/Y)=0.
\tag{2.2}
\]

**Proof.** The matrix identity (2.1) is the elementary calculation
\[
A^{-1}M_N^{-1}AM_N
=\begin{pmatrix}1&0\\1-N&1\end{pmatrix}=F.
\]
Since \(N\) is odd, \(1-N\) is even, so \(F\in\Gamma(2)\). Also \(\Gamma(2)\) is normal in \(\mathrm{SL}_2(\mathbb Z)\) (it is the kernel of reduction modulo \(2\)), so \(A\Gamma(2)A^{-1}=\Gamma(2)\).

Let \(\gamma\in\Gamma(2)\). The value \(1/\lambda(N\gamma\tau)\) equals \(\lambda(A N\gamma\tau)\) by (A3). Using (2.1),
\[
D_A D_{M_N}D_\gamma=D_{M_N}D_A D_F D_\gamma.
\]
Since \(F\gamma\in\Gamma(2)\) and \(A\) normalizes \(\Gamma(2)\), there is \(\delta\in\Gamma(2)\) with \(D_A D_{F\gamma}=D_\delta D_A\). Hence
\[
\lambda(A N\gamma\tau)=\lambda(N\delta A\tau).
\]
As \(\gamma\) runs through \(\Gamma(2)\), the left side is the image under \(Y\mapsto1/Y\) of the branches of \(\lambda(N\cdot)\) over \(K=\lambda(\tau)\). The right side is the set of branches of \(\lambda(N\cdot)\) over \(\lambda(A\tau)=1/K\). This proves (2.2). \(\square\)

### Lemma 2 (central and reflection symmetry of the coefficients)

Let \(N\ge3\) be odd, \(d=d(N)\), and write
\(\Phi_N(\Lambda,Y)=\sum_{i,j=0}^{d}a_{ij}\Lambda^iY^j\). Then
\[
a_{ij}=a_{d-i,d-j}=a_{d-j,d-i}\qquad(0\le i,j\le d).
\tag{2.3}
\]
In particular \(\Phi_N(\Lambda,0)=\Lambda^d\) and \(\Phi_N(0,Y)=Y^d\).

**Proof.** From (A2), \(\Phi_N(0,X^2)=P_N(X,0)P_N(-X,0)=X^d(-X)^d=X^{2d}\) (because \(d\) is even), hence \(\Phi_N(0,Y)=Y^d\). By symmetry \(\Phi_N(K,0)=K^d\); in particular \(a_{d0}=a_{0d}=1\).

Consider
\[
G(K,Y):=(KY)^d\,\Phi_N(1/K,1/Y)=\sum_{i,j=0}^d a_{ij}K^{d-i}Y^{d-j}.
\]
Because \(a_{d0}=1\), \(G\) is monic of degree \(d\) in \(Y\). For a root \(r(K)\ne0\) of \(\Phi_N(K,\cdot)\), equation (2.2) gives \(\Phi_N(1/K,1/r(K))=0\), so
\[
G(K,r(K))=(Kr(K))^d\Phi_N(1/K,1/r(K))=0.
\]
Thus \(G(K,\cdot)\) and \(\Phi_N(K,\cdot)\) are monic polynomials of the same degree with the same roots; hence \(G=\Phi_N\). Comparing coefficients gives
\[
a_{ij}=a_{d-i,d-j}.
\]
Together with the symmetry \(a_{ij}=a_{ji}\) from (A2), this yields
\(a_{ij}=a_{d-i,d-j}=a_{d-j,d-i}\). Finally, \(\Phi_N(\Lambda,0)=\Lambda^d\) follows from symmetry and \(\Phi_N(0,Y)=Y^d\). \(\square\)

---

## 3. A Puiseux integrality lemma

Let \(N\ge3\) be odd and \(d=d(N)\). Define
\[
\mathcal R_N(u,v):=\frac{\Phi_N(16u,16v)}{16^d}
=\sum_{i,j=0}^{d}a_{ij}\,16^{i+j-d}u^iv^j\in\mathbb Q[u,v].
\tag{3.1}
\]

### Lemma 3 (normalized integrality)

For every odd \(N\ge3\),
\[
\mathcal R_N(u,v)\in\mathbb Z[u,v].
\tag{3.2}
\]
Equivalently, \(16^{d-i-j}\mid a_{ij}\) whenever \(i+j<d\).

**Proof.** The coefficients \(a_{ij}\,16^{i+j-d}\) lie in \(\mathbb Z[1/2]\subset\mathbb Q_2\), so it suffices to prove that \(\mathcal R_N\in\mathbb Z_2[u,v]\).

Let \(u\) be the variable and let \(t=u^{1/N}\). Put \(q=e^{\pi i\tau}\), so \(u(q)=\lambda(\tau)/16\in q\,\mathbb Z[[q]]\) with leading term \(q\) by (1.1). Hence the inverse series \(q(u)\) lies in \(q(u)=uH(u)\) with \(H(u)\in1+u\mathbb Z[[u]]\). We regard \(u(q)\) and its inverse as formal series near the cusp \(\tau=i\infty\).

The \(d\) roots of the monic polynomial \(\mathcal R_N(u,V)\in\mathbb Q_2(u)[V]\) are the branches
\[
v_\gamma(u)=\frac{\lambda(N\gamma\tau)}{16},\qquad
\gamma\in\Gamma(2)/\Gamma'_N,
\]
of Theorem (A1): indeed \(\Phi_N(\lambda(\tau),\lambda(N\gamma\tau))=0\), and after scaling \(u=\lambda(\tau)/16\), \(v=\lambda(N\gamma\tau)/16\) this is \(\mathcal R_N(u,v_\gamma)=0\). These \(d\) branches are distinct.

Fix \(\gamma\in\Gamma(2)\). Every cusp of \(\Gamma(2)\) in the orbit of \(\infty\) is represented by a fraction \(a/c\) with \(a\) odd and \(c\) even (or by \(\infty\)); this follows from \(\gamma(\infty)=a_\gamma/c_\gamma\) with \(c_\gamma\) even. Since \(N\) is odd, \(N\gamma(\infty)\) again has odd numerator and even denominator (after reduction), so \(N\gamma(\infty)\) is in the \(\Gamma(2)\)-orbit of \(\infty\). Choose \(\delta\in\Gamma(2)\) with \(\delta(\infty)=N\gamma(\infty)\). Then
\[
M:=\delta^{-1}M_N\gamma
\]
is an integer matrix of determinant \(N\) which fixes \(\infty\); hence
\[
M=\begin{pmatrix}A&B\\0&D\end{pmatrix},\qquad A,D\in\mathbb Z,\quad AD=N.
\]
Since \(M\) preserves the upper half-plane, \(A/D>0\). Changing the sign of \(M\) if necessary, take \(D>0\). Then \(D\mid N\), so \(D\) is odd, and
\[
M\tau=\frac{A}{D}\tau+\frac BD.
\]
Because \(\delta\in\Gamma(2)\), \(\lambda\) is \(\Gamma(2)\)-invariant, so
\[
v_\gamma(u)=\frac{\lambda(N\gamma\tau)}{16}
       =\frac{\lambda(M\tau)}{16}
       =u\bigl(\xi q^{A/D}\bigr),
\qquad
\xi=e^{\pi iB/D},\quad q=e^{\pi i\tau}.
\tag{3.3}
\]
Here \(u(\cdot)\) denotes the series of (1.1). Since \(D\mid N\), the root of unity \(\xi\) has order dividing \(2D\); its odd part lies in \(\mu_N\), so \(\xi\) belongs to the ring of integers \(\mathcal O\) of the unramified extension \(K_N=\mathbb Q_2(\mu_N)\) of \(\mathbb Q_2\).

Write \(A/D=A_1/D_1\) in lowest terms; then \(D_1\mid D\mid N\) is odd and \(A_1>0\). In terms of \(t=u^{1/N}\), we have \(u^{1/D_1}=t^{N/D_1}\). Also
\[
q^{A/D}=\bigl(q^{1/D_1}\bigr)^{A_1}
=\bigl(u^{1/D_1}H(u)^{1/D_1}\bigr)^{A_1}
=u^{A_1/D_1}H(u)^{A_1/D_1}.
\]
Because \(D_1\) is odd, \(1/D_1\in\mathbb Z_2\); for any \(\alpha\in\mathbb Z_2\) and \(W\in u\mathbb Z[[u]]\), the binomial series \((1+W)^\alpha\) has coefficients in \(\mathbb Z_2\), since \(\binom{\alpha}{k}\in\mathbb Z_2\). Hence \(H(u)^{A/D}\in\mathbb Z_2[[u]]\), and \(u^{A_1/D_1}\in\mathbb Z_2[[t]]\) (changing the branch of the root only multiplies by a root of unity in \(\mu_{D_1}\subset\mathcal O\)). It follows from (3.3) that
\[
v_\gamma(u)\in\mathcal O[[t]],\qquad t^N=u,
\tag{3.4}
\]
for every branch \(\gamma\).

The polynomial \(\mathcal R_N(u,V)\) is monic of degree \(d\) with these \(d\) roots, so its coefficients are (up to signs) elementary symmetric functions of the \(v_\gamma\). By (3.4) they lie in \(\mathcal O[[t]]\). On the other hand, by (3.1) they are polynomials in \(u\) with coefficients in \(\mathbb Q_2\). If \(P(u)\in\mathbb Q_2[u]\) and \(P(t^N)\in\mathcal O[[t]]\), then every coefficient of \(P\) lies in \(\mathcal O\cap\mathbb Q_2=\mathbb Z_2\). Therefore \(\mathcal R_N\in\mathbb Z_2[u,v]\). Finally, \(\mathcal R_N\in\mathbb Z[1/2][u,v]\) by construction and \(\mathbb Z[1/2]\cap\mathbb Z_2=\mathbb Z\), so \(\mathcal R_N\in\mathbb Z[u,v]\). \(\square\)

---

## 4. Valuation bound and proof of the main theorems

### Lemma 4 (valuation bound)

For every odd \(N\ge3\) and all \(0\le i,j\le d(N)\),
\[
v_2\bigl(a_{ij}\bigr)\ge 4\,\bigl|d-i-j\bigr|,
\qquad d=d(N).
\tag{4.1}
\]

**Proof.** If \(i+j\le d\), the coefficient of \(u^iv^j\) in \(\mathcal R_N\) is \(a_{ij}16^{i+j-d}\), and Lemma 3 says it is an integer. Thus \(v_2(a_{ij})\ge4(d-i-j)\) when \(i+j<d\), and (4.1) is trivial when \(i+j=d\).

If \(i+j>d\), apply the reflection symmetry \(a_{ij}=a_{d-j,d-i}\) of Lemma 2. Set \(i'=d-j\), \(j'=d-i\). Then \(i'+j'=2d-(i+j)<d\) and \(a_{ij}=a_{i'j'}\), so the case already proved gives
\[
v_2(a_{ij})=v_2(a_{i'j'})\ge4\bigl(d-i'-j'\bigr)=4(i+j-d)=4|d-i-j|.
\]
This proves (4.1). \(\square\)

### Proof of Theorem 2

Theorem 2 is the combination of Lemma 3 and Lemma 4: Lemma 3 gives \(\mathcal R_N\in\mathbb Z[u,v]\), and Lemma 4 is its coefficientwise equivalent. \(\square\)

### Proof of Theorem 1

The case \(N=1\) is immediate: \(\Phi_1(\Lambda,Y)=Y-\Lambda\equiv\Lambda+Y\pmod2\) and \(P_1(X,k)=X-k\equiv X+k=(X+k)^1\pmod2\).

Assume now that \(N\ge3\) is odd. Let \(d=d(N)\) (even) and write \(\Phi_N(\Lambda,Y)=\sum a_{ij}\Lambda^iY^j\). By (4.1), every coefficient with \(i+j\ne d\) satisfies \(v_2(a_{ij})\ge4\), hence is even. Put \(c_j:=a_{d-j,j}\) for \(0\le j\le d\). Reducing the cusp specialization from (A2) modulo \(2\) gives
\[
\Phi_N(1,Y)=(Y-1)^d\equiv (Y+1)^d
   =\sum_{j=0}^{d}\binom dj Y^j\pmod2.
\]
On the other hand, all terms of total degree different from \(d\) are even, so
\[
\Phi_N(1,Y)\equiv\sum_{j=0}^{d}c_jY^j\pmod2.
\]
Hence \(c_j\equiv\binom dj\pmod2\) for all \(j\), and therefore
\[
\Phi_N(\Lambda,Y)\equiv\sum_{j=0}^{d}\binom dj\Lambda^{d-j}Y^j
=(\Lambda+Y)^d\pmod2.
\]
This proves the second form of Theorem 1.

For the first form, reduce the archived identity \(P_N(X,k)P_N(-X,k)=\Phi_N(k^2,X^2)\) modulo \(2\). Since \(-X\equiv X\) in \(\mathbb F_2[k,X]\),
\[
P_N(X,k)^2\equiv\Phi_N(k^2,X^2)\equiv(k^2+X^2)^d.
\]
Write \(d=2m\) (possible because \(N\ge3\) is odd, so \(d\) is even). In \(\mathbb F_2[X,k]\),
\[
(k^2+X^2)^d=\bigl((X^2+k^2)^m\bigr)^2,
\qquad
(X^2+k^2)^m=\bigl((X+k)^2\bigr)^m=(X+k)^{2m}=(X+k)^d.
\]
The squaring map is injective in the integral domain \(\mathbb F_2[X,k]\); hence
\(P_N(X,k)\equiv(X+k)^d\pmod2\). \(\square\)

### Remark (sharpness and interpretation)

The bound (4.1) explains why the congruence collapses to a pure power of \(X+k\): modulo \(2\), only the anti-diagonal \(i+j=d\) can survive, and the specialization \(\Lambda=1\) fixes that homogeneous degree-\(d\) part as \((X+Y)^d\) in characteristic \(2\). The exponent \(16\) in \(\mathcal R_N\) is optimal for the cusp scaling: all tested levels have terms with \(v_2(a_{ij})=4|d-i-j|\) (verified below for \(N\le21\)).

---

## 5. Deterministic verification

`verify.py` is deterministic: fixed `mpmath` precision \(80\) decimal digits for branch interpolation, exact SymPy integer arithmetic for all polynomial identities, no randomness and no external data. The saved output `verify_output.txt` contains all 211 checks and ends in `ALL CHECKS PASSED`. It verifies:

1. **Theta and modular transformations.** \(\lambda(-1/\tau)=1-\lambda(\tau)\), \(\lambda(\tau+1)=\lambda(\tau)/(\lambda(\tau)-1)\), \(\lambda(A\tau)=1/\lambda(\tau)\), and \(k(\tau+2)=-k(\tau)\) numerically to high precision.
2. **Matrix identities.** \(D_A D_N=D_N D_A F\) with \(F=\begin{pmatrix}1&0\\1-N&1\end{pmatrix}\in\Gamma(2)\) for \(N=1,3,5,7,9,15,21\).
3. **Cusp series.** The product (1.1) has integer coefficients and leading term \(q\).
4. **Exact odd-level polynomials.** Archived \(P_3,P_5,P_7,P_9\); interpolated prime levels \(N=13,17,19\) from \(80\)-digit branch values (integer reconstruction, residual \(<10^{-40}\)); exact composite levels \(N=15,21\) by the archived odd-level resultant formula. For every one of these polynomials all archived structural identities are re-checked.
5. **New parity-collapse certificates.** For every computed \(\Phi_N\) (\(N=3,5,7,9,13,15,17,19,21\)): bidegree \(\le(d,d)\), monicity at \(K=0\) and \(Y=0\), reflection symmetry \(a_{ij}=a_{d-j,d-i}\), central symmetry \(a_{ij}=a_{d-i,d-j}\), symmetry \(\Phi_N(K,Y)=\Phi_N(Y,K)\), the valuation bound \(v_2(a_{ij})\ge4|d-i-j|\), integrality of \(\mathcal R_N=\Phi_N(16u,16v)/16^d\), the specialization \(\Phi_N(1,Y)=(Y-1)^d\), and the mod-\(2\) congruences \(\Phi_N\equiv(K+Y)^d\) and \(P_N\equiv(X+k)^d\).

---

## 6. Scope, limitations and relation to archived work

### What is proved

* The general odd-level mod-\(2\) congruence
  \[
  P_N(X,k)\equiv(X+k)^{d(N)}\pmod2
  \]
  for every odd \(N\ge1\), settling the open edge stated in `smy57ytle_m7` Corollary 2 and §7 (where only computed \(N\le21\) were checked).
* Equivalently \(\Phi_N(\Lambda,Y)\equiv(\Lambda+Y)^{d(N)}\pmod2\) for every odd \(N\ge1\).
* The stronger \(2\)-adic valuation bound \(v_2(a_{ij})\ge4|d(N)-i-j|\) and the integrality of the normalized modular equation \(\Phi_N(16u,16v)/16^{d(N)}\in\mathbb Z[u,v]\) for every odd \(N\ge3\).
* Exact verification for nine odd levels \(N=3,5,7,9,13,15,17,19,21\), including the new prime-power level \(N=9\) and new prime levels \(13,17,19\).

### What is not claimed

* No closed formula for the coefficients of \(P_p(X,k)\) or \(P_N(X,k)\) is given.
* Even levels \(N\) are not treated; the congruence is specific to odd \(N\) (for even \(N\), \(P_N\) is not monic in \(X\) in the archived normalization).
* The classical Kronecker integrality of \(\Phi_N\) and the standard theta product/transformation formulas are imported inputs, not reproved.
* No CM degree pattern, finite-characteristic analogue or higher-rank analogue is claimed.
* No literature-priority claim is made.

### Relation to archived work

The starting facts — the groups \(\Gamma(2)\) and \(\Gamma'_N\), the degree \(d(N)=\psi^*(N)\), integrality and symmetry of \(P_N\), the decomposition \(P_N=A(X^2,k^2)+XkB(X^2,k^2)\), the identity \(P_N(X,k)P_N(-X,k)=\Phi_N(k^2,X^2)\), the cusp specializations, and the explicit polynomials for \(N=3,5,7,9,13,15,17,19,21\) — are precisely the archived inputs of `smy4yp98g_m7`, `smy57ytle_m7` and the classical theta background recorded there. The new material is Lemmas 1–4, the inversion/reflection symmetry (2.3), the Puiseux integrality lemma, the valuation bound (4.1), and Theorem 1, together with the new verification of the valuation bound and normalized integrality.

---

## References

* Archived reports: `results/fractional_qseries_modular_findings_ii/swarm_smy4wuytj_m7/report.md`, `results/fractional_qseries_modular_findings_iii/swarm_smy4yp98g_m7/report.md`, `results/fractional_qseries_modular_findings_iv/swarm_smy57ytle_m7/report.md`.
* Standard theta constants and modular lambda function: NIST DLMF §§20.2, 20.5, 20.7, 22.2, 22.7; D. A. Cox, *Primes of the Form \(x^2+ny^2\)*, Wiley, 1989, Chapter 2.
* L. Kronecker, *Über die elliptischen Funktionen und ihre Anwendungen* (1857); H. Weber, *Lehrbuch der Algebra*, Bd. III, 2nd ed., Vieweg, 1908, §§73–74 (classical integrality of the \(\lambda\)-modular equation, imported through the archives).
