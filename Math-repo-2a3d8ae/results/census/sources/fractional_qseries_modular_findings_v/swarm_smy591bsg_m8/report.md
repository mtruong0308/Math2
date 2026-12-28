# Complete solution of the multiplicative-anomaly parity and divisibility questions for fractional GJMS determinants on round spheres

*Member m8, swarm `smy591bsg` (direction `d1`).*

## 0. Summary

Let \(n\ge 2\), \(0<\gamma<n/2\), and let \(P_{2\gamma}\) be the fractional GJMS operator on the unit round sphere \(S^n\), with the spectrum and multiplicity notation of the archived m8 reports. In particular
\[
b:=\frac n2,\qquad a:=\frac{n-1}{2}=b-\frac12,\qquad
d_l=\binom{l+n}{n}-\binom{l+n-2}{n}=Q_n(l+b),
\]
where \(Q_n\in\mathbb Q[x]\) is the multiplicity polynomial of degree \(n-1\), and
\[
D(L):=\sum_{l=0}^{L}d_l,\qquad
\omega_r(z):=[x^r]\,D(x-z),\qquad
\mathcal B_n(s;z):=\sum_{l,m\ge0}d_l\,(z+l+m)^{-s}
=\sum_{r=0}^{n}\omega_r(z)\,\zeta_H(s-r,z).
\]
The archived report `smy57ytle_m8` (Theorem 4.1 and Corollary 5.1) proved that for every \(n\ge2\) and every \(0<\gamma<n/2\),
\[
\log\det\nolimits_{\zeta}P_{2\gamma}
=\mathcal B_n'(0;b+\gamma)-\mathcal B_n'(0;b-\gamma)+a_n(\gamma),
\tag{0.1}
\]
where \(a_n\in\mathbb Q[\gamma]\) is an odd polynomial of degree at most \(n+1\); that report gave an explicit finite formula for \(a_n\), computed \(a_n\) for \(n\le 11\), verified the even-\(n\) divisibility \(4\gamma^2-1\mid a_n\) for \(n\le10\), and left both the general odd-\(n\) vanishing \(a_n\equiv0\) and the general divisibility as open questions.

**The present report settles both questions completely.**

1. **Odd-dimensional vanishing (Theorem 4.2).** For every odd \(n\ge3\),
   \[
   \boxed{\;a_n(\gamma)\equiv0\quad\text{in }\mathbb Q[\gamma]\;}
   \]
   and hence, for all \(0<\gamma<n/2\),
   \[
   \log\det\nolimits_\zeta P_{2\gamma}
   =\mathcal B_n'(0;\tfrac n2+\gamma)-\mathcal B_n'(0;\tfrac n2-\gamma).
   \]
2. **Vanishing at order one and divisibility (Theorem 4.3).** For every \(n\ge2\),
   \[
   a_n\!\left(\frac12\right)=0.
   \]
   By the archived oddness of \(a_n\), also \(a_n(-\tfrac12)=0\). Hence for every \(n\ge2\) there is an odd polynomial \(b_n\in\mathbb Q[\gamma]\) with \(\deg b_n\le n-1\) such that
   \[
   \boxed{\;a_n(\gamma)=(4\gamma^2-1)\,b_n(\gamma)\;}
   \]
   in \(\mathbb Q[\gamma]\). For odd \(n\) one has \(b_n\equiv0\); for even \(n\) the factor is nontrivial (e.g. \(b_2=\gamma/6\)).
3. **Finite-product anomaly formula (Proposition 3.2 and Lemmas 3.3–3.4).** For every integer \(m\ge1\) with \(m<n\),
   \[
   a_n\!\left(\frac m2\right)=\mathcal L_m[Q_n],
   \]
   where the functional \(\mathcal L_m\) has the two explicit representations
   \[
   \mathcal L_m[F]
   =\frac1{2m}\sum_{i,j=0}^{m-1}\Bigl[\mathcal Q_F(x_i,x_i)-\mathcal Q_F(x_i,x_j)\Bigr],
   \qquad x_i:=\frac m2-i,
   \]
   \[
   \mathcal Q_F(x,y):=\int_0^x\!\!\int_0^y\frac{F(s)-F(t)}{s-t}\,ds\,dt,
   \]
   and
   \[
   \mathcal L_m[F]=\frac12\sum_{r=2}^{n}F_{r-1}\,W_r(m),\qquad
   W_r(m):=\sum_{j=0}^{m-1}f_{r,j}-\frac1m f_r,
   \]
   with \(F(x)=\sum F_px^p\), \(c_{r,j}=(-1)^{r+1}(j-\tfrac m2)^r/r\), \(c_r=\sum_jc_{r,j}\), \(f_{r,j}=\sum_{k=1}^{r-1}c_{k,j}c_{r-k,j}\), \(f_r=\sum_{k=1}^{r-1}c_kc_{r-k}\).
   The key **annihilation lemma (Lemma 3.4)** says that if \(F(1-x)=F(x)\), then \(\mathcal L_m[F]=0\) for all \(m\ge1\). The odd-\(n\) vanishing then follows from the archived reflection symmetry \(Q_n(1-x)=(-1)^{n-1}Q_n(x)\) and a polynomial root count.
4. **Explicit consequences.** For \(n=2,4,6\):
   \[
   b_2=\frac{\gamma}{6},\qquad
   b_4=\frac{\gamma(28\gamma^2-33)}{2160},\qquad
   b_6=\frac{\gamma(174\gamma^4-1017\gamma^2+955)}{453600}.
   \]
   For every even \(n\le16\), exact rational computation from archived formula (4.14) shows that the zero at \(\gamma=\tfrac12\) is simple.

No literature-priority claim is made. The scope is the round sphere only; see §5.

---

## 1. Imported facts and notation

We import the following facts from the accepted archived reports and do not re-prove them.

* **(I1) Spectrum.** `smy4v4gqj_m8`, `smy4wuytj_m8`: for \(0<\gamma<n/2\), \(P_{2\gamma}\) acts on spherical harmonics of degree \(l\) by
  \[
  \lambda_{\gamma,l}=\frac{\Gamma(l+b+\gamma)}{\Gamma(l+b-\gamma)},
  \qquad b=\frac n2,
  \]
  with multiplicity \(d_l=\binom{l+n}{n}-\binom{l+n-2}{n}=Q_n(l+b)\), where \(Q_n\in\mathbb Q[x]\) has degree \(n-1\) and \(Q_n(b)=1\), and explicitly
  \[
  Q_n(x)=\frac{2x-1}{(n-1)!}\prod_{j=1}^{n-2}\Bigl(x-\frac n2+j\Bigr).
  \tag{1.1}
  \]
* **(I2) Barnes zeta representation.** `smy4wuytj_m8` §9, `smy57ytle_m8` §1.3:
  \[
  \mathcal B_n'(0;z)=\sum_{r=0}^{n}\omega_r(z)\,\zeta_H'(-r,z).
  \tag{1.2}
  \]
  We recall its short proof in Lemma 2.2 below.
* **(I3) Archived anomaly theorem.** `smy57ytle_m8` Theorem 4.1: (0.1) holds for every \(n\ge2\) and every \(0<\gamma<n/2\). `smy57ytle_m8` Corollary 5.1: \(a_n(\gamma)\) is an odd polynomial in \(\gamma\) with rational coefficients and \(\deg a_n\le n+1\).
* **(I4) Archived order-one determinants.** `smy4v4gqj_m8`: at \(\gamma=\tfrac12\), \(\lambda_{1/2,l}=l+a\) and \(\zeta_{n,1/2}(s)=\sum_{l\ge0}d_l(l+a)^{-s}\) is a finite Hurwitz combination. This is only used as a consistency check here.

### Standard identities

We use
\[
\zeta_H'(0,z)=\log\Gamma(z)-\tfrac12\log(2\pi),\qquad
\zeta_H(s,z+1)=\zeta_H(s,z)-z^{-s},
\tag{1.3}
\]
\[
\zeta_H'(s,z+1)=\zeta_H'(s,z)+z^{-s}\log z,
\qquad\text{so at }s=-r:\quad
\zeta_H'(-r,z+1)=\zeta_H'(-r,z)+z^r\log z
\tag{1.4}
\]
for integers \(r\ge0\), and \(\zeta_H(-m,z)=-B_{m+1}(z)/(m+1)\).

---

## 2. Preparatory lemmas

### Lemma 2.1 (product formula for \(D\))

For every integer \(n\ge2\) and every \(L\ge0\),
\[
D(L)=\sum_{l=0}^{L}d_l=\frac{2L+n}{n!}\prod_{j=1}^{n-1}(L+j).
\tag{2.1}
\]
The right side is a polynomial of degree \(n\) in \(L\), and as a polynomial identity
\[
D(u)-D(u-1)=Q_n(u+b),\qquad D(-1)=0.
\tag{2.2}
\]

**Proof.** For \(L\ge0\), the hockey-stick identity gives
\[
\sum_{l=0}^{L}\binom{l+n}{n}=\binom{L+n+1}{n+1},\qquad
\sum_{l=0}^{L}\binom{l+n-2}{n}=\binom{L+n-1}{n+1}
\]
(the second sum is empty for \(L\le1\)). Hence
\[
D(L)=\binom{L+n+1}{n+1}-\binom{L+n-1}{n+1}
=\frac{(L+n-1)!}{(n+1)!\,L!}\bigl[(L+n)(L+n+1)-L(L-1)\bigr]
=\frac{(2L+n)(L+n-1)!}{n!\,L!},
\]
which is (2.1). Both sides of \(D(u)-D(u-1)=Q_n(u+b)\) are polynomials of degree \(n-1\) and agree for all integers \(u=L\ge1\); hence they agree identically. Finally \(D(-1)=0\) because the factor \(j=1\) of (2.1) vanishes at \(L=-1\). \(\square\)

### Lemma 2.2 (Barnes–Hurwitz representation)

With \(\omega_r(z)=[x^r]D(x-z)=D^{(r)}(-z)/r!\),
\[
\mathcal B_n'(0;z)=\sum_{r=0}^{n}\omega_r(z)\,\zeta_H'(-r,z).
\tag{2.3}
\]

**Proof.** For \(\Re s>n+1\), grouping \(l+m=M\),
\[
\mathcal B_n(s;z)=\sum_{M\ge0}D(M)(z+M)^{-s}
=\sum_{r=0}^{n}\omega_r(z)\,\zeta_H(s-r,z),
\]
because \(D(M)=D((z+M)-z)=\sum_r\omega_r(z)(z+M)^r\). The right side is meromorphic and gives the continuation; the Hurwitz factors are regular at \(s=0\) (their only pole is at \(s=r+1\ge1\)), so termwise differentiation at \(s=0\) gives (2.3). \(\square\)

### Lemma 2.3 (single-step telescoping identity)

Fix \(n\ge2\), \(c>0\), and expand
\[
d_l=Q_n(l+b)=\sum_{r=0}^{n-1}A_r(c)\,(l+c)^r,\qquad A_r(c)=[y^r]Q_n(y+b-c).
\tag{2.4}
\]
Define the single-factor order-one quantity
\[
L(c):=-\sum_{r=0}^{n-1}A_r(c)\,\zeta_H'(-r,c).
\tag{2.5}
\]
Then
\[
\mathcal B_n'(0;c+1)-\mathcal B_n'(0;c)=L(c).
\tag{2.6}
\]

**Proof.** By (1.2) and (1.4),
\[
\begin{aligned}
\mathcal B_n'(0;c+1)-\mathcal B_n'(0;c)
&=\sum_{r=0}^{n}\omega_r(c+1)\zeta_H'(-r,c+1)-\sum_{r=0}^{n}\omega_r(c)\zeta_H'(-r,c)\\
&=\sum_{r=0}^{n}\bigl[\omega_r(c+1)-\omega_r(c)\bigr]\zeta_H'(-r,c)
  +\log c\sum_{r=0}^{n}\omega_r(c+1)c^r.
\end{aligned}
\]
The last sum equals \(D(c-(c+1))=D(-1)=0\) by (2.2). Moreover
\[
\omega_r(c+1)-\omega_r(c)=[x^r]\bigl(D(x-c-1)-D(x-c)\bigr)
=-[x^r]\bigl(D(u)-D(u-1)\bigr)_{u=x-c}
=-[x^r]Q_n(x-c+b)=-A_r(c)
\]
by (2.2) and (2.4). Hence (2.6). \(\square\)

### Corollary 2.4 (half-integer Barnes difference equals the naive factor sum)

Let \(m\ge1\) be an integer with \(m<n\), put \(\gamma=m/2\) and
\[
c_j:=b-\frac m2+j,\qquad j=0,\dots,m-1.
\tag{2.7}
\]
Then
\[
\mathcal B_n'\!\left(0;b+\frac m2\right)-\mathcal B_n'\!\left(0;b-\frac m2\right)
=\sum_{j=0}^{m-1}L(c_j).
\tag{2.8}
\]
At \(m=1\) this reads \(\mathcal B_n'(0;a+1)-\mathcal B_n'(0;a)=L(a)=-\sum_r A_r(a)\zeta_H'(-r,a)\).

**Proof.** Telescoping (2.6) over \(c=c_0,c_0+1,\dots,c_0+m-1\) and using \(c_0=b-m/2\), \(c_0+m=b+m/2\). \(\square\)

---

## 3. Finite-product anomaly formula

Throughout this section \(n\ge2\), \(m\) is a positive integer with \(m<n\), \(\gamma=m/2\), \(b=n/2\), and
\[
P(x):=\prod_{j=0}^{m-1}\Bigl(x+j-\frac m2\Bigr),\qquad
\delta_j:=j-\frac m2,\qquad
P(l+b)=\prod_{j=0}^{m-1}(l+c_j)=\lambda_{m/2,l}.
\tag{3.1}
\]
The last equality follows from \(\Gamma(z+m/2)/\Gamma(z-m/2)=\prod_{j=0}^{m-1}(z-m/2+j)\) at \(z=l+b\).

### Lemma 3.1 (general zeta-derivative formula)

Let \(h(x)=\alpha\log x+\sum_{r\ge1}c_rx^{-r}\) as an asymptotic expansion as \(x\to+\infty\), with \(\alpha>0\) and \(R_M(x):=h(x)-\alpha\log x-\sum_{r=1}^M c_rx^{-r}=O(x^{-M-1})\) for every \(M\). Let \(Q(x)=\sum_{j=0}^{n-1}q_jx^j\) and \(\zeta_h(s):=\sum_{l\ge0}Q(l+b)e^{-s h(l+b)}\) (for \(\Re s\) large). For every integer \(M\ge n+2\),
\[
\zeta_h'(0)
=\alpha\sum_{j=0}^{n-1}q_j\,\zeta_H'(-j,b)
-\sum_{r=1}^{M}c_r\operatorname{Reg}H_r
+\sum_{r=2}^{n}\frac{f_r\,q_{r-1}}{2\alpha}
-\sum_{l=0}^{\infty}Q(l+b)\,R_M(l+b),
\tag{3.2}
\]
where \(f_r=\sum_{k=1}^{r-1}c_kc_{r-k}\) and
\[
\operatorname{Reg}H_r=
\begin{cases}
-q_{r-1}\psi(b)+\displaystyle\sum_{\substack{0\le j\le n-1\\ j\ne r-1}}q_j\,\zeta_H(r-j,b),&1\le r\le n,\\[2ex]
\displaystyle\sum_{j=0}^{n-1}q_j\,\zeta_H(r-j,b),&r\ge n+1.
\end{cases}
\tag{3.3}
\]

**Proof.** This is the archived Euler–Maclaurin computation of `smy57ytle_m8` Theorem 5.1 with \(2\gamma\) renamed \(\alpha\) and \(h\) general; the derivation uses only the expansion of \(h\) at infinity. We recall the steps. Put \(r_M(x)=\sum_{k=1}^Mc_kx^{-k}\) and \(e^{-s r_M(y)}=\sum_{r\ge0}d_r(s)y^r\), so \(d_r(s)=-s c_r+\frac{s^2}{2}f_r+O(s^3)\). For \(\Re s\) large,
\[
\zeta_h(s)=\sum_{r\ge0}d_r(s)\sum_{j=0}^{n-1}q_j\,\zeta_H(\alpha s+r-j,b)+E_M(s),
\]
where
\[
E_M(s)=-\sum_{l\ge0}Q(l+b)(l+b)^{-\alpha s}e^{-s r_M(l+b)}
\bigl(1-e^{-sR_M(l+b)}\bigr)
\]
is holomorphic near \(s=0\) (because \(R_M(x)=O(x^{-M-1})\) and \(M\ge n+2\)) and satisfies \(E_M(0)=0\), \(E_M'(0)=-\sum_lQ(l+b)R_M(l+b)\). The sum over \(r\) converges locally uniformly near \(s=0\) (the archived argument uses the super-exponential decay of the Taylor coefficients \(d_r(s)\) of the entire function \(e^{-s r_M}\)). Differentiating at \(s=0\):
* \(r=0\): \(d_0=1\) gives \(\alpha\sum_jq_j\zeta_H'(-j,b)\).
* \(1\le r\le n\): the Hurwitz term has a simple pole \(q_{r-1}/(\alpha s)\) at \(s=0\) with finite part \(\operatorname{Reg}H_r\), while \(d_r(s)=-sc_r+\frac{s^2}{2}f_r+O(s^3)\); the derivative of the product at \(0\) is \(-c_r\operatorname{Reg}H_r+\frac{f_rq_{r-1}}{2\alpha}\).
* \(r\ge n+1\): the Hurwitz term is regular at \(0\) and \(d_r(0)=0\).
* the remainder contributes \(E_M'(0)\).

This gives (3.2)–(3.3). \(\square\)

### Proposition 3.2 (finite-product anomaly)

Let \(m<n\) be positive integers, \(\gamma=m/2\), and let \(c_j,\delta_j\) be as in (2.7). Write
\[
c_{r,j}:=\frac{(-1)^{r+1}}{r}\delta_j^r,\qquad
c_r:=\sum_{j=0}^{m-1}c_{r,j},
\tag{3.4}
\]
\[
f_{r,j}:=\sum_{k=1}^{r-1}c_{k,j}c_{r-k,j},\qquad
f_r:=\sum_{k=1}^{r-1}c_kc_{r-k},\qquad
W_r(m):=\sum_{j=0}^{m-1}f_{r,j}-\frac1m f_r.
\tag{3.5}
\]
Then
\[
\boxed{\;
a_n\!\left(\frac m2\right)=\mathcal L_m[Q_n]
:=\frac12\sum_{r=2}^{n}q_{r-1}\,W_r(m).
\;}
\tag{3.6}
\]
Explicitly,
\[
W_r(m)=(-1)^r\left[
\frac{2H_{r-1}}{r}\,P_r(m)
-\frac1m\sum_{k=1}^{r-1}\frac{P_k(m)P_{r-k}(m)}{k(r-k)}
\right],
\qquad
P_k(m):=\sum_{j=0}^{m-1}\delta_j^k
=\frac{B_{k+1}(\frac m2)-B_{k+1}(-\frac m2)}{k+1}.
\tag{3.7}
\]

**Proof.** By the archived identity (0.1) at \(\gamma=m/2\),
\[
a_n(m/2)
=-\zeta'_{n,m/2}(0)-\Bigl[\mathcal B_n'(0;b+\tfrac m2)-\mathcal B_n'(0;b-\tfrac m2)\Bigr].
\]
By Corollary 2.4 the bracket equals \(\sum_{j=0}^{m-1}L(c_j)\), which is precisely the "naive factor sum" \(-\zeta_{h_j}'(0)\) summed over \(j\), where \(h_j(x)=\log(x+\delta_j)\): indeed, expanding \(d_l=\sum_rA_r(c_j)(l+c_j)^r\) (with \(c_j=b+\delta_j\)) gives \(\zeta_{h_j}(s)=\sum_rA_r(c_j)\zeta_H(s-r,c_j)\), hence \(-\zeta_{h_j}'(0)=L(c_j)\) by (2.5). Also \(-\zeta'_{n,m/2}(0)=R_m\), the actual determinant for \(h=\log P(x)\). Hence
\[
a_n(m/2)=R_m-\sum_{j=0}^{m-1}L(c_j)
=-\zeta_h'(0)+\sum_{j=0}^{m-1}\zeta_{h_j}'(0).
\tag{3.8}
\]
Apply Lemma 3.1 to \(h=\log P\) (with \(\alpha=m\), \(P(x)=x^m+\dots\), \(\log P=m\log x+\sum_{r\ge1}c_rx^{-r}\), where \(c_r=\sum_jc_{r,j}\)) and to each \(h_j=\log(x+\delta_j)\) (with \(\alpha=1\), coefficients \(c_{r,j}\)). The terms \(\alpha\sum_jq_j\zeta_H'(-j,b)\) and \(-\sum_{r\le M}c_r\operatorname{Reg}H_r\) cancel because \(\alpha=m=\sum_j1\) and \(c_r=\sum_jc_{r,j}\). The remainder terms cancel exactly because
\[
R_M(x)=\log P(x)-m\log x-\sum_{r=1}^M c_rx^{-r}
=\sum_{j=0}^{m-1}\Bigl[\log(x+\delta_j)-\log x-\sum_{r=1}^M c_{r,j}x^{-r}\Bigr]
=\sum_{j=0}^{m-1}R_{M,j}(x).
\]
Thus
\[
-\zeta_h'(0)+\sum_j\zeta_{h_j}'(0)
=\frac12\sum_{r=2}^{n}q_{r-1}\left[\sum_j f_{r,j}-\frac{f_r}{m}\right],
\]
which is (3.6). Formula (3.7): \(c_{r,j}c_{s,j}=(-1)^{r+s}\delta_j^{r+s}/(rs)\), hence \(\sum_jf_{r,j}=(-1)^rP_r\sum_{k=1}^{r-1}1/[k(r-k)]=(-1)^rP_r\cdot2H_{r-1}/r\), and \(f_r=(-1)^r\sum_kP_kP_{r-k}/[k(r-k)]\). Finally the Bernoulli expression for \(P_k(m)\) is the classical power-sum identity: \(y=j-m/2\) runs from \(-m/2\) to \(m/2-1\), and \(\sum_{y=-m/2}^{m/2-1}y^k=[B_{k+1}(m/2)-B_{k+1}(-m/2)]/(k+1)\). \(\square\)

### Lemma 3.3 (double-integral representation of \(\mathcal L_m\))

For a polynomial \(F(x)=\sum_{p=0}^{n-1}F_px^p\), set
\[
\mathcal Q_F(x,y):=\int_0^x\!\!\int_0^y\frac{F(s)-F(t)}{s-t}\,ds\,dt,
\qquad
x_i:=\frac m2-i\quad(0\le i\le m-1).
\tag{3.9}
\]
Then
\[
\frac1{2m}\sum_{i,j=0}^{m-1}\Bigl[\mathcal Q_F(x_i,x_i)-\mathcal Q_F(x_i,x_j)\Bigr]
=\frac12\sum_{r=2}^{n}F_{r-1}(-1)^r
\left[\frac{2H_{r-1}}{r}P_r(m)-\frac1m\sum_{k=1}^{r-1}\frac{P_k(m)P_{r-k}(m)}{k(r-k)}\right].
\tag{3.10}
\]
In particular, for \(F=Q_n\), the right side is \(a_n(m/2)\), and the left side is \(\mathcal L_m[Q_n]\).

**Proof.** Since \((F(s)-F(t))/(s-t)\) is a polynomial, expanding and integrating gives
\[
\mathcal Q_F(x,y)=\sum_{r,p\ge1}\frac{F_{r+p-1}}{rp}\,x^ry^p.
\]
Hence the left side equals
\[
\frac1{2m}\sum_{r,p\ge1}\frac{F_{r+p-1}}{rp}
\left[m\sum_{i=0}^{m-1}x_i^{r+p}-\sum_{i,j=0}^{m-1}x_i^rx_j^p\right].
\]
Because \(x_i=-\delta_i\), \(\sum_i x_i^{k}=(-1)^kP_k(m)\), so the bracket is
\((-1)^{r+p}[mP_{r+p}(m)-P_r(m)P_p(m)]\). Put \(r+p=M\); then the sum over \(r=1,\dots,M-1\) yields
\[
\frac12\sum_{M=2}^{n}F_{M-1}(-1)^M
\left[\frac{2H_{M-1}}{M}P_M(m)-\frac1m\sum_{r=1}^{M-1}\frac{P_r(m)P_{M-r}(m)}{r(M-r)}\right],
\]
which is (3.10). \(\square\) (Here we used \(\sum_{r=1}^{M-1}1/[r(M-r)]=2H_{M-1}/M\).)

### Lemma 3.4 (annihilation of symmetric polynomials)

Let \(F\) be a polynomial with \(F(1-x)=F(x)\) for all \(x\). Then for every positive integer \(m\),
\[
\mathcal L_m[F]=0.
\tag{3.11}
\]

**Proof.** Put \(K(s,t):=(F(s)-F(t))/(s-t)\), symmetric in \(s,t\), and \(Q(x,y):=\mathcal Q_F(x,y)\). For \(x,y\in\mathbb R\),
\[
Q(1-x,1-y)
=\int_0^{1-x}\int_0^{1-y}K(s,t)\,ds\,dt
=\int_1^x\int_1^y K(1-u,1-v)\,du\,dv .
\]
Since \(F(1-u)=F(u)\), we have \(K(1-u,1-v)=-K(u,v)\). Reversing both intervals gives
\[
Q(1-x,1-y)=-\int_x^1\int_y^1K(u,v)\,du\,dv.
\tag{3.12}
\]
Let \(I:=\int_0^1\int_0^1K\) and \(A(x):=\int_0^x\int_0^1K(s,t)\,ds\,dt\). By inclusion–exclusion and the symmetry of \(K\),
\[
Q(1-x,1-y)=-I+A(x)+A(y)-Q(x,y).
\tag{3.13}
\]
The set \(\{x_i=m/2-i:0\le i\le m-1\}\) is invariant under \(x\mapsto1-x\), because \(x_{m-1-i}=1-x_i\). Hence, summing (3.13) over all \(i,j\),
\[
S:=\sum_{i,j}Q(x_i,x_j)=\sum_{i,j}Q(1-x_i,1-x_j)
=-m^2I+2m\sum_iA(x_i)-S,
\]
so
\[
S=-\frac{m^2I}{2}+m\sum_iA(x_i).
\tag{3.14}
\]
Similarly, putting \(y=x=x_i\) in (3.13) and summing over \(i\),
\[
\sum_iQ(x_i,x_i)=-mI+2\sum_iA(x_i)-\sum_iQ(x_i,x_i),
\]
hence
\[
m\sum_iQ(x_i,x_i)=-\frac{m^2I}{2}+m\sum_iA(x_i)=S.
\tag{3.15}
\]
Therefore
\[
\sum_{i,j=0}^{m-1}\bigl[Q(x_i,x_i)-Q(x_i,x_j)\bigr]
=m\sum_iQ(x_i,x_i)-S=0,
\]
which proves (3.11) by Lemma 3.3. \(\square\)

---

## 4. Main theorems

### Lemma 4.1 (reflection symmetry of \(Q_n\))

For every \(n\ge2\),
\[
Q_n(1-x)=(-1)^{n-1}Q_n(x).
\tag{4.1}
\]
In particular, for odd \(n\), \(Q_n(1-x)=Q_n(x)\).

**Proof.** From (1.1),
\[
Q_n(1-x)=\frac{1-2x}{(n-1)!}\prod_{j=1}^{n-2}\Bigl(1-x-\frac n2+j\Bigr)
=\frac{-(2x-1)}{(n-1)!}\prod_{j=1}^{n-2}\Bigl[-\Bigl(x-\frac n2+n-1-j\Bigr)\Bigr].
\]
As \(j\) runs from \(1\) to \(n-2\), \(n-1-j\) also runs from \(n-2\) down to \(1\); the product contributes \((-1)^{n-2}\) and equals \(\prod_{j'=1}^{n-2}(x-\frac n2+j')\). The total sign is \((-1)^{n-2}\cdot(-1)=(-1)^{n-1}\). \(\square\)

### Theorem 4.2 (odd-dimensional vanishing of the anomaly)

For every odd \(n\ge3\),
\[
a_n(\gamma)\equiv0\qquad\text{in }\mathbb Q[\gamma].
\tag{4.2}
\]

**Proof.** Fix an integer \(m\) with \(1\le m<n\). By Lemma 4.1, \(Q_n(1-x)=Q_n(x)\) (n odd), so Lemma 3.4 gives \(\mathcal L_m[Q_n]=0\). By Proposition 3.2, \(a_n(m/2)=0\). This holds for every \(m=1,2,\dots,n-1\).

Define \(P(d):=a_n(d/2)\). By archived Corollary 5.1, \(a_n\) is an odd polynomial of degree at most \(n+1\). Since \(n\) is odd, \(n+1\) is even; an odd polynomial cannot have a nonzero term of even degree, so \(\deg a_n\le n\) and \(\deg P\le n\). Also \(P\) is odd: \(P(-d)=-P(d)\). By the previous paragraph, \(P(m)=0\) for \(m=1,\dots,n-1\); by oddness, \(P(-m)=0\) as well. Thus \(P\) has at least \(2(n-1)\) distinct roots. Since \(n\ge3\), \(2(n-1)>n\ge\deg P\). Hence \(P\equiv0\), i.e. \(a_n\equiv0\). \(\square\)

### Theorem 4.3 (order-one vanishing and universal divisibility)

For every \(n\ge2\),
\[
a_n\!\left(\frac12\right)=0.
\tag{4.3}
\]
Consequently, for every \(n\ge2\), there exists a unique odd polynomial \(b_n\in\mathbb Q[\gamma]\) with \(\deg b_n\le n-1\) such that
\[
\boxed{\;a_n(\gamma)=(4\gamma^2-1)\,b_n(\gamma).\;}
\tag{4.4}
\]

**Proof.** Apply Proposition 3.2 with \(m=1\): then there is one index \(i=0\) and \(x_0=\tfrac12\), so Lemma 3.3 gives
\[
a_n\!\left(\frac12\right)=\mathcal L_1[Q_n]
=\frac1{2\cdot1}\sum_{i,j=0}^{0}\bigl[\mathcal Q_{Q_n}(x_i,x_i)-\mathcal Q_{Q_n}(x_i,x_j)\bigr]
=\frac12\bigl[\mathcal Q(\tfrac12,\tfrac12)-\mathcal Q(\tfrac12,\tfrac12)\bigr]=0.
\]
(Alternatively this is the \(m=1\) case of formula (3.6): \(W_r(1)=0\).)

By archived Corollary 5.1, \(a_n\) is odd, so \(a_n(-\tfrac12)=-a_n(\tfrac12)=0\). Since \(a_n\in\mathbb Q[\gamma]\) has the two distinct rational roots \(\pm\tfrac12\), \(4\gamma^2-1=(2\gamma-1)(2\gamma+1)\) divides \(a_n\) in \(\mathbb Q[\gamma]\). Write \(a_n=(4\gamma^2-1)b_n\); parity and the degree bound give that \(b_n\) is odd and \(\deg b_n\le n-1\), and uniqueness is clear. \(\square\)

### Corollary 4.4 (parity/dimension dichotomy and explicit quotients)

* If \(n\ge3\) is odd, \(a_n\equiv0\) and \(b_n\equiv0\).
* If \(n\ge2\) is even, \(4\gamma^2-1\mid a_n\) and, e.g.,
  \[
  a_2=\frac{\gamma(4\gamma^2-1)}{6},\quad
  a_4=\frac{\gamma(4\gamma^2-1)(28\gamma^2-33)}{2160},
  \]
  \[
  a_6=\frac{\gamma(4\gamma^2-1)(174\gamma^4-1017\gamma^2+955)}{453600},\quad
  b_2=\frac{\gamma}{6},\quad
  b_4=\frac{\gamma(28\gamma^2-33)}{2160},\quad
  b_6=\frac{\gamma(174\gamma^4-1017\gamma^2+955)}{453600}.
  \]
  For every even \(n\le16\), exact rational evaluation gives \(b_n(\tfrac12)\ne0\), so the zero at \(\gamma=\tfrac12\) is simple in these cases.

**Proof.** The odd case is Theorem 4.2. The displayed polynomials are the archived exact values of `smy57ytle_m8` Corollary 5.2; division by \(4\gamma^2-1\) is exact by Theorem 4.3. The nonvanishing \(b_n(\tfrac12)\ne0\) for even \(n\le16\) is an exact rational computation in `verify.py`. \(\square\)

### Corollary 4.5 (order-one determinant identity)

For every \(n\ge2\), with \(a=(n-1)/2\) and \(d_l=\sum_{r=0}^{n-1}c_r(l+a)^r\),
\[
\log\det\nolimits_{\zeta}P_1
=-\sum_{r=0}^{n-1}c_r\,\zeta_H'(-r,a)
=\mathcal B_n'(0;a+1)-\mathcal B_n'(0;a).
\tag{4.5}
\]

**Proof.** At \(\gamma=\tfrac12\) the archived identity (0.1) reads \(\log\det_\zeta P_1=\mathcal B_n'(0;a+1)-\mathcal B_n'(0;a)+a_n(\tfrac12)\), and \(a_n(\tfrac12)=0\) by Theorem 4.3. The first equality is the archived Volume I formula (and \(L(a)\) of Lemma 2.3). \(\square\)

---

## 5. Scope, limitations and relation to archived work

* **Proved unconditionally:** Theorem 4.2 (full odd-\(n\) vanishing), Theorem 4.3 (universal vanishing at \(\gamma=\tfrac12\) and divisibility \(4\gamma^2-1\mid a_n\)), the finite-product anomaly formula (Proposition 3.2), and the annihilation lemma (Lemma 3.4). The only non-elementary imported inputs are the archived spectral theorem (I1), the archived anomaly identity (0.1) with polynomiality/oddness of \(a_n\) (I3), and the archived computation of the zeta derivative formula in Lemma 3.1. All new steps are proved from elementary polynomial and Hurwitz-zeta identities.
* **Not reproved:** the geometric construction of \(P_{2\gamma}\), the meromorphic continuation of \(\zeta_{n,\gamma}\), the archived explicit formula (4.14) for \(a_n\) and its parity, and the archived Volume I determinant formula. These are imported as stated in §1 and listed in `sources.md`.
* **Not claimed:** any general formula for the quotient \(b_n\) for even \(n\); simplicity of the zero at \(\gamma=\tfrac12\) for all even \(n\) (verified for even \(n\le16\)); any statement for manifolds other than the round sphere; any literature-priority claim.
* **Relation to archived work:** `smy57ytle_m8` proved (0.1) for all \(n\) and explicitly left as open (its §6) a general proof that \(a_n\equiv0\) for odd \(n\) and a general divisibility \(4\gamma^2-1\mid a_n\) for even \(n\). Theorems 4.2 and 4.3 settle both. The new mechanism is the identity (3.6)–(3.11): at half-integer order the anomaly is an explicit functional \(\mathcal L_m\) that annihilates every multiplicity polynomial symmetric about \(x=\tfrac12\), which is exactly the symmetry of \(Q_n\) in odd dimensions.

---

## 6. Deterministic verification

`verify.py` uses only `sympy` (exact rational/symbolic algebra) and `mpmath` (fixed precision, 60 decimal digits). It is deterministic and reproducible. Its checks include:

1. exact multiplicity polynomials \(Q_n\), the product formula (2.1), \(D(u)-D(u-1)=Q_n(u+b)\), \(D(-1)=0\), the reflection law \(Q_n(1-x)=(-1)^{n-1}Q_n(x)\) for \(n=2,\dots,12\);
2. exact verification of the single-step telescoping identity (corollary 2.4) numerically for \(n=3,4,5\) and all \(1\le m<n\) (and symbolically through the \(\omega_r\)-identity);
3. exact check that \(a_n(m/2)=\mathcal L_m[Q_n]\) from formula (3.6)–(3.7) for all \(2\le n\le9\), \(1\le m<n\);
4. exact check of the annihilation lemma \(\mathcal L_m[(x-\tfrac12)^{2i}]=0\) for \(1\le m\le8\), \(1\le i\le6\), and of the integral/series equivalence (3.10) for random polynomials;
5. exact computation of \(a_n\) from archived formula (4.14) for \(n=2,\dots,16\): parity, degree bound, \(a_n(\tfrac12)=0\), divisibility by \(4\gamma^2-1\), comparison with archived \(a_2,a_4,a_6,a_8\), and \(b_n(\tfrac12)\ne0\) for even \(n\le16\);
6. exact verification of the odd-\(n\) vanishing \(a_n\equiv0\) for \(3\le n\le29\) from the archived formula (independent consistency check);
7. high-precision numerical verification of (4.5) and of the archived anomaly identity at \(\gamma=1/3\), with discrepancies below \(10^{-25}\).

The script performs 583 checks; the saved output `verify_output.txt` ends with `ALL CHECKS PASSED (583 checks)`.

---

## References (archived inputs)

* `results/fractional_qseries_modular_findings/swarm_smy4v4gqj_m8/report.md` — round-sphere spectrum, order-one determinant formula and Green kernel.
* `results/fractional_qseries_modular_findings_ii/swarm_smy4wuytj_m8/report.md` — Gamma-ratio zeta, \(Q_n\), \(D\), Barnes zeta definition (§9), numerical anomaly observation.
* `results/fractional_qseries_modular_findings_iv/swarm_smy57ytle_m8/report.md` — Theorem 4.1 (explicit anomaly identity) and Corollary 5.1 (odd polynomiality of \(a_n\)), basic Lemmas 2.1–2.2.
* NIST DLMF §§5.11, 24.4, 25.11 for the classical Gamma/Hurwitz/Bernoulli identities.
