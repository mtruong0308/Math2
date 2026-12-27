# Proof of the Barnes-grouped-product multiplicative anomaly identity for fractional GJMS determinants on round spheres

*Member m8, swarm `smy57ytle` (direction `d1`).*

## 0. Summary

Let \(n\ge 2\), \(0<\gamma<n/2\), and let \(P_{2\gamma}\) be the fractional GJMS operator on the unit round sphere \(S^n\), with the standard spectrum and multiplicity notation recalled in §1. Define

\[
\lambda_{\gamma,l}=\frac{\Gamma(l+\frac n2+\gamma)}{\Gamma(l+\frac n2-\gamma)},\qquad
d_l=\binom{l+n}{n}-\binom{l+n-2}{n},\qquad
\zeta_{n,\gamma}(s)=\sum_{l=0}^{\infty}d_l\,\lambda_{\gamma,l}^{-s},
\]
\[
\log\det\nolimits_{\zeta}P_{2\gamma}:=-\zeta'_{n,\gamma}(0),
\qquad
\mathcal B_n(s;z):=\sum_{l,m\ge0}d_l\,(z+l+m)^{-s}.
\]

The archived report of swarm `smy4wuytj` (member m8, §9) observed numerically, for \(n\le 8\), that
\[
\log\det\nolimits_{\zeta}P_{2\gamma}
=\mathcal B_n'(0;\tfrac n2+\gamma)-\mathcal B_n'(0;\tfrac n2-\gamma)+a_n(\gamma)
\tag{0.1}
\]
with an explicit rational polynomial \(a_n\), and left the proof of (0.1) for general \(n\) as an open refinement. **The present report proves (0.1) for every \(n\ge2\) and every \(0<\gamma<n/2\), with an explicit finite closed formula for \(a_n(\gamma)\).** The formula is given in Theorem 4.1 below and uses only the rational coefficients of the multiplicity polynomial, the Stirling coefficients \(c_k(\gamma)\), Bernoulli polynomials, and harmonic numbers; all sums are finite.

Consequences proved here:

1. **Main identity (Theorem 4.1):** (0.1) holds for all \(n\ge2\), \(0<\gamma<n/2\), with \(a_n\) given by formula (4.10).
2. **Polynomiality (Corollary 5.1):** \(a_n(\gamma)\) is an odd rational polynomial in \(\gamma\) of degree at most \(n+1\).
3. **Explicit values (Corollary 5.2):** exact rational computation of the formula for \(n=2,\ldots,11\) gives
   \[
   \begin{aligned}
   a_2&=\frac{\gamma(4\gamma^2-1)}{6},&
   a_4&=\frac{\gamma(4\gamma^2-1)(28\gamma^2-33)}{2160},\\
   a_6&=\frac{\gamma(4\gamma^2-1)(174\gamma^4-1017\gamma^2+955)}{453600},&
   a_8&=\frac{\gamma(4\gamma^2-1)(4656\gamma^6-74556\gamma^4+304600\gamma^2-262185)}{762048000},\\
   a_{10}&=\frac{\gamma(4\gamma^2-1)(9236\gamma^8-311180\gamma^6+3236824\gamma^4-11339733\gamma^2+9322110)}{150885504000},
   \end{aligned}
   \]
   and \(a_3=a_5=a_7=a_9=a_{11}=0\) (exact arithmetic, no numerical fitting). Thus the formulas listed as a numerical observation in `smy4wuytj_m8` for \(n=2,4,6,8\) and the vanishing for \(n=3,5,7\) are now proved.

No literature-priority claim is made. The scope is the round sphere only; see §6.

---

## 1. Setup and imported facts

We use the notation and imported spectral input of the two archived m8 reports `smy4v4gqj_m8` and `smy4wuytj_m8`:

* \(b=\frac n2\), \(a=\frac{n-1}{2}\), \(d_l=\dim\mathcal H_l(S^n)=\binom{l+n}{n}-\binom{l+n-2}{n}\).
* There is a unique polynomial
  \[
  Q_n(x)=\sum_{j=0}^{n-1}q_jx^j\in\mathbb Q[x],\qquad q_{n-1}=\frac{2}{(n-1)!},
  \]
  such that \(d_l=Q_n(l+b)\) for every integer \(l\ge0\) (archived formula (1.1)--(1.5)).
* **Imported spectral fact** (standard and recalled in both archived reports): for \(0<\gamma<n/2\),
  \[
  P_{2\gamma}\big|_{\mathcal H_l(S^n)}=\lambda_{\gamma,l}
  :=\frac{\Gamma(l+b+\gamma)}{\Gamma(l+b-\gamma)},
  \qquad
  \zeta_{n,\gamma}(s)=\sum_{l\ge0}d_l\lambda_{\gamma,l}^{-s}.
  \tag{1.1}
  \]
  We do not reprove the geometric construction.

### 1.1 Stirling coefficients and remainder

Put
\[
h(x):=\log\Gamma(x+\gamma)-\log\Gamma(x-\gamma)=2\gamma\log x+\sum_{k\ge1}c_k(\gamma)\,x^{-k}
\tag{1.2}
\]
in the sense of the asymptotic expansion as \(x\to+\infty\). The coefficients \(c_k(\gamma)\) are the Stirling coefficients of archived Lemma 2.1: they are odd rational polynomials in \(\gamma\), with \(\deg c_k\le k+1\), and in particular
\[
c_1=-\gamma,\qquad c_2=-\frac{\gamma(2\gamma^2+1)}6,\qquad c_3=-\frac{\gamma^3}{3}.
\tag{1.3}
\]
For every \(M\ge1\) define
\[
R_M(x):=h(x)-2\gamma\log x-\sum_{k=1}^M c_k(\gamma)x^{-k}.
\tag{1.4}
\]
By archived Lemma 2.1 (following from Stirling's formula, uniformly for \(x\ge b-\gamma+\delta>0\)),
\[
R_M(x)=O_M(x^{-M-1}),\qquad x\to+\infty.
\tag{1.5}
\]
We also set
\[
f_m(\gamma):=\sum_{r=1}^{m-1}c_r(\gamma)c_{m-r}(\gamma)\quad(m\ge2),
\qquad\text{so that}\qquad
e^{-s\sum_{k\ge1}c_ky^k}=\sum_{m\ge0}d_m(s)y^m
\]
with \(d_m(s)=-s\,c_m+O(s^2)\); in particular \(f_m\) is the coefficient of \(s^2/2\). This is archived Lemma 2.2.

### 1.2 Hurwitz zeta conventions

Let \(\zeta_H(s,z)\) be the Hurwitz zeta function and \(\zeta_H'(s,z)=\partial_s\zeta_H(s,z)\). We use the classical facts
\[
\zeta_H(-m,z)=-\frac{B_{m+1}(z)}{m+1}\quad(m=0,1,2,\dots),\qquad
\zeta_H'(0,z)=\log\Gamma(z)-\tfrac12\log(2\pi),
\tag{1.6}
\]
\[
\zeta_H(1+\varepsilon,z)=\frac1\varepsilon-\psi(z)+O(\varepsilon),
\qquad
\zeta_H(s,z+1)=\zeta_H(s,z)-z^{-s},
\tag{1.7}
\]
and the Euler--Maclaurin expansion for \(z\to\infty\) (in \(|\arg z|<\pi\), uniformly on compact \(s\)-sets)
\[
\zeta_H(s,z)\sim \frac{z^{1-s}}{s-1}+\frac12z^{-s}
+\sum_{m\ge1}\frac{B_{2m}}{(2m)!}(s)_{2m-1}\,z^{-s-2m+1}.
\tag{1.8}
\]
Here \((s)_N=s(s+1)\cdots(s+N-1)\) is the rising factorial. To treat the simple pole at \(w=1\) uniformly we put
\[
\widehat\zeta_H(w,z):=\zeta_H(w,z)\quad(w\ne1),\qquad
\widehat\zeta_H(1,z):=-\psi(z).
\tag{1.9}
\]

### 1.3 The double Barnes-type zeta

For \(\Re s>n+1\) the double series defining
\[
\mathcal B_n(s;z):=\sum_{l,m\ge0}d_l\,(z+l+m)^{-s}
\]
converges absolutely. Set
\[
D(L):=\sum_{l=0}^{L}d_l=\sum_{l=0}^{L}Q_n(l+b).
\tag{1.10}
\]
Because \(d_l\) is a polynomial in \(l\) of degree \(n-1\), its partial sum is a polynomial in \(L\) of degree \(n\) (valid for all integer \(L\ge0\) and extended polynomially to all \(L\)). Write
\[
D(L)=\sum_{p=0}^{n}\delta_pL^p,\qquad \delta_p\in\mathbb Q,
\tag{1.11}
\]
and, for \(r=0,\dots,n\),
\[
\omega_r(z):=[x^r]\,D(x-z)\in\mathbb Q[z],\qquad\text{so that}\quad
D(x-z)=\sum_{r=0}^{n}\omega_r(z)\,x^r.
\tag{1.12}
\]
Equivalently,
\[
\omega_r(z)=\sum_{p=r}^{n}\delta_p\binom{p}{r}(-z)^{p-r}.
\tag{1.13}
\]
Grouping \(l+m=M\) in the double series gives, first for \(\Re s>n+1\) and then by analytic continuation,
\[
\mathcal B_n(s;z)=\sum_{M\ge0}D(M)(z+M)^{-s}
=\sum_{r=0}^{n}\omega_r(z)\,\zeta_H(s-r,z).
\tag{1.14}
\]
Consequently
\[
\mathcal B_n'(0;z)=\sum_{r=0}^{n}\omega_r(z)\,\zeta_H'(-r,z).
\tag{1.15}
\]
This is archived formula (9.1) and is elementary. In particular (1.14)--(1.15) define \(\mathcal B_n'(0;z)\) for \(z>0\) and \(z\notin\{0,-1,-2,\dots\}\).

### 1.4 Imported exact formula for \(\zeta_{n,\gamma}'(0)\)

We quote archived Theorem 5.1 of `smy4wuytj_m8`. For \(M\ge n+2\),
\[
\begin{aligned}
\zeta_{n,\gamma}'(0)
&=2\gamma\sum_{j=0}^{n-1}q_j\,\zeta_H'(-j,b)
-\sum_{m=1}^{M}c_m(\gamma)\,\operatorname{Reg}H_m\\
&\quad+\sum_{m=2}^{n}\frac{f_m(\gamma)\,q_{m-1}}{4\gamma}
-\sum_{l=0}^{\infty}Q_n(l+b)\,R_M(l+b),
\end{aligned}
\tag{1.16}
\]
where
\[
\operatorname{Reg}H_m=\sum_{j=0}^{n-1}q_j\,\widehat\zeta_H(m-j,b).
\tag{1.17}
\]
(For \(1\le m\le n\) this is \(-q_{m-1}\psi(b)+\sum_{j\ne m-1}q_j\zeta_H(m-j,b)\), and for \(m\ge n+1\) it is \(\sum_jq_j\zeta_H(m-j,b)\).) The last series in (1.16) converges absolutely because \(Q_n(l+b)R_M(l+b)=O(l^{n-M-2})\) and \(M\ge n+2\). Thus, with \(Z_j(z):=\zeta_H'(-j,z)\),
\[
\log\det\nolimits_\zeta P_{2\gamma}=-\zeta_{n,\gamma}'(0)
=-2\gamma\sum_{j=0}^{n-1}q_jZ_j(b)+\sum_{m=1}^{M}c_m(\gamma)\operatorname{Reg}H_m
-\sum_{m=2}^{n}\frac{f_m(\gamma)q_{m-1}}{4\gamma}
+\sum_{l=0}^{\infty}Q_n(l+b)R_M(l+b).
\tag{1.18}
\]

---

## 2. The constant-term functional and its elementary values

### 2.1 Definition

Let \(F(L)\) be a function of \(L\to+\infty\) which has an asymptotic expansion as a finite linear combination of \(L^a(\log L)^b\) (\(a\in\mathbb Z\) possibly negative, \(b\in\{0,1\}\)). Its **constant term** \(\operatorname{CT}_L F(L)\) is the coefficient of \(L^0(\log L)^0\) in that expansion. It is linear and well defined. Equivalently, powers \((\log L)\) at \(L^0\) are kept separately and are not part of the constant term.

For \(c>0\), \(L+c\) has the same leading scale as \(L\), and expansions may equivalently be written in powers of \(L+c\). The following elementary rules follow from the binomial theorem and the expansion of \(\log(L+c)\).

### 2.2 Lemma A (polynomials and logarithms)

Let \(c>0\) and let \(p\ge0\) be an integer, with harmonic numbers \(\mathcal H_p=\sum_{i=1}^{p}\frac1i\) and \(\mathcal H_0=0\). Then
\[
\operatorname{CT}_L(L+c)^p=c^p,
\tag{2.1}
\]
\[
\operatorname{CT}_L\bigl[(L+c)^p\log(L+c)\bigr]=
\begin{cases}
c^p\,\mathcal H_p,&p\ge1,\\
0,&p=0.
\end{cases}
\tag{2.2}
\]
More generally, for integers \(p\ge k\ge1\),
\[
\operatorname{CT}_L\frac{L^p}{(L+c)^k}
=(-1)^{p-k}\binom{p-1}{k-1}c^{p-k},
\tag{2.3}
\]
and for \(p\ge0\),
\[
\operatorname{CT}_L\begin{cases}
(L+c)^{-k}=0,&(k\ge1),\\
(L+c)^{-k}\log(L+c)=0,&(k\ge1).
\end{cases}
\tag{2.4}
\]

**Proof.** For (2.1), \((L+c)^p\) is a polynomial in \(L\) and its constant term equals its value at \(L=0\). For (2.2), write \(z=L+c=\sum\) or expand in \(L\). We give the binomial proof:
\[
(L+c)^p\log(L+c)
=\sum_{r=0}^{p}\binom{p}{r}c^{p-r}L^r\left[\log L+
\sum_{q\ge1}\frac{(-1)^{q+1}}{q}\frac{c^q}{L^q}\right].
\]
The constant term is obtained from \(q=r\ge1\):
\[
\operatorname{CT}_L\bigl[(L+c)^p\log(L+c)\bigr]
=c^p\sum_{r=1}^{p}\binom{p}{r}\frac{(-1)^{r+1}}{r}
=c^p\,\mathcal H_p,
\]
where the last identity is the standard binomial-harmonic identity
\(\sum_{r=1}^{p}\binom{p}{r}(-1)^{r+1}/r=\mathcal H_p\); for \(p=0\) the sum is empty and \(\log(L+c)=\log L+O(1/L)\) has zero constant term. For (2.3), write \(L=(L+c)-c\); then
\[
\frac{L^p}{(L+c)^k}
=\sum_{r=0}^{p}\binom{p}{r}c^{p-r}(-1)^{p-r}(L+c)^{r-k}.
\]
The terms with \(r<k\) are negative powers of \(L+c\) and have zero constant term. For \(r\ge k\), \(\operatorname{CT}_L(L+c)^{r-k}=c^{r-k}\) by (2.1), hence
\[
\operatorname{CT}_L\frac{L^p}{(L+c)^k}
=c^{p-k}\sum_{r=k}^{p}\binom{p}{r}(-1)^{p-r}.
\]
The partial binomial sum equals \((-1)^{p-k}\binom{p-1}{k-1}\) (standard: for \(p,k\ge1\),
\(\sum_{r=k}^{p}(-1)^{p-r}\binom{p}{r}
=(-1)^{p-k}\binom{p-1}{k-1}\)); this proves (2.3). Equation (2.4) is immediate because negative powers decay as \(L\to\infty\). \(\square\)

### 2.3 Lemma B (tail constants of the Hurwitz zeta)

Let \(c>0\), and let \(j\ge0\) be an integer. Then
\[
\operatorname{CT}_L\zeta_H(r,L+c)=
\begin{cases}
\zeta_H(r,c),&r\le0,\\
0,&r\ge1,
\end{cases}
\qquad\text{(where \(r=1\) means finite part),}
\tag{2.5}
\]
and
\[
\operatorname{CT}_L\zeta_H'(-j,L+c)
=\frac{\mathcal H_j}{j+1}\,B_{j+1}(c).
\tag{2.6}
\]
Note that (2.6) gives \(0\) for \(j=0\) since \(\mathcal H_0=0\).

**Proof.** For (2.5): if \(r\ge1\) and \(r\ne1\), the Euler--Maclaurin expansion gives \(\zeta_H(r,L+c)=O(L^{1-r})\to0\), so the constant term is \(0\). For \(r=1\), the finite part is \(-\psi(L+c)=-\log(L+c)+O(1/(L+c))\), whose expansion has no constant term. For \(r=0\), \(\zeta_H(0,z)=\frac12-z\) is linear, hence its constant term in \(L\) is \(\frac12-c=\zeta_H(0,c)\). For \(r=-m\le-1\), \(\zeta_H(-m,z)=-B_{m+1}(z)/(m+1)\) is a polynomial in \(z=L+c\), whose constant term in \(L\) equals its value at \(L=0\), namely \(\zeta_H(-m,c)\).

For (2.6) we differentiate (1.8) with respect to \(s\) at \(s=-j\). Differentiating
\[
\frac{z^{1-s}}{s-1}\quad\Longrightarrow\quad
z^{j+1}\left(\frac{\log z}{j+1}-\frac{1}{(j+1)^2}\right),
\]
and \(\frac12z^{-s}\) gives \(-\frac12z^j\log z\). For the \(m\)-th Bernoulli term put \(N=2m-1\):
\[
\frac{B_{2m}}{(2m)!}\frac{d}{ds}\Big[(s)_Nz^{-s-N}\Big]_{s=-j}
=\frac{B_{2m}}{(2m)!}z^{j-N}\Big[(s)_N'\big|_{-j}-(s)_N\big|_{-j}\log z\Big].
\tag{2.7}
\]
Terms with \(N>j\) have exponent \(j-N<0\) and therefore zero constant term (both with and without the log factor). For \(N\le j\) we put \(q=j-N\ge0\). Since \(N\) is odd,
\[
(-j)_N=(-j)(-j+1)\cdots(-j+N-1)=-(-1)^{N-1}j!/(j-N)!=-\frac{j!}{q!},
\]
and
\[
(s)_N'\big|_{-j}
=(-j)_N\sum_{i=0}^{N-1}\frac{1}{-j+i}
=\frac{j!}{q!}\bigl(\mathcal H_j-\mathcal H_q\bigr).
\tag{2.8}
\]
Therefore the bracket in (2.7) equals
\[
\frac{j!}{q!}\bigl(\mathcal H_j-\mathcal H_q+\log z\bigr).
\]
If \(q=0\), the constant term of \(z^0=1\) is \(1\) and that of \(\log z\) is \(0\); if \(q\ge1\), by (2.1)--(2.2) applied to \(z=L+c\),
\[
\operatorname{CT}_L z^q=c^q,\qquad
\operatorname{CT}_L z^q\log z=c^q\mathcal H_q.
\]
In both cases the constant term of the bracket contribution is
\[
\frac{j!}{q!}\,\mathcal H_j\,c^q,\qquad q=j-2m+1\ge0.
\tag{2.9}
\]
Collecting the three contributions:
\[
\begin{aligned}
\operatorname{CT}_L\zeta_H'(-j,L+c)
&=c^{j+1}\left(\frac{\mathcal H_{j+1}}{j+1}-\frac1{(j+1)^2}\right)
-\frac12c^j\mathcal H_j\\
&\quad+\mathcal H_j\sum_{\substack{m\ge1\\2m-1\le j}}
\frac{B_{2m}}{(2m)!}\frac{j!}{(j-2m+1)!}c^{j-2m+1}.
\end{aligned}
\tag{2.10}
\]
Now \(\mathcal H_{j+1}=\mathcal H_j+\frac1{j+1}\), so the first term is
\(c^{j+1}\mathcal H_j/(j+1)\). Using the Bernoulli-polynomial identity
\[
B_{j+1}(c)=c^{j+1}-\frac{j+1}{2}c^j
+\sum_{m\ge1,\ 2m\le j+1}\binom{j+1}{2m}B_{2m}c^{j+1-2m},
\]
and dividing by \((j+1)\), every coefficient matches (2.10) because
\[
\frac{1}{j+1}\binom{j+1}{2m}
=\frac{j!}{(2m)!(j+1-2m)!}.
\]
This gives (2.6). \(\square\)

### 2.4 Lemma C (finite sums)

Let \(b>0\), \(c=b+1\), and let \(p\in\mathbb Z\). Then
\[
\operatorname{CT}_L\sum_{l=0}^{L}(l+b)^p
=
\begin{cases}
b^p,&p\ge0,\\[2mm]
\widehat\zeta_H(-p,b),&p\le-1,
\end{cases}
\tag{2.11}
\]
and, for \(p\ge0\),
\[
\operatorname{CT}_L\sum_{l=0}^{L}(l+b)^p\log(l+b)
=-\zeta_H'(-p,b)+\frac{\mathcal H_p}{p+1}B_{p+1}(b+1).
\tag{2.12}
\]

**Proof.** For all \(s\), by the shift identity (1.7) with \(z=b+L+1=L+c\),
\[
\sum_{l=0}^{L}(l+b)^{-s}=\zeta_H(s,b)-\zeta_H(s,L+c).
\tag{2.13}
\]
Putting \(s=-p\) and taking constant terms with (2.5) gives (2.11) for \(p\ne-1\); at \(p=-1\) use \(\sum_{l=0}^{L}(l+b)^{-1}=\psi(L+b+1)-\psi(b)\) and the fact that \(\psi(L+c)=\log L+O(1/L)\) has zero constant term; this gives \(-\psi(b)=\widehat\zeta_H(1,b)\). For \(p\ge0\), if \(r=-p\le0\), (2.5) gives \(\operatorname{CT}\zeta_H(-p,L+c)=\zeta_H(-p,c)\), and \(\zeta_H(-p,b)-\zeta_H(-p,b+1)=b^p\) by the \(s=-p\) shift identity. For \(p\le-1\), \(r=-p\ge1\) and (2.5) gives \(\operatorname{CT}\zeta_H(-p,L+c)=0\) (with finite part at \(r=1\)), yielding \(\widehat\zeta_H(-p,b)\).

Differentiating (2.13) with respect to \(s\) at \(s=-p\) yields
\[
-\sum_{l=0}^{L}(l+b)^p\log(l+b)=\zeta_H'(-p,b)-\zeta_H'(-p,L+c),
\]
hence
\[
\operatorname{CT}_L\sum_{l=0}^{L}(l+b)^p\log(l+b)
=-\zeta_H'(-p,b)+\operatorname{CT}_L\zeta_H'(-p,L+c).
\]
Using (2.6) with \(c=b+1\) gives (2.12). \(\square\)

---

## 3. The exact finite-part identity

For \(L\ge0\) define
\[
S_L:=\sum_{l=0}^{L}d_l\,h(l+b),
\tag{3.1}
\]
\[
G_L:=\sum_{M=0}^{L}D(M)\Big[\log(b-\gamma+M)-\log(b+\gamma+M)\Big].
\tag{3.2}
\]

### Lemma D (finite identity)

For every integer \(L\ge0\),
\[
S_L=G_L+D(L)\,h(L+b+1).
\tag{3.3}
\]

**Proof.** By the Weierstrass product for \(\Gamma\),
\[
\frac{\Gamma(x+\gamma)}{\Gamma(x-\gamma)}
=\lim_{N\to\infty}N^{2\gamma}
\prod_{m=0}^{N}\frac{x-\gamma+m}{x+\gamma+m}.
\]
Hence for every \(x>0\),
\[
h(x)=\lim_{N\to\infty}\left[
2\gamma\log N+\sum_{m=0}^{N}\Big(\log(x-\gamma+m)-\log(x+\gamma+m)\Big)\right].
\tag{3.4}
\]
Put \(x=l+b\) (\(0\le l\le L\)). Since \(L\) is finite, we may multiply by \(d_l\) and sum:
\[
S_L=\lim_{N\to\infty}\left[2\gamma\log N\,D(L)
+\sum_{l=0}^{L}d_l\sum_{m=0}^{N}\Delta_{l+m}\right],
\tag{3.5}
\]
where
\[
\Delta_k:=\log(b-\gamma+k)-\log(b+\gamma+k).
\]
Assume \(N>L\) (the limit only uses large \(N\)). Group \(k=l+m\) in the double sum:
\[
\sum_{l=0}^{L}\sum_{m=0}^{N}d_l\Delta_{l+m}
=\sum_{k=0}^{L+N}C_{L,N}(k)\Delta_k,
\]
where
\[
C_{L,N}(k)=
\begin{cases}
D(k),&0\le k\le L,\\
D(L),&L<k\le N,\\
D(L)-D(k-N-1),&N<k\le N+L.
\end{cases}
\]
Thus
\[
\sum_{l=0}^{L}\sum_{m=0}^{N}d_l\Delta_{l+m}
=G_L+D(L)\sum_{k=L+1}^{N}\Delta_k
+\sum_{j=0}^{L-1}\bigl(D(L)-D(j)\bigr)\Delta_{N+1+j}.
\tag{3.6}
\]
The last sum is \(O(1/N)\to0\), because for fixed \(j\),
\[
\Delta_{N+1+j}
=\log(N+1+b-\gamma+j)-\log(N+1+b+\gamma+j)=O(1/N).
\]
For the second sum, using \(\sum_{k=A}^{B}\log(k+c)=\log\Gamma(B+1+c)-\log\Gamma(A+c)\),
\[
\begin{aligned}
\sum_{k=L+1}^{N}\Delta_k
&=\log\Gamma(N+1+b-\gamma)-\log\Gamma(L+1+b-\gamma)\\
&\quad-\log\Gamma(N+1+b+\gamma)+\log\Gamma(L+1+b+\gamma)\\
&=\Big[\log\Gamma(N+1+b-\gamma)-\log\Gamma(N+1+b+\gamma)\Big]
+h(L+b+1).
\end{aligned}
\]
Stirling's formula gives
\(\log\Gamma(y-\gamma)-\log\Gamma(y+\gamma)=-2\gamma\log y+O(1/y)\) for \(y=N+1+b\), hence the bracket equals \(-2\gamma\log N+o(1)\). Inserting into (3.5)--(3.6) and using (3.3) gives
\[
S_L=G_L+D(L)h(L+b+1)+o(1),
\]
and since the left side and the first two terms on the right are independent of \(N\), we obtain equality identically in \(N\to\infty\), i.e. (3.3). \(\square\)

### Remark 3.1

The identity (3.3) is the exact analytic source of the multiplicative anomaly: it compares the "single-sum" partial product \(\prod_{l=0}^{L}(\Gamma(l+b+\gamma)/\Gamma(l+b-\gamma))^{d_l}\) with the "grouped" partial product \(\prod_{M=0}^{L}\bigl((b-\gamma+M)/(b+\gamma+M)\bigr)^{D(M)}\). The mismatch is the boundary term \(D(L)h(L+b+1)\), whose constant term is part of the anomaly.

---

## 4. Proof of the main theorem

Throughout this section we fix \(n\ge2\), \(0<\gamma<n/2\), write \(b=n/2\), \(c=b+1\), and choose an integer \(M\ge n+2\).

### 4.1 Constant term of \(S_L\)

Insert (1.2)--(1.4) into (3.1):
\[
S_L=2\gamma\sum_{l=0}^{L}Q_n(l+b)\log(l+b)
+\sum_{k=1}^{M}c_k(\gamma)\sum_{l=0}^{L}Q_n(l+b)(l+b)^{-k}
+\sum_{l=0}^{L}Q_n(l+b)R_M(l+b).
\tag{4.1}
\]
With \(Q_n(x)=\sum_{j=0}^{n-1}q_jx^j\), apply Lemma C to each power \(x^{j-k}\). Notice that for \(p=j\ge0\), (2.12) gives
\[
\operatorname{CT}_L\sum_{l=0}^{L}(l+b)^j\log(l+b)
=-Z_j(b)+\frac{\mathcal H_j}{j+1}B_{j+1}(c),
\tag{4.2}
\]
and for integer \(p=j-k\), (2.11) gives
\[
\operatorname{CT}_L\sum_{l=0}^{L}(l+b)^{j-k}
=\widehat\zeta_H(k-j,b)-\operatorname{CT}_L\zeta_H(k-j,L+c)
=\widehat\zeta_H(k-j,b)-\tau_{k-j}(c),
\tag{4.3}
\]
where we set
\[
\tau_r(c):=
\begin{cases}
\zeta_H(r,c),&r\le0,\\
0,&r\ge1
\end{cases}
\qquad\text{(with \(r=1\) finite part; see (2.5)).}
\tag{4.4}
\]
Finally, because \(M\ge n+2\), \(|Q_n(l+b)R_M(l+b)|=O(l^{n-M-2})\) is summable; hence the last term of (4.1) has constant term equal to its limit:
\[
\operatorname{CT}_L\sum_{l=0}^{L}Q_n(l+b)R_M(l+b)
=\sum_{l=0}^{\infty}Q_n(l+b)R_M(l+b).
\]
Therefore
\[
\begin{aligned}
\operatorname{CT}_L S_L
&=2\gamma\sum_{j=0}^{n-1}q_j\left[-Z_j(b)+
\frac{\mathcal H_j}{j+1}B_{j+1}(c)\right]\\
&\quad+\sum_{j=0}^{n-1}\sum_{k=1}^{M}q_jc_k(\gamma)
\big[\widehat\zeta_H(k-j,b)-\tau_{k-j}(c)\big]
+\sum_{l=0}^{\infty}Q_n(l+b)R_M(l+b).
\end{aligned}
\tag{4.5}
\]

### 4.2 Constant term of \(G_L\)

For \(z>0\) put
\[
T_D(z):=\sum_{M=0}^{L}D(M)\log(z+M).
\]
Writing \(D(M)=D((z+M)-z)=\sum_{r=0}^{n}\omega_r(z)(z+M)^r\), we get
\[
T_D(z)=\sum_{r=0}^{n}\omega_r(z)\sum_{M=0}^{L}(z+M)^r\log(z+M).
\]
By the log-sum formula used in the proof of Lemma C (with \(b\) replaced by \(z\)),
\[
\operatorname{CT}_L\sum_{M=0}^{L}(z+M)^r\log(z+M)
=-Z_r(z)+\operatorname{CT}_L\zeta_H'(-r,z+L+1)
=-Z_r(z)+\frac{\mathcal H_r}{r+1}B_{r+1}(z+1),
\]
using Lemma B with \(c=z+1\). Thus
\[
\operatorname{CT}_L T_D(z)
=-\sum_{r=0}^{n}\omega_r(z)Z_r(z)
+\sum_{r=0}^{n}\omega_r(z)\frac{\mathcal H_r}{r+1}B_{r+1}(z+1).
\tag{4.6}
\]
Now \(G_L=T_D(b-\gamma)-T_D(b+\gamma)\). Using (1.15), the first sums combine to
\[
\mathcal B_n'(0;b+\gamma)-\mathcal B_n'(0;b-\gamma)=:F(\gamma).
\]
Hence
\[
\operatorname{CT}_L G_L=F(\gamma)+\operatorname{Tail}(\gamma),
\tag{4.7}
\]
where
\[
\operatorname{Tail}(\gamma):=
\sum_{r=1}^{n}\frac{\mathcal H_r}{r+1}
\Big[
\omega_r(b-\gamma)B_{r+1}(b-\gamma+1)
-\omega_r(b+\gamma)B_{r+1}(b+\gamma+1)
\Big].
\tag{4.8}
\]
(The \(r=0\) term vanishes because \(\mathcal H_0=0\).)

### 4.3 Constant term of \(D(L)h(L+b+1)\)

Put \(c=b+1\), so \(L+b+1=L+c\). By (1.2)--(1.4),
\[
D(L)h(L+c)
=2\gamma D(L)\log(L+c)+D(L)\sum_{k=1}^{M}c_k(\gamma)(L+c)^{-k}
+D(L)R_M(L+c).
\]
Since \(D\) has degree \(n\) and \(R_M(L+c)=O(L^{-M-1})\) with \(M\ge n+2\), the last term is \(O(L^{-3})\to0\), so it contributes no constant term. Also for \(k>n\), \(D(L)(L+c)^{-k}=O(L^{n-k})\to0\), so only \(1\le k\le n\) contribute. Using \(D(L)=\sum_{p=0}^{n}\delta_pL^p\) and Lemma A,
\[
\operatorname{CT}_L[D(L)h(L+c)]=:C_{\rm prod}(\gamma)
=2\gamma\sum_{p=1}^{n}\delta_p\frac{(-1)^{p+1}c^p}{p}
+\sum_{k=1}^{n}c_k(\gamma)\sum_{p=k}^{n}\delta_p\,(-1)^{p-k}\binom{p-1}{k-1}c^{p-k},
\tag{4.9}
\]
where (2.2) and (2.3) were used. This is a polynomial in \(\gamma\).

### 4.4 Subtraction: proof of the theorem

Taking \(\operatorname{CT}_L\) in (3.3) gives
\[
\operatorname{CT}_L S_L=\operatorname{CT}_L G_L+C_{\rm prod}(\gamma)
=F(\gamma)+\operatorname{Tail}(\gamma)+C_{\rm prod}(\gamma).
\tag{4.10}
\]
Now compare \(\operatorname{CT}_L S_L\) in (4.5) with the archived formula (1.18) for \(\log\det_\zeta P_{2\gamma}\). We write \(R(\gamma):=\log\det_\zeta P_{2\gamma}\). Two observations:

* The terms \(2\gamma\sum_jq_j[-Z_j(b)]\) cancel exactly between (1.18) and (4.5).
* For \(1\le m\le M\), the coefficient of \(c_m(\gamma)\) in (1.18) is
  \(\operatorname{Reg}H_m=\sum_{j=0}^{n-1}q_j\widehat\zeta_H(m-j,b)\), which is exactly the same as the corresponding sum in (4.5) (with \(k=m\)); hence all these terms cancel.
* The remainder series \(\sum_{l=0}^{\infty}Q_n(l+b)R_M(l+b)\) appears with opposite signs and cancels.
* In (4.5), \(\tau_{k-j}(c)=0\) whenever \(k-j\ge1\), so only \(1\le k\le j\le n-1\) survive in the \(\tau\)-sum.

Consequently
\[
\begin{aligned}
R(\gamma)-\operatorname{CT}_L S_L
&=-2\gamma\sum_{j=0}^{n-1}q_j\,\frac{\mathcal H_j}{j+1}B_{j+1}(c)
-\sum_{m=2}^{n}\frac{f_m(\gamma)q_{m-1}}{4\gamma}\\
&\quad+\sum_{j=0}^{n-1}\sum_{k=1}^{j}q_jc_k(\gamma)\tau_{k-j}(c).
\end{aligned}
\tag{4.11}
\]
For \(k\le j\) we have \(k-j\le0\), and by (1.6),
\[
\tau_{k-j}(c)=\zeta_H(k-j,c)
=-\frac{B_{j-k+1}(c)}{j-k+1}.
\tag{4.12}
\]
Combining (4.10), (4.11), (4.12), and using \(R(\gamma)-F(\gamma)=[R(\gamma)-\operatorname{CT}_LS_L]+[\operatorname{CT}_LS_L-F(\gamma)]\), we obtain the main result.

### Theorem 4.1 (Multiplicative anomaly identity, all \(n\) and all \(0<\gamma<n/2\))

Let \(n\ge2\), \(0<\gamma<n/2\), \(b=n/2\), \(c=b+1\), and let \(q_j\), \(\delta_p\), \(\omega_r(z)\), \(c_k(\gamma)\), \(f_m(\gamma)\), \(\mathcal H_j\) be as above. Then
\[
\boxed{\;
\log\det\nolimits_\zeta P_{2\gamma}
=\mathcal B_n'(0;b+\gamma)-\mathcal B_n'(0;b-\gamma)+a_n(\gamma),
\;}
\tag{4.13}
\]
where
\[
\boxed{
\begin{aligned}
a_n(\gamma)
={}&-2\gamma\sum_{j=0}^{n-1}q_j\frac{\mathcal H_j}{j+1}B_{j+1}(c)
-\sum_{j=0}^{n-1}\sum_{k=1}^{j}\frac{q_jc_k(\gamma)}{j-k+1}B_{j-k+1}(c)
-\sum_{m=2}^{n}\frac{f_m(\gamma)q_{m-1}}{4\gamma}\\[1mm]
&\quad+2\gamma\sum_{p=1}^{n}\delta_p\frac{(-1)^{p+1}c^p}{p}
+\sum_{k=1}^{n}c_k(\gamma)\sum_{p=k}^{n}\delta_p(-1)^{p-k}\binom{p-1}{k-1}c^{p-k}\\[1mm]
&\quad+\sum_{r=1}^{n}\frac{\mathcal H_r}{r+1}
\Big[\omega_r(b-\gamma)B_{r+1}(b-\gamma+1)
-\omega_r(b+\gamma)B_{r+1}(b+\gamma+1)\Big].
\end{aligned}}
\tag{4.14}
\]
All sums in (4.14) are finite; \(q_j,\delta_p\in\mathbb Q\), and \(c_k(\gamma)\), \(f_m(\gamma)\) are explicit rational polynomials in \(\gamma\) determined by Stirling's expansion (1.2); \(B_m\) are Bernoulli polynomials and \(\mathcal H_m\) harmonic numbers. In particular the right side is a deterministic rational-polynomial expression in \(\gamma\).

**Proof.** This is the subtraction carried out in (4.10)--(4.12) using the archived formula (1.18), the constant-term evaluations of §2, and the identity of Lemma D. \(\square\)

### Remark 4.2 (Compatibility with the archived formula)

The archived formula (1.18) is used only as an imported input for \(\log\det_\zeta P_{2\gamma}\); the new content is the constant-term comparison and formula (4.14). If one instead substitutes (1.18) into (4.13), one gets an equality of two explicitly computable quantities; §5 and `verify.py` check it algebraically and numerically.

---

## 5. Polynomiality, parity, and exact explicit values

### Corollary 5.1

For every \(n\ge2\), the function \(a_n(\gamma)\) defined by (4.14) extends to an odd rational polynomial in \(\gamma\) of degree at most \(n+1\). In particular \(a_n(0)=0\).

**Proof.** From the Stirling expansion, \(c_k(\gamma)\) is an odd rational polynomial of degree at most \(k+1\) (archived Lemma 2.1). The Bernoulli polynomials \(B_{j+1}(c)\) and \(B_{j+1}(b\pm\gamma\pm1)\) have constant coefficients except for the explicit \(\gamma\)-dependence; \(\omega_r(z)\) has degree \(n-r\) in \(z\), since \(D\) has degree \(n\). Examine the six terms in (4.14):

* Term 1 is \(-2\gamma\) times a constant, hence odd of degree \(1\).
* Term 2 has \(c_k(\gamma)\) odd of degree at most \(k+1\le j+1\le n\), hence odd of degree at most \(n\).
* In Term 3, \(f_m=\sum_{r=1}^{m-1}c_rc_{m-r}\) is even (product of two odd polynomials) and divisible by \(\gamma^2\); after division by \(\gamma\), \(f_m/\gamma\) is an odd polynomial of degree at most \(m+1\le n+1\).
* Term 4 is \(2\gamma\) times a constant, odd of degree \(1\).
* Term 5 is a sum of \(c_k(\gamma)\) times constants, odd of degree at most \(k+1\le n+1\).
* In Term 6, the expression inside the brackets has the form \(G(-\gamma)-G(\gamma)\), where \(G(\gamma)=\omega_r(b+\gamma)B_{r+1}(b+\gamma+1)\) is a polynomial of degree at most \((n-r)+(r+1)=n+1\); hence \(G(-\gamma)-G(\gamma)\) is odd of degree at most \(n+1\).

Thus \(a_n\) is odd and has degree at most \(n+1\). \(\square\)

### Corollary 5.2 (Explicit polynomials \(n\le11\))

Exact rational expansion of (4.14) gives
\[
\begin{aligned}
a_2&=\frac{\gamma(4\gamma^2-1)}6,\\
a_3&=0,\\
a_4&=\frac{\gamma(4\gamma^2-1)(28\gamma^2-33)}{2160},\\
a_5&=0,\\
a_6&=\frac{\gamma(4\gamma^2-1)(174\gamma^4-1017\gamma^2+955)}{453600},\\
a_7&=0,\\
a_8&=\frac{\gamma(4\gamma^2-1)(4656\gamma^6-74556\gamma^4+304600\gamma^2-262185)}{762048000},\\
a_9&=0,\\
a_{10}&=\frac{\gamma(4\gamma^2-1)(9236\gamma^8-311180\gamma^6+3236824\gamma^4-11339733\gamma^2+9322110)}{150885504000},\\
a_{11}&=0.
\end{aligned}
\tag{5.1}
\]
The cases \(n=2,4,6,8\) coincide exactly with the polynomials listed as a numerical observation in `smy4wuytj_m8` §9; the cases \(n=3,5,7\) prove the observed vanishing; \(n=10\) and the vanishing at \(n=9,11\) are new computations from the theorem. For the even cases listed, \(a_n(1/2)=0\), i.e. \(4\gamma^2-1\) divides \(a_n\); this is an exact consequence of (4.14) in these cases.

**Proof.** Substitute the explicit \(Q_n,D_n,\omega_r,c_k\) into (4.14) and simplify over \(\mathbb Q\); this is exactly what `verify.py` performs with sympy. \(\square\)

### Corollary 5.3 (Recovery of the archived open identity)

In particular, for every \(n\ge2\) and every \(0<\gamma<n/2\),
\[
\log\det\nolimits_\zeta P_{2\gamma}
=\mathcal B_n'(0;\tfrac n2+\gamma)-\mathcal B_n'(0;\tfrac n2-\gamma)+a_n(\gamma),
\]
which is the identity stated as a numerical observation in `smy4wuytj_m8` (9.4), now proved with the explicit rational polynomial \(a_n\) of (4.14). For \(n=2\) and arbitrary \(0<\gamma<1\), for instance,
\[
\log\det\nolimits_\zeta P_{2\gamma}
=\mathcal B_2'(0;1+\gamma)-\mathcal B_2'(0;1-\gamma)
+\frac{\gamma(4\gamma^2-1)}6.
\]

---

## 6. Scope and limitations

* **Proved unconditionally:** the identity (4.13)--(4.14) for all \(n\ge2\) and all real \(0<\gamma<n/2\), based on the archived exact formula for \(\zeta_{n,\gamma}'(0)\) and standard properties of the Hurwitz zeta, Gamma and Bernoulli functions.
* **Round sphere only:** as in the archived reports, the spectral input (1.1) is the round-sphere spectrum of fractional GJMS operators. No general-manifold multiplicative anomaly is claimed.
* **Explicit values:** Corollary 5.2 is verified exactly for \(n\le11\). We do not claim a general proof that \(a_n\equiv0\) for all odd \(n\), nor a general divisibility \(4\gamma^2-1\mid a_n\) for all even \(n\), beyond the exact computations listed (and their algebraic verification).
* **Not reproved:** the geometric construction of \(P_{2\gamma}\), the analytic continuation and poles of \(\zeta_{n,\gamma}\), and the archived exact formula (1.16) are imported from the archived reports; all other steps (constant-term lemmas, finite identity, anomaly formula) are proved here.
* No literature-priority claim is made.

---

## 7. Deterministic verification

`verify.py` uses only sympy (exact rational algebra) and mpmath (fixed high precision, 60--70 decimal digits). It performs 242 checks, including:

1. multiplicity polynomials \(Q_n\), difference equations for \(D_n\), and the \(\omega_r\) polynomial identities for \(n=2,\ldots,10\);
2. the closed formula \(\operatorname{CT}_L\zeta_H'(-j,L+c)=\mathcal H_jB_{j+1}(c)/(j+1)\) for \(j=0,\ldots,8\);
3. the elementary constant-term identities (2.1)--(2.3) and Hurwitz values (1.6);
4. the exact finite identity (3.3) numerically for \(n=2,4,6\), \(\gamma=1/3,1/4\), \(L=0,5,17\);
5. exact symbolic computation of \(a_n\) from (4.14) for \(n=2,\ldots,11\), comparison with the archived polynomials for \(n=2,4,6,8\), exact vanishing for odd \(n=3,5,7,9,11\), and the parity/degree bounds;
6. an independent high-precision numerical check of \(\log\det_\zeta P_{2\gamma}-\big[\mathcal B_n'(0;b+\gamma)-\mathcal B_n'(0;b-\gamma)\big]=a_n(\gamma)\) for \(n=2,4,6\) and three rational \(\gamma\)'s, using the archived formula (1.16) for \(\log\det\) and direct Hurwitz-zeta derivatives for \(\mathcal B_n'\), with discrepancies below \(10^{-34}\);
7. a numerical check of \(\mathcal B_n'(0;z)=\sum_r\omega_r(z)\zeta_H'(-r,z)\).

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED (242 checks)`.

---

## References

* Archived reports `results/fractional_qseries_modular_findings/swarm_smy4v4gqj_m8/report.md` and `results/fractional_qseries_modular_findings_ii/swarm_smy4wuytj_m8/report.md` (and their `sources.md`, `verify.py`, `verify_output.txt`).
* NIST Digital Library of Mathematical Functions, §§5.11 (Gamma function), 25.11 (Hurwitz zeta function), 24.4 (Bernoulli polynomials).
