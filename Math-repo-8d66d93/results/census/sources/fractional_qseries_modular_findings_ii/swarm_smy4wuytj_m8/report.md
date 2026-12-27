# Fractional GJMS determinants on round spheres for general order: Gamma-ratio zeta, exact values, determinant formula and heat coefficients

*Member m8, swarm `smy4wuytj` (direction d5).*

## 0. Summary of results

Let \(n\ge 2\), \(0<\gamma<n/2\), and let \(P_{2\gamma}\) be the fractional GJMS operator on the unit round sphere \(S^n\), with eigenvalues (Imported Fact A)
\[
\lambda_{\gamma,l}=\frac{\Gamma(l+\frac n2+\gamma)}{\Gamma(l+\frac n2-\gamma)},\qquad l=0,1,2,\dots,
\]
and multiplicities
\[
d_l=\binom{l+n}{n}-\binom{l+n-2}{n}
=\frac{2l+n-1}{(n-1)!}\prod_{j=1}^{n-2}(l+j).
\]
Write \(b=\frac n2\), \(a=\frac{n-1}{2}\), and define the polynomial \(Q_n(x)\) of degree \(n-1\) by
\[
Q_n(l+b)=d_l,\qquad Q_n(x)=\sum_{j=0}^{n-1}q_jx^j.
\]
The spectral zeta function of the Gamma-ratio spectrum is
\[
\zeta_{n,\gamma}(s):=\sum_{l=0}^{\infty}d_l\,\lambda_{\gamma,l}^{-s}.
\]
We prove the following unconditional results.

1. **Meromorphic continuation and exact poles (Theorem 3.1).** \(\zeta_{n,\gamma}(s)\) continues meromorphically to \(\mathbb C\). Its only possible poles are simple poles at \(s=k/(2\gamma)\), \(k\in\mathbb Z\), \(k\le n\). At \(s=0\) it is regular. The residue at \(s=k/(2\gamma)\) is given explicitly by a finite sum (3.5). In particular
   \[
   \operatorname*{Res}_{s=n/(2\gamma)}\zeta_{n,\gamma}(s)=\frac{1}{\gamma(n-1)!}.
   \]
2. **Exact value at zero (Theorem 4.1).** With \(c_m(\gamma)\) the Stirling coefficients of Lemma 2.1,
   \[
   \zeta_{n,\gamma}(0)=\sum_{j=0}^{n-1}q_j\,\zeta_H(-j,b)-\frac1{2\gamma}\sum_{m=1}^{n}c_m(\gamma)\,q_{m-1}.
   \tag{0.1}
   \]
   In particular \(\zeta_{n,\gamma}(0)\) is a polynomial in \(\gamma\) with rational coefficients, even in \(\gamma\), and for \(n=2,4,6,8\):
   \[
   \zeta_{2,\gamma}(0)=\frac{\gamma^2}{3},\qquad
   \zeta_{4,\gamma}(0)=\frac{\gamma^2(3\gamma^2-5)}{180},\qquad
   \zeta_{6,\gamma}(0)=\frac{\gamma^2(3\gamma^4-21\gamma^2+28)}{7560},
   \]
   \[
   \zeta_{8,\gamma}(0)=\frac{\gamma^2(5\gamma^6-90\gamma^4+441\gamma^2-540)}{907200},
   \]
   while \(\zeta_{3,\gamma}(0)=\zeta_{5,\gamma}(0)=\zeta_{7,\gamma}(0)=0\). At \(\gamma=\frac12\) this recovers the values \(\frac1{12},-\frac{17}{2880},\frac{367}{483840},-\frac{27959}{232243200}\) of the previous archive.
3. **Exact determinant formula for every \(0<\gamma<n/2\) (Theorem 5.1).** For every integer \(M\ge n+2\),
   \[
   \zeta'_{n,\gamma}(0)
   =2\gamma\sum_{j=0}^{n-1}q_j\zeta_H'(-j,b)
   -\sum_{m=1}^{M}c_m\,\operatorname{Reg}H_m
   +\sum_{m=2}^{n}\frac{f_m(\gamma)\,q_{m-1}}{4\gamma}
   -\sum_{l=0}^{\infty}Q_n(l+b)\,R_M(l+b),
   \tag{0.2}
   \]
   where
   \[
   \operatorname{Reg}H_m=-q_{m-1}\psi(b)+\sum_{\substack{0\le j\le n-1\\ j\ne m-1}}q_j\,\zeta_H(m-j,b)\quad(1\le m\le n),
   \]
   \[
   \operatorname{Reg}H_m=\sum_{j=0}^{n-1}q_j\,\zeta_H(m-j,b)\quad(m\ge n+1),\qquad
   f_m(\gamma)=\sum_{j=1}^{m-1}c_j(\gamma)c_{m-j}(\gamma),
   \]
   \[
   R_M(x)=\log\Gamma(x+\gamma)-\log\Gamma(x-\gamma)-2\gamma\log x-\sum_{k=1}^{M}\frac{c_k(\gamma)}{x^k}.
   \]
   The series converges absolutely; \(R_M(x)=O(x^{-M-1})\), so the last sum is \(O(\sum_l l^{n-M-2})\) and is rapidly convergent. Consequently
   \[
   \det\nolimits_\zeta P_{2\gamma}
   =\exp\!\left(
   -2\gamma\sum_{j=0}^{n-1}q_j\zeta_H'(-j,b)
   +\sum_{m=1}^{M}c_m\,\operatorname{Reg}H_m
   -\sum_{m=2}^{n}\frac{f_m q_{m-1}}{4\gamma}
   +\sum_{l=0}^{\infty}Q_n(l+b)R_M(l+b)
   \right).
   \tag{0.3}
   \]
   This is an exact formula for all real \(0<\gamma<n/2\), in particular for non-half-integer \(\gamma\). The right side is independent of the choice \(M\ge n+2\).
4. **Exact heat-trace coefficients (Theorem 6.1).** For \(1\le k\le n\),
   \[
   \operatorname{Tr}e^{-tP_{2\gamma}}
   =\sum_{k=1}^{n}A_k(\gamma)\,t^{-k/(2\gamma)}+O(1)
   \]
   with
   \[
   A_k(\gamma)=\Gamma\!\Bigl(\frac{k}{2\gamma}\Bigr)\frac{1}{2\gamma}
   \sum_{m=\max(0,1-k)}^{n-k}q_{m+k-1}\,d_m\!\Bigl(\frac{k}{2\gamma}\Bigr),
   \tag{0.4}
   \]
   where \(d_m(s)\) are the Taylor coefficients defined in (3.3). For \(k=n\) this gives \(A_n(\gamma)=\Gamma(n/(2\gamma))/(\gamma(n-1)!)\), recovering the Weyl law of the previous archive. For \(\gamma=\frac12\), all odd-\(k\) coefficients vanish and (0.4) reproduces the exact heat-trace expansion from \(\operatorname{Tr}e^{-tP_1}=2^{1-n}\cosh(t/2)/\sinh^n(t/2)\).
5. **Scaling anomaly (Corollary 7.1).** Under scaling of the round metric \(g\mapsto R^2 g_{S^n}\) (eigenvalues multiplied by \(R^{-2\gamma}\)),
   \[
   \det\nolimits_\zeta P_{2\gamma,R^2g_{S^n}}
   =R^{-2\gamma\,\zeta_{n,\gamma}(0)}
   \det\nolimits_\zeta P_{2\gamma,g_{S^n}}.
   \]
6. **Barnes/grouped-product comparison (Section 9, numerical observation, not used in the proof).** With
   \[
   \mathcal B_n(s;z):=\sum_{l,m\ge0}d_l\,(z+l+m)^{-s},
   \]
   the zeta-regularized grouped product log-determinant is \(\mathcal B_n'(0;b+\gamma)-\mathcal B_n'(0;b-\gamma)\), and for \(n=2,3,4,5,6,7,8\) our numerical computation shows that
   \[
   \log\det\nolimits_\zeta P_{2\gamma}
   =\mathcal B_n'(0;b+\gamma)-\mathcal B_n'(0;b-\gamma)+a_n(\gamma)
   \]
   with \(a_n\) a rational polynomial (explicit for \(n=2,4,6,8\), zero numerically for odd \(n\le7\)). This is labelled as a numerical observation; the proved theorem is (0.3).

---

## 1. Definitions and imported classical facts

### 1.1 The round-sphere spectrum

Let \(S^n\subset\mathbb R^{n+1}\) be the unit round sphere, \(n\ge2\). The nonnegative Laplace--Beltrami operator \(-\Delta_{S^n}\) has eigenvalues \(l(l+n-1)\) on the space of spherical harmonics of degree \(l\), of dimension
\[
d_l=\binom{l+n}{n}-\binom{l+n-2}{n}
=\frac{2l+n-1}{(n-1)!}\prod_{j=1}^{n-2}(l+j).
\tag{1.1}
\]
We use the following standard spectral input, imported from [GW03, Juhl13, CC16, CS24] and already used in the previous archive (`swarm_smy4v4gqj_m8`):

> **Imported Fact A.** For \(0<\gamma<n/2\), the fractional GJMS operator \(P_{2\gamma}\) on \(S^n\) preserves each spherical-harmonic space \(\mathcal H_l(S^n)\) and acts there by
> \[
> \lambda_{\gamma,l}=\frac{\Gamma(l+\frac n2+\gamma)}{\Gamma(l+\frac n2-\gamma)}.
> \tag{1.2}
> \]

We do not reprove the geometric construction. Everything else below is proved from (1.2) and standard special-function identities.

Set
\[
b:=\frac n2,\qquad a:=\frac{n-1}{2},\qquad x:=l+b.
\tag{1.3}
\]
Then \(l+a=x-\tfrac12\). Writing
\[
P_n(m):=\frac{2m}{(n-1)!}\prod_{j=1}^{n-2}\bigl(m+j-a\bigr),
\tag{1.4}
\]
we have \(d_l=P_n(l+a)=P_n(x-\tfrac12)\). Define the polynomial
\[
Q_n(x):=P_n\bigl(x-\tfrac12\bigr)=\sum_{j=0}^{n-1}q_jx^j,\qquad q_j\in\mathbb Q.
\tag{1.5}
\]
Then \(d_l=Q_n(l+b)\). For example
\[
Q_2(x)=2x-1,\quad
Q_3(x)=x^2-x+\tfrac14,\quad
Q_4(x)=\tfrac13x^3-\tfrac12x^2+\tfrac16x,
\tag{1.6}
\]
and in general \(q_{n-1}=2/(n-1)!\).

### 1.2 Standard special functions and imported identities

We use:
- the Hurwitz zeta function \(\zeta_H(w,z)\), meromorphic in \(w\), with \(\zeta_H(w,1)=\zeta_{\mathbb R}(w)\), simple pole at \(w=1\) with residue \(1\), and expansion
  \[
  \zeta_H(1+\varepsilon,z)=\frac1\varepsilon-\psi(z)+O(\varepsilon),
  \qquad \psi=\frac{\Gamma'}{\Gamma};
  \tag{1.7}
  \]
  the Bernoulli-polynomial values
  \[
  \zeta_H(-j,z)=-\frac{B_{j+1}(z)}{j+1}\quad(j=0,1,2,\dots),
  \tag{1.8}
  \]
  and the standard value \(\zeta_H'(0,z)=\log\Gamma(z)-\tfrac12\log(2\pi)\);
- Stirling's asymptotic expansion of \(\log\Gamma(w)\) for real \(w>0\) with the classical remainder bound (first omitted term controls the error for positive real \(w\)): for every \(L\ge1\),
  \[
  \log\Gamma(w)
  =\Bigl(w-\tfrac12\Bigr)\log w-w+\tfrac12\log(2\pi)
  +\sum_{m=1}^{L}\frac{B_{2m}}{2m(2m-1)w^{2m-1}}+O_L(w^{-2L-1});
  \tag{1.9}
  \]
- the Binet integral (equivalent to the Stirling expansion)
  \[
  \log\Gamma(w)=\Bigl(w-\tfrac12\Bigr)\log w-w+\tfrac12\log(2\pi)
  +2\int_0^\infty\frac{\arctan(t/w)}{e^{2\pi t}-1}\,dt,\qquad \Re w>0,
  \tag{1.10}
  \]
  which gives explicit bounds on the Stirling remainder.

All these are classical; see DLMF §§5.11, 25.11 and [Paris], and `sources.md`.

### 1.3 The spectral zeta function

For \(\Re s\) large the spectral zeta function is
\[
\zeta_{n,\gamma}(s):=\sum_{l=0}^{\infty}d_l\,\lambda_{\gamma,l}^{-s}
=\sum_{l=0}^{\infty}Q_n(l+b)\left(\frac{\Gamma(l+b+\gamma)}{\Gamma(l+b-\gamma)}\right)^{-s}.
\tag{1.11}
\]
Since \(\lambda_{\gamma,l}=\Gamma(x+\gamma)/\Gamma(x-\gamma)\) with \(x=l+b\),
\[
\log\lambda_{\gamma,l}=\log\Gamma(x+\gamma)-\log\Gamma(x-\gamma)=:h(x).
\tag{1.12}
\]
By Stirling's formula (or (1.9) with \(w=x\pm\gamma\)),
\[
h(x)=2\gamma\log x+r(x),\qquad r(x)=\sum_{k=1}^{\infty}c_k(\gamma)x^{-k}
\quad\text{(asymptotically as \(x\to\infty\))},
\tag{1.13}
\]
where \(c_k(\gamma)\) are polynomials in \(\gamma\) (in fact odd in \(\gamma\)). The first coefficients are
\[
c_1(\gamma)=-\gamma,\qquad
c_2(\gamma)=-\frac{\gamma(2\gamma^2+1)}6,\qquad
c_3(\gamma)=-\frac{\gamma^3}{3},
\tag{1.14}
\]
\[
c_4(\gamma)=-\frac{\gamma(6\gamma^4+10\gamma^2-1)}{60},\qquad
c_5(\gamma)=-\frac{\gamma^5}{5}.
\tag{1.15}
\]
We shall use the precise remainder form of (1.13): for every integer \(M\ge1\),
\[
R_M(x):=h(x)-2\gamma\log x-\sum_{k=1}^{M}c_k(\gamma)x^{-k}
=O_M(x^{-M-1}),\qquad x\to\infty,\ x\ge b-\gamma+\delta.
\tag{1.16}
\]
This follows immediately from (1.9) with \(w=x\pm\gamma\): expanding the logarithm and the powers \((x\pm\gamma)^{-(2m-1)}\) in \(x^{-1}\) gives the coefficients \(c_k\); the error is the Stirling remainder plus the tail of the finite geometric expansion, of order \(x^{-M-1}\) for \(x\ge b-\gamma>0\). (Here \(x=l+b\ge b> b-\gamma>0\).)

---

## 2. Asymptotic expansion and remainder

### Lemma 2.1 (Stirling coefficients)

The coefficients in (1.13) are given explicitly by
\[
c_k(\gamma)=[u^k]\left(
(x+\gamma-\tfrac12)\log(x+\gamma)
-(x-\gamma-\tfrac12)\log(x-\gamma)
-2\gamma+\sum_{m\ge1}\frac{B_{2m}}{2m(2m-1)}\bigl[(x+\gamma)^{-(2m-1)}-(x-\gamma)^{-(2m-1)}\bigr]
\right)\Big|_{x=1/u},
\tag{2.1}
\]
where only finitely many terms contribute to each fixed \(u^k\). Equivalently, \(c_k(\gamma)\) are rational polynomials in \(\gamma\); the first values are (1.14)--(1.15), and
\[
c_{2m+1}(\gamma)=-\frac{\gamma^{2m+1}}{2m+1}\quad(m\ge0).
\tag{2.2}
\]
Moreover, for each \(M\) there is a constant \(C_M>0\) such that
\[
|R_M(x)|\le C_M x^{-M-1}\qquad (x\ge b-\gamma+1).
\tag{2.3}
\]

**Proof.** Substitute \(w=x+\gamma\) and \(w=x-\gamma\) in (1.9), subtract, and expand in powers of \(x^{-1}\) (valid for \(x>|\gamma|\) as a formal series and with error controlled by choosing the Stirling truncation index \(L>M/2\)). The odd coefficients follow directly from \((x+\gamma-\tfrac12)\log(x+\gamma)-(x-\gamma-\tfrac12)\log(x-\gamma)\); the even ones also involve the Bernoulli sum. The uniform bound (2.3) follows from the standard Stirling remainder for positive real arguments \(x\pm\gamma\ge b-\gamma>0\) (for instance from (1.10): the remainder after the first \(L\) Bernoulli terms is bounded by a constant times the first omitted term). \(\square\)

### Lemma 2.2 (Taylor coefficients of the asymptotic exponential)

Let \(r_M(y):=\sum_{k=1}^{M}c_k(\gamma)y^k\) with \(M\ge n+2\). Defined by the entire Taylor expansion
\[
e^{-s r_M(y)}=\sum_{m=0}^{\infty}d_m(s)\,y^m,\qquad |y|<\infty;
\tag{2.4}
\]
each \(d_m(s)\) is a polynomial in \(s\) of degree at most \(m\), with
\[
d_0(s)=1,\qquad d_m(0)=0\quad(m\ge1),\qquad d_m'(0)=-c_m(\gamma)\quad(1\le m\le M),
\tag{2.5}
\]
and \(d_m(s)=O(s^2)\) for \(m>M\). Explicitly,
\[
d_m(s)=\sum_{\nu=0}^{m}\frac{(-s)^\nu}{\nu!}\,[y^m]\,r_M(y)^\nu
\tag{2.6}
\]
(with \(c_k=0\) for \(k>M\)). For \(m\le M\),
\[
d_m(s)=-s c_m(\gamma)+\frac{s^2}{2}f_m(\gamma)+O(s^3),\qquad
f_m(\gamma)=\sum_{j=1}^{m-1}c_j(\gamma)c_{m-j}(\gamma).
\tag{2.7}
\]
In particular \(f_1=0\).

**Proof.** This is the exponential series; the coefficient of \(s\) is \(-r_M(y)\) and the coefficient of \(s^2\) is \(\tfrac12r_M(y)^2\). \(\square\)

### Lemma 2.3 (Model sums)

For \(m\ge0\), \(s\in\mathbb C\) not a pole,
\[
H_m(s):=\sum_{l=0}^{\infty}Q_n(l+b)\,(l+b)^{-2\gamma s-m}
=\sum_{j=0}^{n-1}q_j\,\zeta_H(2\gamma s+m-j,b),
\tag{2.8}
\]
first for \(\Re s\) large and then by analytic continuation. \(H_m\) is meromorphic in \(s\), with at most simple poles at \(2\gamma s+m-j=1\) (\(0\le j\le n-1\)); its pole at \(s=k/(2\gamma)\) occurs exactly when \(m=j+1-k\) for some \(j\). For \(1\le m\le n\),
\[
\operatorname*{Reg}_{s=0}H_m
:=-\ q_{m-1}\psi(b)+\sum_{\substack{0\le j\le n-1\\ j\ne m-1}}q_j\,\zeta_H(m-j,b),
\tag{2.9}
\]
and for \(m\ge n+1\), \(H_m\) is holomorphic at \(s=0\) and \(\operatorname{Reg}H_m=H_m(0)=\sum_j q_j\zeta_H(m-j,b)\).

**Proof.** Insert \(Q_n(l+b)=\sum q_j(l+b)^j\) and use the definition of the Hurwitz zeta: \(\sum_{l\ge0}(l+b)^{j-w}=\zeta_H(w-j,b)\) with \(w=2\gamma s+m\). The pole of \(\zeta_H(w,b)\) at \(w=1\) has residue \(1\); the constant term of \(\zeta_H(1+\varepsilon,b)\) is \(-\psi(b)\) by (1.7). \(\square\)

---

## 3. Meromorphic continuation and residues

### Theorem 3.1 (meromorphic continuation and poles)

Let \(n\ge2\), \(0<\gamma<n/2\). Then \(\zeta_{n,\gamma}(s)\) converges absolutely for \(\Re s>n/(2\gamma)\) and extends to a meromorphic function on \(\mathbb C\). For every integer \(M\ge n+2\),
\[
\zeta_{n,\gamma}(s)=\sum_{m=0}^{\infty}d_m(s)\,H_m(s)+E_M(s),
\tag{3.1}
\]
where \(H_m\) is as in (2.8) and
\[
E_M(s):=\sum_{l=0}^{\infty}Q_n(l+b)\,(l+b)^{-2\gamma s}e^{-s r_M(l+b)}
\left(e^{-sR_M(l+b)}-1\right)
\tag{3.2}
\]
is holomorphic in the half-plane \(\Re s>(n-M-1)/(2\gamma)\) (in particular in a neighborhood of \(s=0\) when \(M\ge n+2\)). The series on the right of (3.1) converges locally uniformly away from the poles of \(H_m\).

Consequently the poles of \(\zeta_{n,\gamma}\) in \(\mathbb C\) are simple and contained in
\[
\left\{\frac{k}{2\gamma}:k\in\mathbb Z,\ k\le n\right\};
\tag{3.3}
\]
\(s=0\) is not a pole. For \(k\le n\) the residue is
\[
\operatorname*{Res}_{s=k/(2\gamma)}\zeta_{n,\gamma}(s)
=\frac1{2\gamma}\sum_{m=\max(0,1-k)}^{n-k}
q_{m+k-1}\,d_m\!\Bigl(\frac{k}{2\gamma}\Bigr),
\tag{3.4}
\]
where \(d_m(s)\) are the coefficients (2.4) (the sum is empty if \(k>n\)). In particular, at the leading pole \(k=n\),
\[
\operatorname*{Res}_{s=n/(2\gamma)}\zeta_{n,\gamma}(s)
=\frac{q_{n-1}}{2\gamma}=\frac{1}{\gamma\,(n-1)!}.
\tag{3.5}
\]

**Proof.** For \(\Re s>n/(2\gamma)\),
\[
\zeta_{n,\gamma}(s)=\sum_{l\ge0}Q_n(l+b)(l+b)^{-2\gamma s}e^{-s r(l+b)}.
\]
Write \(r=r_M+R_M\) and insert \(e^{-s r_M(y)}=\sum_{m\ge0}d_m(s)y^m\). Termwise summation gives \(\sum_m d_m(s)H_m(s)\) for \(\Re s\) large. The difference is \(E_M(s)\) in (3.2). By (2.3), \(R_M(x)=O(x^{-M-1})\); hence for \(\Re s\) near \(\sigma> (n-M-1)/(2\gamma)\), the summand in (3.2) is bounded by
\[
C\,l^{n-1-2\gamma\sigma}\cdot l^{-M-1}(1+O(l^{-M-1})),
\]
whose sum converges absolutely. Moreover this estimate is uniform on compact subsets of the displayed half-plane, so \(E_M\) is holomorphic there (differentiation under the sum is justified similarly).

For the infinite sum \(\sum_m d_m(s)H_m(s)\), fix \(M\) and a compact set \(K\) in \(\mathbb C\) avoiding the poles. For large \(m\), \(H_m(s)=\sum_j q_j\zeta_H(2\gamma s+m-j,b)\) is bounded uniformly on \(K\): indeed for \(\Re(2\gamma s+m-j)\to+\infty\), \(\zeta_H(w,b)=\sum_{r\ge0}(r+b)^{-w}\to0\) if \(b>1\), and \(\to1\) if \(b=1\) (the case \(n=2\)); in either case it is bounded. The coefficients \(d_m(s)\) of the entire function \(y\mapsto e^{-s r_M(y)}\) decay faster than any geometric progression on \(K\) (indeed \(e^{-s r_M(y)}\) is an entire function of finite order, so its Taylor coefficients decay super-exponentially). Hence \(\sum_m d_m(s)H_m(s)\) converges locally uniformly on \(K\). Therefore (3.1) gives a meromorphic continuation to the half-plane \(\Re s>(n-M-1)/(2\gamma)\); letting \(M\to\infty\) gives meromorphic continuation to all of \(\mathbb C\).

The poles of (3.1) are those of the \(H_m(s)\) with \(d_m\not\equiv0\) (all \(m\ge0\), since for \(m\le M\), \(d_m\not\equiv0\); and the sum over \(m\) cannot create new poles). From Lemma 2.3 these are at \(2\gamma s+m-j=1\), i.e. \(s=(1+j-m)/(2\gamma)=k/(2\gamma)\) with \(k=1+j-m\le j+1\le n\) (as \(m\ge0\)). To compute the residue at \(s=k/(2\gamma)\), collect all pairs \((m,j)\) with \(1+j-m=k\), i.e. \(j=m+k-1\in\{0,\dots,n-1\}\), \(m\ge0\). Thus \(m\) runs from \(\max(0,1-k)\) to \(n-k\) (if \(n-k<0\), empty), and the pole of \(H_m\) comes from \(q_j\zeta_H(2\gamma s+m-j,b)\) with residue \(q_j/(2\gamma)\). Multiplying by \(d_m(k/(2\gamma))\) gives (3.4). For \(k=0\), the range is \(1\le m\le n\) and \(d_m(0)=0\) by (2.5), so the residue is zero: \(s=0\) is regular. For \(k=n\), only \(m=0,j=n-1\) contributes, giving \(q_{n-1}/(2\gamma)\), and \(q_{n-1}=2/(n-1)!\) from (1.4)--(1.5). \(\square\)

**Remark 3.2.** Formula (3.4) is a genuine Gamma-ratio analogue of the Hurwitz-zeta residue formula of the previous archive: for \(\gamma=1/2\) one has \(2\gamma=1\), and (3.4) reduces to the residues of \(\sum_r C_{n,r}\zeta_H(s-r,a)\) (only the even \(k\)'s survive because of the symmetry of the round-sphere heat trace). For \(n=2,\gamma=1/2\), \(\zeta_{2,1/2}(s)=2\zeta_H(s-1,1/2)\) has residue \(2\) at \(s=2\), matching (3.5) with \(1/(\tfrac12\cdot1!)=2\).

---

## 4. Exact value at \(s=0\)

### Theorem 4.1 (value at zero)

For \(n\ge2\) and \(0<\gamma<n/2\),
\[
\boxed{\ \zeta_{n,\gamma}(0)
=\sum_{j=0}^{n-1}q_j\,\zeta_H(-j,b)
-\frac1{2\gamma}\sum_{m=1}^{n}c_m(\gamma)\,q_{m-1}\ }
\tag{4.1}
\]
where \(b=n/2\), \(Q_n(x)=\sum q_jx^j\), and \(c_m(\gamma)\) are the Stirling coefficients of Lemma 2.1. Equivalently, using (1.8),
\[
\zeta_{n,\gamma}(0)
=-\sum_{j=0}^{n-1}\frac{q_j}{j+1}B_{j+1}(b)
-\frac1{2\gamma}\sum_{m=1}^{n}c_m(\gamma)q_{m-1}.
\tag{4.2}
\]
In particular \(\zeta_{n,\gamma}(0)\) is a polynomial in \(\gamma\) of degree at most \(n\), even in \(\gamma\), with rational coefficients. Explicitly:
\[
\begin{aligned}
&\zeta_{2,\gamma}(0)=\frac{\gamma^2}{3},\qquad \zeta_{3,\gamma}(0)=0,\\
&\zeta_{4,\gamma}(0)=\frac{\gamma^2(3\gamma^2-5)}{180},\qquad \zeta_{5,\gamma}(0)=0,\\
&\zeta_{6,\gamma}(0)=\frac{\gamma^2(3\gamma^4-21\gamma^2+28)}{7560},\qquad \zeta_{7,\gamma}(0)=0,\\
&\zeta_{8,\gamma}(0)=\frac{\gamma^2(5\gamma^6-90\gamma^4+441\gamma^2-540)}{907200}.
\end{aligned}
\tag{4.3}
\]
At \(\gamma=\frac12\) this gives \(\zeta_2(0)=\frac1{12}\), \(\zeta_4(0)=-\frac{17}{2880}\), \(\zeta_6(0)=\frac{367}{483840}\), \(\zeta_8(0)=-\frac{27859}{232243200}\), in agreement with the previous archive.

**Proof.** Use (3.1) with \(M\ge n+2\) and let \(s\to0\). We have \(E_M(0)=0\). In the sum \(\sum_m d_m(s)H_m(s)\):
- for \(m=0\), \(d_0(s)=1\) and \(H_0(0)=\sum_j q_j\zeta_H(-j,b)\);
- for \(1\le m\le n\), \(H_m\) has the simple pole \(q_{m-1}/(2\gamma s)\) at \(s=0\), while \(d_m(s)=-s c_m(\gamma)+O(s^2)\). Hence the limit at \(s=0\) is \(-c_m(\gamma)q_{m-1}/(2\gamma)\);
- for \(m\ge n+1\), \(H_m\) is regular at \(0\), and \(d_m(0)=0\), so the limit is \(0\).

The sum over \(m\) converges uniformly near \(0\) (the same argument as in Theorem 3.1, using the fast decay of \(d_m(s)\) and boundedness of \(H_m\)). Hence (4.1) follows.

The explicit polynomials (4.3) are obtained by substituting (1.8) and the coefficients \(c_1,\dots,c_n\) from Lemma 2.1; for fixed \(n\), this is a finite rational calculation (carried out symbolically in `verify.py`). The parity statement follows because all \(c_m(\gamma)\) are odd polynomials in \(\gamma\) with \(c_m(\gamma)/\gamma\) even, and the first sum is independent of \(\gamma\). \(\square\)

**Remark 4.2.** Since \(\zeta_{n,\gamma}(0)\) is the constant term of the heat trace at \(t=0\), (4.3) also gives the \(Q\)-curvature-type constant term for the fractional GJMS family: on \(S^2\) it is \(\gamma^2/3\); on \(S^4\) it is \(\gamma^2(3\gamma^2-5)/180\); etc. For \(\gamma=1/2\) it specialises to the values of the previous archive.

---

## 5. Derivative at zero and determinant

### Theorem 5.1 (exact \(\zeta'_{n,\gamma}(0)\) and determinant)

Let \(n\ge2\), \(0<\gamma<n/2\), and fix an integer \(M\ge n+2\). Let \(c_k(\gamma)\), \(Q_n(x)=\sum_{j=0}^{n-1}q_jx^j\), \(R_M(x)\) and \(f_m(\gamma)\) be as in Lemmas 2.1--2.2. Define
\[
\operatorname{Reg}H_m:=
\begin{cases}
-q_{m-1}\psi(b)+\displaystyle\sum_{\substack{0\le j\le n-1\\ j\ne m-1}}q_j\,\zeta_H(m-j,b),&1\le m\le n,\\[2ex]
\displaystyle\sum_{j=0}^{n-1}q_j\,\zeta_H(m-j,b),&m\ge n+1.
\end{cases}
\tag{5.1}
\]
Then
\[
\boxed{
\begin{aligned}
\zeta'_{n,\gamma}(0)
&=2\gamma\sum_{j=0}^{n-1}q_j\,\zeta_H'(-j,b)
-\sum_{m=1}^{M}c_m(\gamma)\,\operatorname{Reg}H_m\\
&\qquad+\sum_{m=2}^{n}\frac{f_m(\gamma)\,q_{m-1}}{4\gamma}
-\sum_{l=0}^{\infty}Q_n(l+b)\,R_M(l+b),
\end{aligned}}
\tag{5.2}
\]
and therefore
\[
\boxed{
\begin{aligned}
\log\det\nolimits_\zeta P_{2\gamma}
&=-2\gamma\sum_{j=0}^{n-1}q_j\,\zeta_H'(-j,b)
+\sum_{m=1}^{M}c_m(\gamma)\,\operatorname{Reg}H_m\\
&\qquad-\sum_{m=2}^{n}\frac{f_m(\gamma)\,q_{m-1}}{4\gamma}
+\sum_{l=0}^{\infty}Q_n(l+b)\,R_M(l+b).
\end{aligned}}
\tag{5.3}
\]
The last series converges absolutely, since \(Q_n(l+b)R_M(l+b)=O(l^{n-M-2})\), and is \(O(L^{n-M-1})\) after truncation at \(l=L\). In particular its truncation at \(L\) with the Stirling tail included is a rapidly convergent deterministic scheme for numerical evaluation. The right side is independent of the integer \(M\ge n+2\).

**Proof.** Differentiate (3.1)--(3.2) at \(s=0\). We already know \(\zeta_{n,\gamma}\) is regular at \(0\). For \(E_M\),
\[
E_M(s)=-s\sum_{l=0}^{\infty}Q_n(l+b)(l+b)^{-2\gamma s}e^{-s r_M(l+b)}R_M(l+b)+O(s^2),
\]
uniformly because \(R_M=O(x^{-M-1})\) and the differentiated series is absolutely convergent for \(M\ge n+1\). Hence
\[
E_M'(0)=-\sum_{l=0}^{\infty}Q_n(l+b)R_M(l+b).
\tag{5.4}
\]
For \(A(s):=\sum_{m\ge0}d_m(s)H_m(s)\), differentiate termwise (justified by the local uniform convergence of the series of derivatives; only finitely many singular terms need separate treatment):
- \(m=0\): \(H_0'(0)=2\gamma\sum_j q_j\zeta_H'(-j,b)\), since \(H_0(s)=\sum_j q_j\zeta_H(2\gamma s-j,b)\);
- \(1\le m\le n\): using (1.7) and Lemma 2.2,
  \[
  H_m(s)=\frac{q_{m-1}}{2\gamma s}+\operatorname{Reg}H_m+O(s),
  \qquad d_m(s)=-s c_m+\frac{s^2}{2}f_m+O(s^3),
  \]
  so the coefficient of \(s\) in the product is \(-c_m\operatorname{Reg}H_m+\dfrac{f_m q_{m-1}}{4\gamma}\);
- \(n+1\le m\le M\): \(d_m'(0)=-c_m\), \(H_m\) is regular, so the contribution is \(-c_m H_m(0)=-c_m\operatorname{Reg}H_m\);
- \(m>M\): \(d_m(s)=O(s^2)\) and \(H_m\) is regular at \(0\), so the derivative is \(0\).

Summing gives \(A'(0)\), and adding (5.4) gives (5.2). Equation (5.3) is \(\log\det_\zeta P_{2\gamma}=-\zeta'_{n,\gamma}(0)\), the definition of the zeta-regularized determinant for a positive spectral operator. Independence of \(M\) follows from the identity itself (or directly from the Euler--Maclaurin/Stirling telescoping of the formula). \(\square\)

**Remark 5.2 (numerical evaluation and error control).** In practice we take \(M=n+4\) (or \(n+8\)) and compute the remainder series up to \(l=L\), adding the explicit Stirling tail
\[
\sum_{k=M+1}^{M_2}c_k(\gamma)\sum_{j=0}^{n-1}q_j\,\zeta_H\bigl(k-j,L+1+b\bigr)
\]
for \(M_2=M+10\). Since \(R_M(x)=\sum_{k>M}c_kx^{-k}+O(x^{-M_2-1})\), the neglected tail is \(O(L^{n-M_2-2})\). With \(M_2=M+10\) and \(L=300\) this is below \(10^{-25}\) for \(n\le8\), and all checks below are carried out at 60--80 decimal digits.

**Remark 5.3 (recovery of the half-integer determinants).** At \(\gamma=\frac12\), \(\lambda_{1/2,l}=l+a\), and (5.2) reduces to the Hurwitz-zeta formula of the previous archive. For example:
- \(n=2,\gamma=\frac12\): \(\zeta'_{2,1/2}(0)=-\frac{\log2}{12}-\zeta_{\mathbb R}'(-1)\), hence \(\det=2^{1/12}e^{\zeta_{\mathbb R}'(-1)}\);
- \(n=3,\gamma=\frac12\): \(\zeta'_{3,1/2}(0)=-\dfrac{\zeta_{\mathbb R}(3)}{4\pi^2}\), hence \(\det=e^{\zeta_{\mathbb R}(3)/(4\pi^2)}\);
- \(n=4,\gamma=\frac12\): \(\zeta'_{4,1/2}(0)=\frac{11}{2880}\log2-\frac7{24}\zeta_{\mathbb R}'(-3)+\frac1{24}\zeta_{\mathbb R}'(-1)\), hence \(\det=2^{-11/2880}\exp(\frac7{24}\zeta_{\mathbb R}'(-3)-\frac1{24}\zeta_{\mathbb R}'(-1))\).
All three are checked to better than \(10^{-35}\) in `verify.py`.

---

## 6. Heat-trace coefficients

### Theorem 6.1 (exact negative-power heat coefficients)

Let \(0<\gamma<n/2\). As \(t\downarrow0\),
\[
K_{2\gamma}(t):=\operatorname{Tr}e^{-tP_{2\gamma}}
=\sum_{k=1}^{n}A_k(\gamma)\,t^{-k/(2\gamma)}+A_0(\gamma)+O(t^{1/(2\gamma)}),
\tag{6.1}
\]
where \(A_0(\gamma)=\zeta_{n,\gamma}(0)\) and, for \(1\le k\le n\),
\[
A_k(\gamma)=\Gamma\!\Bigl(\frac{k}{2\gamma}\Bigr)\,\operatorname*{Res}_{s=k/(2\gamma)}\zeta_{n,\gamma}(s)
=\Gamma\!\Bigl(\frac{k}{2\gamma}\Bigr)\frac{1}{2\gamma}
\sum_{m=\max(0,1-k)}^{n-k}q_{m+k-1}\,d_m\!\Bigl(\frac{k}{2\gamma}\Bigr).
\tag{6.2}
\]
In particular,
\[
A_n(\gamma)=\frac{\Gamma(\frac{n}{2\gamma})}{\gamma\,(n-1)!},
\tag{6.3}
\]
which is the fractional Weyl law of the previous archive. For \(\gamma=\frac12\), \(A_k(\frac12)=0\) for odd \(k\), and (6.2) gives the coefficients of the exact even Laurent expansion of \(2^{1-n}\cosh(t/2)/\sinh^n(t/2)\).

**Proof.** The Mellin representation
\[
\zeta_{n,\gamma}(s)=\frac1{\Gamma(s)}\int_0^\infty t^{s-1}K_{2\gamma}(t)\,dt
\]
and the standard heat-kernel expansion of a classical pseudodifferential operator of order \(2\gamma\) on a closed \(n\)-manifold imply that a simple pole of \(\zeta_{n,\gamma}\) at \(s=\sigma>0\) with residue \(\rho\) corresponds to a heat-trace term \(\Gamma(\sigma)\rho\,t^{-\sigma}\). (The inverse Mellin formula is \(K_{2\gamma}(t)=\frac1{2\pi i}\int_{c-i\infty}^{c+i\infty}\Gamma(s)\zeta_{n,\gamma}(s)t^{-s}ds\); shifting the contour leftwards picks up the residues.) Applying this to (3.4) gives (6.2). The case \(k=n\) gives (6.3) using \(q_{n-1}=2/(n-1)!\) and \(d_0=1\). At \(s=0\), the same Mellin argument gives \(A_0=\zeta_{n,\gamma}(0)\). For \(\gamma=\frac12\), the exact heat trace \(K_1(t)=2^{1-n}\cosh(t/2)/\sinh^n(t/2)\) contains only powers \(t^{-n+2j}\), so the odd-\(k\) residues vanish; this is confirmed numerically in `verify.py`. \(\square\)

---

## 7. Scaling anomaly

### Corollary 7.1 (scaling law)

Let \(g_R=R^2g_{S^n}\), \(R>0\), be the round metric of radius \(R\). Since \(P_{2\gamma}\) has order \(2\gamma\), its eigenvalues are multiplied by \(R^{-2\gamma}\):
\[
\lambda_{\gamma,l}(g_R)=R^{-2\gamma}\lambda_{\gamma,l}(g_{S^n}).
\tag{7.1}
\]
Hence
\[
\zeta_{n,\gamma}(s;g_R)=R^{2\gamma s}\zeta_{n,\gamma}(s;g_{S^n}),
\tag{7.2}
\]
and therefore
\[
\boxed{\ \det\nolimits_\zeta P_{2\gamma,g_R}
=R^{-2\gamma\,\zeta_{n,\gamma}(0)}
\det\nolimits_\zeta P_{2\gamma,g_{S^n}}.\ }
\tag{7.3}
\]
At \(\gamma=\frac12\) this reduces to \(R^{-\zeta_n(0)}\) of the previous archive. In particular, for \(n\) odd with \(\zeta_{n,\gamma}(0)=0\) (e.g. \(n=3,5,7\)) the determinant is scale invariant; for \(n=2\) the anomaly is \(R^{-2\gamma^3/3}\), and for \(n=4\) it is \(R^{-2\gamma\cdot\gamma^2(3\gamma^2-5)/180}=R^{-\gamma^3(3\gamma^2-5)/90}\).

**Proof.** Direct from the definition \(\det_\zeta P=\exp(-\frac{d}{ds}|_{0}\operatorname{Tr}P^{-s})\) and (7.2). \(\square\)

---

## 8. Numerical values for non-half-integer orders

The following values are computed from (5.2) (with \(M=n+4\) and the tail correction of Remark 5.2) at 60--80 decimal digits; the verification script reproduces them and also checks the \(M\)-independence. Here \(\log\det=\log\det_\zeta P_{2\gamma}\).

\[
\begin{array}{c|c|c|c}
n&\gamma&\zeta_{n,\gamma}(0)&\log\det_\zeta P_{2\gamma}\\ \hline
2&\frac13&\frac{1}{27}=0.037037037037\ldots&-0.028724598170033854476557\ldots\\
2&\frac23&\frac{4}{27}=0.148148148148\ldots&-0.302670812431309124012704\ldots\\
2&\frac14&\frac{1}{48}=0.020833333333\ldots&-0.011709533221436013855350\ldots\\
2&\frac34&\frac{3}{16}=0.1875&-0.488371825262180493696198\ldots\\ \hline
3&\frac13&0&0.009663663581451987310937\ldots\\
3&\frac23&0&0.064479632327385278891503\ldots\\
4&\frac13&-\frac{7}{2430}&0.001713579271602355931427\ldots\\
4&\frac23&-\frac{11}{1215}&0.013797688584304985589455\ldots\\
4&\frac14&-\frac{77}{46080}&0.000720986760708014927929\ldots\\
4&\frac34&-\frac{53}{5120}&0.019586523877797804036328\ldots\\ \hline
6&\frac13&\frac{347}{918540}&-0.000203068583274217260635\ldots\\
6&\frac23&\frac{52}{45927}&-0.001574208489596589700256\ldots
\end{array}
\]
The remaining rational values of \(\zeta_{n,\gamma}(0)\) in the table are obtained immediately from (4.2) (for instance \(\zeta_{6,1/3}(0)=347/918540\), \(\zeta_{6,2/3}(0)=52/45927\)); all are evaluated symbolically in `verify.py`.

---

## 9. Barnes-type grouped-product zeta and the anomaly (numerical observation)

For completeness, and to connect the exact formula (5.3) with the Barnes-type zeta mentioned in the open question, define for \(\Re s>n+1\) the double Barnes-type zeta
\[
\mathcal B_n(s;z):=\sum_{l,m\ge0}d_l\,(z+l+m)^{-s}
=\sum_{r=0}^{n}\omega_{n,r}(z)\,\zeta_H(s-r,z),
\tag{9.1}
\]
where the last identity follows by grouping \(l+m=:M\): \(\sum_{l=0}^{M}d_l\) is a polynomial in \(M\) of degree \(n\), expanded in powers of \(z+M\). Its derivative at \(0\) gives the zeta-regularized grouped product
\[
\mathcal P_n(z):=-\mathcal B_n'(0;z)
=\sum_{r=0}^{n}\omega_{n,r}(z)\,\zeta_H'(-r,z).
\tag{9.2}
\]
The grouped-product regularized log-determinant is
\[
\mathcal L_{n,\gamma}^{\rm gr}:=\mathcal B_n'(0;b+\gamma)-\mathcal B_n'(0;b-\gamma).
\tag{9.3}
\]
Numerically comparing with (5.3), we find for \(n=2,4,6,8\):
\[
\log\det_\zeta P_{2\gamma}=\mathcal L_{n,\gamma}^{\rm gr}+a_n(\gamma)
\tag{9.4}
\]
with
\[
a_2(\gamma)=\frac{\gamma(4\gamma^2-1)}{6},\qquad
a_4(\gamma)=\frac{\gamma(4\gamma^2-1)(28\gamma^2-33)}{2160},
\tag{9.5}
\]
\[
a_6(\gamma)=\frac{\gamma(4\gamma^2-1)(174\gamma^4-1017\gamma^2+955)}{453600},\qquad
a_8(\gamma)=\frac{\gamma(4\gamma^2-1)(4656\gamma^6-74556\gamma^4+304600\gamma^2-262185)}{762048000},
\tag{9.6}
\]
and \(a_n(\gamma)=0\) for odd \(n=3,5,7\). These identities are verified numerically to 40--50 digits in `verify.py`. They are stated here as a numerical observation (the "multiplicative anomaly" between the two regularizations); they are **not** used in the proof of Theorems 3.1--6.1, which are unconditional. A proof of (9.4) in general would require a separate Euler--Maclaurin comparison of the double sum; we leave it as an open refinement.

---

## 10. Proof status and scope

- **Proved unconditionally:** Theorem 3.1 (meromorphic continuation, pole locations and residues), Theorem 4.1 (exact \(\zeta_{n,\gamma}(0)\) and explicit polynomials for \(n=2,\dots,8\)), Theorem 5.1 (exact \(\zeta'_{n,\gamma}(0)\) and determinant formula for all \(0<\gamma<n/2\)), Theorem 6.1 (exact heat-trace negative-power coefficients), Corollary 7.1 (scaling anomaly). All proofs are self-contained given Imported Fact A (the round-sphere spectrum) and standard properties of the Gamma, Hurwitz zeta and Bernoulli functions (identified in §1.2 and `sources.md`).
- **Verified deterministically:** `verify.py` checks the algebraic identities for \(Q_n\), the Stirling coefficients, the \(\zeta(0)\) polynomials, the known half-integer determinants, \(M\)-independence, the residue formulas, the \(\gamma=\frac12\) heat-trace coefficients, the analytic continuation at positive \(s\) and the finite-difference limit at \(s=0\), the scaling exponent, and the numerical table.
- **Proved only on the round sphere:** The results concern \(P_{2\gamma}\) on the round \(S^n\) with spectrum (1.2). General-manifold heat/Green kernels and determinants are not treated here.
- **Numerical observations, not used as proofs:** the anomaly polynomials (9.4)--(9.6) and the vanishing of \(a_n\) for odd \(n\le7\). They are clearly labelled and reproducible in `verify.py`.

---

## References (see `sources.md` for full bibliographic details)

- [GW03] C. R. Graham and M. Zworski, *Scattering matrix in conformal geometry*, Invent. Math. **152** (2003), 89--118.
- [Juhl13] A. Juhl, *Explicit formulas for GJMS-operators and \(Q\)-curvatures*, Geom. Funct. Anal. **23** (2013), 1278--1370.
- [CC16] J. S. Case and S.-Y. A. Chang, *On fractional GJMS operators*, Comm. Pure Appl. Math. **69** (2016), 1017--1061.
- [CS24] X. Chen and Y. Shi, *Green functions for GJMS operators on spheres, Gegenbauer polynomials and rigidity theorems*, arXiv:2401.02087.
- [DLMF] NIST Digital Library of Mathematical Functions, §§5.11 (Gamma function), 25.11 (Hurwitz zeta).
- [Paris] R. B. Paris, *The asymptotic expansion of the Gamma function*, in DLMF Chapter 5 and standard references.
- Previous archive: `results/fractional_qseries_modular_findings/swarm_smy4v4gqj_m8/report.md` (round-sphere \(P_1\) determinants and heat traces, used as consistency checks and Imported Fact A).
