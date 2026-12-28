# Proof of the Barnes-grouped multiplicative anomaly identity for fractional GJMS determinants on round spheres

**Member:** `m1` (swarm `smy5a3jpa`, direction `d2`).
**Topic:** exact resolution of the open refinement (9.4) of archived report
`results/fractional_qseries_modular_findings_ii/swarm_smy4wuytj_m8/report.md`
(the "multiplicative anomaly" between the Gamma-ratio spectral determinant of the
fractional GJMS operator on \(S^n\) and the Barnes-type grouped product).

All statements below are unconditional under the archived definitions and under
the standard Hurwitz-zeta asymptotics quoted in §1. No literature-priority claim
is made.

---

## 0. Summary of the result

Let \(n\ge2\), \(b=n/2\), \(a=(n-1)/2\). Let
\[
d_l:=\binom{l+n}{n}-\binom{l+n-2}{n}
   =\frac{2l+n-1}{(n-1)!}\prod_{j=1}^{n-2}(l+j),\qquad l\in\mathbb Z_{\ge0},
\tag{0.1}
\]
and let \(Q_n(x)=\sum_{r=0}^{n-1}q_r x^r\in\mathbb Q[x]\) be the polynomial defined by
\[
d_l=Q_n(l+b),\qquad q_{n-1}=\frac{2}{(n-1)!}.
\tag{0.2}
\]
For \(0<\gamma<n/2\), let
\[
\lambda_{\gamma,l}:=\frac{\Gamma(l+b+\gamma)}{\Gamma(l+b-\gamma)},\qquad
\zeta_{n,\gamma}(s):=\sum_{l=0}^{\infty}d_l\,\lambda_{\gamma,l}^{-s}.
\tag{0.3}
\]
The zeta-regularised determinant of the fractional GJMS operator \(P_{2\gamma}\)
on the round \(S^n\) is
\[
\log\det\nolimits_{\zeta}P_{2\gamma}:= -\zeta'_{n,\gamma}(0).
\tag{0.4}
\]
The archived report `swarm_smy4wuytj_m8` (Theorem 5.1, formula (5.2)) gives an exact
convergent formula for \(\zeta'_{n,\gamma}(0)\). In its §9 it introduces the
Barnes-type grouped zeta
\[
\mathcal B_n(s;z):=\sum_{l,m\ge0}d_l\,(z+l+m)^{-s}
=\sum_{r=0}^{n}\omega_{n,r}(z)\,\zeta_H(s-r,z),
\tag{0.5}
\]
and the grouped-product regularised log-determinant
\[
\mathcal L_{n,\gamma}^{\mathrm{gr}}
:=\mathcal B_n'(0;b+\gamma)-\mathcal B_n'(0;b-\gamma),
\tag{0.6}
\]
where \(\zeta_H(s,z)\) is the Hurwitz zeta function, and states numerically, for
\(n=2,4,6,8\), that
\[
\log\det\nolimits_\zeta P_{2\gamma}
=\mathcal L_{n,\gamma}^{\mathrm{gr}}+a_n(\gamma)
\tag{0.7}
\]
with rational polynomials \(a_2,a_4,a_6,a_8\) (archived (9.5)–(9.6)) and
\(a_n=0\) for odd \(n=3,5,7\). It explicitly says that “a proof of (9.4) in general
would require a separate Euler–Maclaurin comparison of the double sum; we leave
it as an open refinement.”

**Theorem 1 (resolution of the open refinement).** For every integer \(n\ge2\)
and every \(0<\gamma<n/2\), identity (0.7) holds, with an explicit rational
polynomial \(a_n(\gamma)\) given by
\[
\boxed{
a_n(\gamma)
= -\frac{1}{4\gamma}\sum_{m=2}^{n}q_{m-1}
   \sum_{j=1}^{m-1}c_j(\gamma)c_{m-j}(\gamma)
  -2\sum_{\substack{1\le m\le n+1\\ m\ \mathrm{odd}}}\gamma^m
  \Bigg[
    \frac{(-1)^m H_{m-2}}{m(m-1)}\,q_{m-2}
   +\frac{(-1)^m H_{m-1}}{2m}\,q_{m-1}
  \]
\[
\boxed{\hspace{22mm}
   +\sum_{k=1}^{\lfloor (n+1-m)/2\rfloor}
      \frac{B_{2k}\,(-1)^m}{2k(2k-1)}
      \binom{m+2k-2}{m}H_{m+2k-2}\,q_{m+2k-2}
   \Bigg],
}
\tag{0.8}
\]
where:
* \(c_k(\gamma)\) are the archived Stirling coefficients (archived (1.13)–(1.16)),
  i.e. the unique polynomials with \(c_k(0)=0\) such that
  \[
  \log\Gamma(x+\gamma)-\log\Gamma(x-\gamma)
  =2\gamma\log x+\sum_{k=1}^{\infty}c_k(\gamma)\,x^{-k}
  \qquad(x\to+\infty);
  \tag{0.9}
  \]
* \(H_r=\sum_{j=1}^{r}1/j\) are harmonic numbers, \(H_0=0\), \(H_r=0\) for \(r<0\);
* \(B_{2k}\) are the Bernoulli numbers (\(B_2=\frac16\), \(B_4=-\frac1{30}\), …);
* \(q_r=0\) if \(r\notin\{0,\dots,n-1\}\); the term with \(m=1\) in the first
  bracket is zero because \(q_{-1}=0\).

Consequences and checks:
1. \(a_n(\gamma)\) is an odd polynomial in \(\gamma\) with rational coefficients
   and degree at most \(n+1\); \(a_n(0)=0\).
2. For \(n=2,4,6,8\) formula (0.8) reproduces the archived polynomials (9.5)–(9.6)
   exactly.
3. For \(n=10\) formula (0.8) gives the new polynomial
   \[
   a_{10}(\gamma)=\frac{\gamma(4\gamma^2-1)}{150885504000}
   \bigl(9236\gamma^8-311180\gamma^6+3236824\gamma^4
   -11339733\gamma^2+9322110\bigr).
   \tag{0.10}
   \]
4. For odd \(n=3,5,7,9,11\) formula (0.8) evaluates identically to \(0\)
   (established here symbolically, not merely numerically).

The rest of the report proves Theorem 1. No archived identity is re-proved;
the proof adds exactly the Euler–Maclaurin/Hurwitz-asymptotic comparison which
the archive left open.

---

## 1. Setting, archived inputs and standard inputs

### 1.1 Archived inputs (quoted)

We quote the following formulas from
`results/fractional_qseries_modular_findings_ii/swarm_smy4wuytj_m8/report.md`.

* **(A1) Spectrum and multiplicities.** For \(0<\gamma<n/2\), \(P_{2\gamma}\) acts
  on spherical harmonics of degree \(l\) by \(\lambda_{\gamma,l}\) in (0.3), with
  multiplicity \(d_l\) in (0.1); \(d_l=Q_n(l+b)\) (archived (1.1)–(1.6)).
* **(A2) Stirling coefficients.** With \(x=l+b\),
  \[
  \log\lambda_{\gamma,l}
  =\log\Gamma(x+\gamma)-\log\Gamma(x-\gamma)
  =2\gamma\log x+\sum_{k\ge1}c_k(\gamma)x^{-k}
  \tag{1.1}
  \]
  asymptotically as \(x\to+\infty\), where \(c_k(\gamma)\) are rational
  polynomials, odd in \(\gamma\); moreover
  \[
  c_{2m+1}(\gamma)=-\frac{\gamma^{2m+1}}{2m+1}\quad(m\ge0).
  \tag{1.2}
  \]
  For every integer \(M\ge1\),
  \[
  R_M(x):= \log\Gamma(x+\gamma)-\log\Gamma(x-\gamma)
  -2\gamma\log x-\sum_{k=1}^{M}c_k(\gamma)x^{-k}=O_M(x^{-M-1}).
  \tag{1.3}
  \]
* **(A3) Regularised model sums.** For \(m\ge0\) and \(s\) not a pole,
  \[
  H_m(s):=\sum_{l=0}^{\infty}Q_n(l+b)\,(l+b)^{-2\gamma s-m}
  =\sum_{j=0}^{n-1}q_j\,\zeta_H(2\gamma s+m-j,b)
  \tag{1.4}
  \]
  and, with \(\psi=\Gamma'/\Gamma\),
  \[
  \operatorname{Reg}H_m:=
  \begin{cases}
  -q_{m-1}\psi(b)+\displaystyle\sum_{\substack{0\le j\le n-1\\ j\ne m-1}}
     q_j\,\zeta_H(m-j,b),&1\le m\le n,\\[2ex]
  \displaystyle\sum_{j=0}^{n-1}q_j\,\zeta_H(m-j,b),&m\ge n+1.
  \end{cases}
  \tag{1.5}
  \]
* **(A4) Exact derivative at zero (Theorem 5.1, (5.2)–(5.3)).** For every
  integer \(M\ge n+2\),
  \[
  \begin{aligned}
  \zeta'_{n,\gamma}(0)
  &=2\gamma\sum_{j=0}^{n-1}q_j\,\zeta_H'(-j,b)
   -\sum_{m=1}^{M}c_m(\gamma)\,\operatorname{Reg}H_m\\
  &\qquad+\sum_{m=2}^{n}\frac{f_m(\gamma)\,q_{m-1}}{4\gamma}
   -\sum_{l=0}^{\infty}Q_n(l+b)\,R_M(l+b),
  \end{aligned}
  \tag{1.6}
  \]
  where
  \[
  f_m(\gamma):=\sum_{j=1}^{m-1}c_j(\gamma)c_{m-j}(\gamma).
  \tag{1.7}
  \]
  Here the last series is absolutely convergent and (1.6) is independent of
  \(M\ge n+2\). Consequently
  \[
  \begin{aligned}
  \log\det\nolimits_\zeta P_{2\gamma}={}&-\zeta'_{n,\gamma}(0)\\
  ={}&-2\gamma\sum_{j=0}^{n-1}q_j\,\zeta_H'(-j,b)
   +\sum_{m=1}^{M}c_m(\gamma)\,\operatorname{Reg}H_m\\
  &\qquad-\sum_{m=2}^{n}\frac{f_m(\gamma)\,q_{m-1}}{4\gamma}
   +\sum_{l=0}^{\infty}Q_n(l+b)\,R_M(l+b).
  \end{aligned}
  \tag{1.8}
  \]
* **(A5) Grouped Barnes zeta (archived §9, (9.1)–(9.3)).** \(\mathcal B_n(s;z)\)
  and \(\omega_{n,r}(z)\) are defined by
  \[
  \mathcal B_n(s;z)=\sum_{l,m\ge0}d_l(z+l+m)^{-s}
  =\sum_{r=0}^{n}\omega_{n,r}(z)\zeta_H(s-r,z),
  \qquad
  \mathcal B_n'(0;z)=\sum_{r=0}^{n}\omega_{n,r}(z)\zeta_H'(-r,z).
  \tag{1.9}
  \]
* **(A6) The open point.** The numerical relations (0.7) for \(n=2,4,6,8\)
  (archived (9.4)–(9.6)), \(a_n=0\) for odd \(n=3,5,7\), and the explicit
  statement that proving (9.4) in general is left as an open refinement.

### 1.2 Standard inputs

1. **Stirling expansion for \(\log\Gamma\).** For \(w>0\),
   \[
   \log\Gamma(w)=\Bigl(w-\frac12\Bigr)\log w-w+\frac12\log(2\pi)
   +\sum_{m=1}^{L}\frac{B_{2m}}{2m(2m-1)w^{2m-1}}+O_L(w^{-2L-1}).
   \tag{1.10}
   \]
   This is the same standard input as archived (1.9).
2. **Hurwitz-zeta asymptotic expansion.** For fixed \(s\in\mathbb C\) and
   \(w\to+\infty\),
   \[
   \zeta_H(s,w)\sim \frac{w^{1-s}}{s-1}+\frac12w^{-s}
   +\sum_{k=1}^{\infty}\frac{B_{2k}}{(2k)!}(s)_{2k-1}\,
      w^{-s-2k+1},
   \qquad (s)_m:=s(s+1)\cdots(s+m-1),
   \tag{1.11}
   \]
   with the standard finite-remainder bounds uniform on compact \(s\)-sets
   (DLMF §25.11(xii), equation (25.11.43)). Only finite truncations of (1.11) are used.
3. **Hurwitz zeta.** \(\zeta_H(s,z)\) is meromorphic in \(s\) with a simple pole
   at \(s=1\) of residue \(1\), finite part
   \(\operatorname{FP}_{s=1}\zeta_H(s,z)=-\psi(z)\), and
   \(\zeta_H'(0,z)=\log\Gamma(z)-\frac12\log(2\pi)\); moreover
   \(\partial_z\zeta_H(s,z)=-s\,\zeta_H(s+1,z)\).
   These are the same standard facts quoted in archived §1.2 and §8.

---

## 2. The naive regularised sum \(\mathcal S_n(\delta)\)

Throughout this section fix \(\delta\in\mathbb C\) with \(|\delta|<b=n/2\).
(We apply it only to \(\delta=\pm\gamma\) with \(0<\gamma<n/2\).)

Define coefficients \(a_k(\delta)\in\mathbb C\) by the formal expansion
\[
\log\Gamma(x+\delta)
=x\log x-x+\Bigl(\delta-\frac12\Bigr)\log x+\frac12\log(2\pi)
+\sum_{k=1}^{\infty}a_k(\delta)\,x^{-k},
\tag{2.1}
\]
i.e. \(a_1(\delta)=\delta^2-\frac12\delta+\frac1{12}\), and in general
\[
a_k(\delta)=[u^k]\Bigl(
(1/u+\delta-\tfrac12)\log(1/u+\delta)-(1/u+\delta)
-\bigl(\log(1/u)\cdot(1/u+\delta-\tfrac12)-\dots\bigr)
\Bigr)
\]
more invariantly: \(a_k(\delta)\) is the coefficient of \(x^{-k}\) in the
difference between \(\log\Gamma(x+\delta)\) and its leading terms, computed from
(1.10); these are rational polynomials in \(\delta\). For \(K\ge1\) set
\[
R_K^{(\delta)}(x):=
\log\Gamma(x+\delta)-x\log x+x
-\Bigl(\delta-\frac12\Bigr)\log x-\frac12\log(2\pi)
-\sum_{k=1}^{K}a_k(\delta)x^{-k}.
\tag{2.2}
\]
Then \(R_K^{(\delta)}(x)=O_K(x^{-K-1})\) as \(x\to+\infty\). If \(K\ge n+2\),
the series \(\sum_{l\ge0}Q_n(l+b)R_K^{(\delta)}(l+b)\) is absolutely convergent.

Define
\[
\boxed{
\begin{aligned}
\mathcal S_n(\delta):={}&
-\sum_{j=0}^{n-1}q_j\,\zeta_H'(-j-1,b)
-\sum_{j=0}^{n-1}q_j\,\zeta_H(-j-1,b)\\
&+\Bigl(\delta-\frac12\Bigr)
  \Bigl(-\sum_{j=0}^{n-1}q_j\,\zeta_H'(-j,b)\Bigr)
+\frac{\log(2\pi)}2\sum_{j=0}^{n-1}q_j\,\zeta_H(-j,b)\\
&+\sum_{k=1}^{K}a_k(\delta)\,\operatorname{Reg}H_k
+\sum_{l=0}^{\infty}Q_n(l+b)\,R_K^{(\delta)}(l+b),
\end{aligned}}
\tag{2.3}
\]
where \(K\ge n+2\) is any integer and \(\operatorname{Reg}H_k\) is as in (1.5).

**Lemma 1.** \(\mathcal S_n(\delta)\) is independent of \(K\ge n+2\). Moreover,
for every \(0<\gamma<n/2\),
\[
\mathcal S_n(\gamma)-\mathcal S_n(-\gamma)
=\log\det\nolimits_\zeta P_{2\gamma}+F_n(\gamma),
\tag{2.4}
\]
with
\[
F_n(\gamma):=\frac{1}{4\gamma}\sum_{m=2}^{n}q_{m-1}f_m(\gamma).
\tag{2.5}
\]

**Proof.** Independence of \(K\): increasing \(K\) to \(K+1\) adds
\(a_{K+1}(\delta)\operatorname{Reg}H_{K+1}\) to the explicit sum and subtracts
\(a_{K+1}(\delta)\sum_{l\ge0}Q_n(l+b)(l+b)^{-K-1}\) from the remainder sum.
Since \(K+1\ge n+3>n\), the latter series is absolutely convergent and equals
\(\sum_{j=0}^{n-1}q_j\zeta_H(K+1-j,b)=\operatorname{Reg}H_{K+1}\) (here
\(K+1-j\ge4\), so no pole occurs). Hence the change is \(0\).

For (2.4), subtract (2.3) at \(\delta=\gamma\) and \(\delta=-\gamma\):
the first two sums and the \(\frac12\log(2\pi)\)-term cancel; the third term
gives
\[
2\gamma\Bigl(-\sum_{j=0}^{n-1}q_j\zeta_H'(-j,b)\Bigr)
=-2\gamma\sum_{j=0}^{n-1}q_j\zeta_H'(-j,b);
\]
the power series gives \(\sum_{k=1}^{K}c_k(\gamma)\operatorname{Reg}H_k\),
because
\[
a_k(\gamma)-a_k(-\gamma)=c_k(\gamma)
\tag{2.6}
\]
by comparing (1.1) with (2.1); and the remainder difference satisfies
\[
R_K^{(\gamma)}(x)-R_K^{(-\gamma)}(x)
=R_K(x)\qquad(\text{archived }(1.3)\text{ with }M=K),
\tag{2.7}
\]
since the \(x\log x-x\), constant and \(\frac12\log(2\pi)\) terms cancel and
the \((\delta-\frac12)\log x\) terms give \(2\gamma\log x\).
Hence
\[
\mathcal S_n(\gamma)-\mathcal S_n(-\gamma)
=-2\gamma\sum_{j=0}^{n-1}q_j\zeta_H'(-j,b)
+\sum_{k=1}^{K}c_k(\gamma)\operatorname{Reg}H_k
+\sum_{l=0}^{\infty}Q_n(l+b)R_K(l+b).
\tag{2.8}
\]
Comparing (2.8) with archived (1.8) (taking \(M=K\)) gives (2.4). \(\square\)

---

## 3. Comparison of \(\mathcal B_n'(0;b+\delta)\) with \(\mathcal S_n(\delta)\)

The next lemma is the Euler–Maclaurin comparison that the archive left open.

**Lemma 2.** For every \(n\ge2\) and every \(\delta\in\mathbb C\) with
\(|\delta|<b=n/2\),
\[
\mathcal B_n'(0;b+\delta)
=\mathcal S_n(\delta)+\Delta_n(\delta)
-\frac{\log(2\pi)}2\sum_{j=0}^{n-1}q_j\,\zeta_H(-j,b),
\tag{3.1}
\]
where \(\Delta_n(\delta)\) is the following explicit polynomial in \(\delta\):
\[
\boxed{
\begin{aligned}
\Delta_n(\delta):={}&
\sum_{m=2}^{n+1}q_{m-2}\frac{(-1)^mH_{m-2}}{m(m-1)}\,\delta^m
+\sum_{m=1}^{n}q_{m-1}\frac{(-1)^mH_{m-1}}{2m}\,\delta^m\\
&+\sum_{k=1}^{\lfloor (n+1)/2\rfloor}
  \frac{B_{2k}}{2k(2k-1)}
  \sum_{m=0}^{n+1-2k}
  (-1)^m\binom{m+2k-2}{m}H_{m+2k-2}\,q_{m+2k-2}\,\delta^m .
\end{aligned}}
\tag{3.2}
\]
(Undefined \(q_r\)'s are \(0\), and \(H_0=0\).)

### Proof of Lemma 2

Put \(x=l+b\) and \(Q=Q_n(x)\). For \(\Re s>n+1\), by absolute convergence of
the double series (0.5),
\[
\mathcal B_n(s;b+\delta)
=\sum_{l=0}^{\infty}Q_n(l+b)\,\zeta_H(s,x+\delta)
=:F(s,\delta).
\tag{3.3}
\]
Thus \(\mathcal B_n'(0;b+\delta)=F'(0,\delta)\).

We use the finite Hurwitz expansion obtained from (1.11):
\[
\zeta_H(s,x+\delta)
=\frac{(x+\delta)^{1-s}}{s-1}+\frac12(x+\delta)^{-s}
+\sum_{k=1}^{K_0}\frac{B_{2k}}{(2k)!}(s)_{2k-1}(x+\delta)^{-s-2k+1}
+\rho(s,x,\delta),
\tag{3.4}
\]
where, on compact subsets of \(\Re s\) near \(0\), \(\rho(s,x,\delta)\) and its
\(s\)-derivatives are \(O(x^{-\Re s-2K_0-1})\) for \(x\ge b>|\delta|\).
Furthermore, expand each power \((x+\delta)^{\alpha}\) by the binomial theorem:
\[
(x+\delta)^{\alpha}
=\sum_{m=0}^{M}\binom{\alpha}{m}\delta^m x^{\alpha-m}
+\sigma_{\alpha,M}(x,\delta),
\tag{3.5}
\]
with \(\sigma_{\alpha,M}=O(|x|^{\Re\alpha-M-1})\) for \(x\ge b>|\delta|\).
Choose \(K_0\ge (n+1)/2\) and \(M\) so large that after multiplication by
\(Q_n(l+b)\sim l^{n-1}\) all remainders decay faster than \(l^{-n-3}\) and
are twice differentiable in \(s\) near \(s=0\). Denote by \(T(s,x,\delta)\) the finite sum of all terms
\(A(s)\delta^m x^{\beta-s-m}\) produced by inserting (3.5) into the three
leading parts of (3.4); the three families are:
\[
\begin{array}{lll}
\text{(I)} & \beta=1, &
A^{({\rm I})}_m(s)=\dfrac{1}{s-1}\dbinom{1-s}{m},\\[1.5ex]
\text{(II)} & \beta=0, &
A^{({\rm II})}_m(s)=\dfrac12\dbinom{-s}{m},\\[1.5ex]
\text{(III)}_k & \beta=1-2k, &
A^{({\rm III})}_{k,m}(s)=\dfrac{B_{2k}}{(2k)!}(s)_{2k-1}
   \dbinom{-s-2k+1}{m},\quad k\ge1.
\end{array}
\tag{3.6}
\]
Write \(\rho_{K_0,M}\) for the sum of \(\rho\) and the binomial tails. Then
\[
\zeta_H(s,x+\delta)=T(s,x,\delta)+\rho_{K_0,M}(s,x,\delta).
\tag{3.7}
\]
Both \(\sum_l Q_n(l+b)\rho_{K_0,M}(s,x,\delta)\) and its \(s\)-derivative
converge locally uniformly near \(s=0\). For the finitely many terms of \(T\)
we may sum over \(l\) using the Hurwitz zeta: a monomial
\[
A(s)\,\delta^m\,x^{\beta-s-m}
\quad\text{gives, after summing over }l,\quad
\delta^m\sum_{r=0}^{n-1}q_r\,A(s)\,\zeta_H(s+w,b),\qquad
w:=m-\beta-r.
\tag{3.8}
\]
This is meromorphic near \(s=0\), and near \(s=0\) its only possible singularity
is at \(w=1\) (where \(\zeta_H(1+s,b)=s^{-1}-\psi(b)+O(s)\)). Define
\(\mathcal T(s,\delta)\) to be the sum of all terms (3.8).
For \(\Re s>n+1\), \(\mathcal T(s,\delta)\) equals \(\sum_l Q_n(l+b)T(s,x,\delta)\),
hence by analytic continuation
\[
F'(0,\delta)=\mathcal T'(0,\delta)
+\sum_{l=0}^{\infty}Q_n(l+b)\,
   \partial_s\rho_{K_0,M}(0,x,\delta).
\tag{3.9}
\]

On the other hand, by (1.11) at \(s=0\),
\[
\partial_s\zeta_H(0,x+\delta)=\log\Gamma(x+\delta)-\frac12\log(2\pi),
\tag{3.10}
\]
so \(\partial_s\rho_{K_0,M}(0,x,\delta)
=\log\Gamma(x+\delta)-\frac12\log(2\pi)-\partial_s T(0,x,\delta)\).
Consequently, by linearity of the regularised summation and (2.3),
\[
\mathcal S_n(\delta)
=\mathcal S_T(\delta)
+\sum_{l=0}^{\infty}Q_n(l+b)\,\partial_s\rho_{K_0,M}(0,x,\delta),
\tag{3.11}
\]
where \(\mathcal S_T(\delta)\) is the regularised sum (term by term over
monomials) of \(\frac12\log(2\pi)+\partial_s T(0,x,\delta)\).

Now compare term by term the contribution to \(\mathcal T'(0,\delta)\) with the
corresponding contribution to \(\mathcal S_T(\delta)\).

Fix one monomial \(A(s)\delta^m x^{\beta-s-m}\), and write \(w=m-\beta-r\).

* If \(w\ne1\), then \(\zeta_H(s+w,b)\) is analytic at \(s=0\), so
  \[
  \partial_s\big|_{s=0}\bigl(A(s)\zeta_H(s+w,b)\bigr)
  =A'(0)\zeta_H(w,b)+A(0)\zeta_H'(w,b).
  \tag{3.12}
  \]
  On the other hand, at \(s=0\),
  \[
  \partial_s\bigl(A(s)x^{\beta-s-m}\bigr)\Big|_{s=0}
  =A'(0)x^{\beta-m}-A(0)(\log x)x^{\beta-m}.
  \]
  Summing over \(l\) with \(Q_n(l+b)=\sum_r q_r x^r\) gives
  \(A'(0)\delta^m\sum_r q_r\zeta_H(w,b)
   +A(0)\delta^m\sum_r q_r\zeta_H'(w,b)\),
  exactly the right side of (3.12). (Here
  \(\sum_l x^{-w}(-\log x)=\zeta_H'(w,b)\) by termwise differentiation of
  \(\zeta_H(w,b)=\sum x^{-w}\).)
  Thus there is no discrepancy for \(w\ne1\).

* Now suppose \(w=1\). Since \(\zeta_H(1+s,b)=s^{-1}-\psi(b)+O(s)\), the
  right side of (3.8) near \(s=0\) is
  \[
  \delta^m q_r\bigl(A(0)s^{-1}+A'(0)-A(0)\psi(b)+O(s)\bigr).
  \tag{3.13}
  \]
  First, \(w=1\) never occurs in our three families with \(A(0)\ne0\):
  for family (I), \(A_m^{(\rm I)}(0)=\frac{1}{0-1}\binom{1}{m}\) is nonzero
  only for \(m=0,1\), and then \(w=m-1-r\le0\);
  for family (II), \(A_m^{(\rm II)}(0)=\frac12\binom{0}{m}\) is nonzero only
  for \(m=0\), and then \(w=-r\le0\);
  for family (III)\(_k\), \((0)_{2k-1}=0\), so \(A(0)=0\) for every \(k\ge1\).
  Hence \(A(0)=0\) whenever \(w=1\). Write
  \(A(s)=A_1s+A_2s^2+O(s^3)\) (so \(A_1=A'(0)\), \(A_2=\frac12A''(0)\)).
  Then (3.13) gives
  \[
  \partial_s\big|_{s=0}
  \bigl(\delta^m q_r A(s)\zeta_H(1+s,b)\bigr)
  =\delta^m q_r\bigl(A_2-A_1\psi(b)\bigr).
  \tag{3.14}
  \]
  The corresponding term in \(\mathcal S_T(\delta)\) is the regularised sum of
  \(\delta^m q_r A_1 x^{-1}\) (the term with \(A(0)=0\) disappears), and by
  (1.5) its regularised sum is \(\delta^m q_r A_1(-\psi(b))\).
  Thus the discrepancy in this case is
  \[
  \delta^m q_r A_2
  =\delta^m q_r\cdot \frac12 A''(0).
  \tag{3.15}
  \]

Therefore
\[
\mathcal T'(0,\delta)-\mathcal S_T(\delta)
=\sum_{\substack{\text{terms with }w=1\\ A(0)=0}}
 \delta^m q_r\frac{A''(0)}2.
\tag{3.16}
\]
It remains to compute the finite sum (3.16). There are three families.

**Family (I).** \(A_m^{(\rm I)}(s)=\frac{1}{s-1}\binom{1-s}{m}\), \(m\ge2\)
(for \(m=0,1\), \(A(0)\ne0\)). For \(m\ge2\),
\[
\binom{1-s}{m}=\frac{(1-s)(-s)(-s-1)\cdots(-s-m+2)}{m!},
\]
and dividing by \(s-1=-(1-s)\) gives
\[
A_m^{(\rm I)}(s)
=\frac{(-1)^m}{m!}\,s\,(1+s)_{m-2},\qquad
(1+s)_{m-2}:=\prod_{j=1}^{m-2}(s+j).
\tag{3.17}
\]
Since \((1+s)_{m-2}=(m-2)!\bigl(1+H_{m-2}s+O(s^2)\bigr)\), the coefficient of
\(s^2\) in (3.17) is
\[
\frac{(-1)^m H_{m-2}}{m(m-1)}.
\tag{3.18}
\]
Here \(w=m-1-r=1\iff r=m-2\); hence this family contributes
\[
\sum_{m=2}^{n+1}q_{m-2}\frac{(-1)^mH_{m-2}}{m(m-1)}\,\delta^m.
\tag{3.19}
\]

**Family (II).** \(A_m^{(\rm II)}(s)=\frac12\binom{-s}{m}\), \(m\ge1\).
Since
\[
\binom{-s}{m}=\frac{(-s)(-s-1)\cdots(-s-m+1)}{m!}
=\frac{(-1)^m}{m!}\,s\,(1+s)_{m-1},
\tag{3.20}
\]
the coefficient of \(s^2\) in \(\frac12\binom{-s}{m}\) is
\[
\frac{(-1)^m(m-1)!H_{m-1}}{2\,m!}
=\frac{(-1)^mH_{m-1}}{2m}.
\tag{3.21}
\]
Here \(w=m-r=1\iff r=m-1\); contribution:
\[
\sum_{m=1}^{n}q_{m-1}\frac{(-1)^mH_{m-1}}{2m}\,\delta^m.
\tag{3.22}
\]

**Family (III)\(_k\).** For \(k\ge1\),
\[
A^{(\rm III)}_{k,m}(s)
=\frac{B_{2k}}{(2k)!}(s)_{2k-1}\binom{-s-2k+1}{m}.
\tag{3.23}
\]
Now \((s)_{2k-1}=s(1+s)_{2k-2}\), so the coefficient of \(s\) in
\((s)_{2k-1}\) is \((2k-2)!\) and the coefficient of \(s^2\) is
\((2k-2)!H_{2k-2}\). Also
\[
d_0:=\binom{1-2k}{m}=(-1)^m\binom{m+2k-2}{m},
\]
and, since
\[
\frac{d}{ds}\binom{-s-2k+1}{m}\Big|_{s=0}
=d_0\sum_{j=0}^{m-1}\frac{1}{2k-1+j}
=d_0\bigl(H_{2k+m-2}-H_{2k-2}\bigr),
\tag{3.24}
\]
the coefficient of \(s^2\) in the product
\(s(1+s)_{2k-2}\binom{-s-2k+1}{m}\) is
\[
(2k-2)!\,d_0\,H_{2k+m-2}.
\tag{3.25}
\]
Dividing by \((2k)!\) and multiplying by \(B_{2k}\) gives
\[
[A^{(\rm III)}_{k,m}]_{s^2}
=\frac{B_{2k}}{2k(2k-1)}(-1)^m
 \binom{m+2k-2}{m}H_{m+2k-2}.
\tag{3.26}
\]
Here \(w=m-(1-2k)-r=m+2k-2-r=1\iff r=m+2k-2\). The allowed range is
\(0\le r\le n-1\), i.e. \(0\le m\le n+1-2k\), and this is nonempty exactly for
\(1\le k\le\lfloor (n+1)/2\rfloor\). Summing gives the third line of (3.2).
This completes the computation of (3.2).

Finally, \(\mathcal S_n(\delta)\) was defined in (2.3) via \(\log\Gamma\), whereas
\(\partial_s\zeta_H(0,x+\delta)=\log\Gamma(x+\delta)-\frac12\log(2\pi)\).
The constant \(-\frac12\log(2\pi)\) summed regularisedly over \(l\) gives
\(-\frac12\log(2\pi)\sum_{j=0}^{n-1}q_j\zeta_H(-j,b)\). Combining this with
(3.16) and (3.2) yields (3.1). \(\square\)

---

## 4. Proof of Theorem 1 and explicit polynomials

Take \(0<\gamma<n/2\). By Lemma 2 applied to \(\delta=\gamma\) and
\(\delta=-\gamma\), and subtracting,
\[
\mathcal B_n'(0;b+\gamma)-\mathcal B_n'(0;b-\gamma)
=\mathcal S_n(\gamma)-\mathcal S_n(-\gamma)
+\Delta_n(\gamma)-\Delta_n(-\gamma),
\tag{4.1}
\]
because the constant \(-\frac{\log(2\pi)}2\sum_j q_j\zeta_H(-j,b)\) cancels.
By Lemma 1,
\[
\mathcal S_n(\gamma)-\mathcal S_n(-\gamma)
=\log\det\nolimits_\zeta P_{2\gamma}+F_n(\gamma).
\tag{4.2}
\]
Substituting (4.2) into (4.1) and rearranging gives
\[
\log\det\nolimits_\zeta P_{2\gamma}
=\mathcal B_n'(0;b+\gamma)-\mathcal B_n'(0;b-\gamma)
-F_n(\gamma)-\bigl(\Delta_n(\gamma)-\Delta_n(-\gamma)\bigr).
\tag{4.3}
\]
Since \(\Delta_n\) is a polynomial, \(\Delta_n(\gamma)-\Delta_n(-\gamma)=2\Delta_n^{\rm odd}(\gamma)\),
where \(\Delta_n^{\rm odd}\) is obtained by retaining the odd powers of
\(\delta\) in (3.2). Inserting this and (2.5) into (4.3) gives exactly (0.8)
(with \(c_j(\gamma)c_{m-j}(\gamma)=f_m(\gamma)\)), proving Theorem 1.

### 4.1 Structural properties

Each \(c_k(\gamma)\) is an odd rational polynomial in \(\gamma\) (archived Lemma
2.1) divisible by \(\gamma\). Hence every product \(c_j(\gamma)c_{m-j}(\gamma)\)
is even and divisible by \(\gamma^2\), so \(F_n(\gamma)\) is an odd rational
polynomial. The explicit terms in \(\Delta_n^{\rm odd}\) are odd polynomials
in \(\gamma\). Therefore \(a_n(\gamma)\) is an odd polynomial with rational
coefficients. Its degree is at most \(n+1\): \(c_k(\gamma)\) has degree at most
\(k+1\), so \(c_j(\gamma)c_{m-j}(\gamma)\) has degree at most \(m+2\) and
\(F_n\) has degree at most \(n+1\); the last sum in \(\Delta_n^{\rm odd}\) has
powers \(m\le n+1\). Moreover \(a_n(0)=0\).

**Endpoint discussion.** The archived determinant formula (1.8) and the
statement proved here concern the full open range \(0<\gamma<n/2\). The
binomial expansion (3.5) requires \(|\delta|<x\) for all \(x=l+b\ge b\); for
\(\delta=\pm\gamma\) this is exactly the condition \(\gamma<b=n/2\). Thus
our proof works on the entire archived interval and fails only at its boundary
\(\gamma=n/2\), where \(\lambda_{n/2,0}=\Gamma(n)/\Gamma(0)=0\) and the
Gamma-ratio determinant framework itself is not the one of archived Theorem 5.1.
At the other endpoint, the polynomial formula (0.8) extends continuously to
\(\gamma=0\) and gives \(a_n(0)=0\). No endpoint value at \(\gamma=n/2\)
is claimed.

### 4.2 Exact values

Evaluating (0.8) symbolically gives:
\[
\begin{aligned}
a_2(\gamma)&=\frac{\gamma(4\gamma^2-1)}6,\\
a_4(\gamma)&=\frac{\gamma(4\gamma^2-1)(28\gamma^2-33)}{2160},\\
a_6(\gamma)&=\frac{\gamma(4\gamma^2-1)(174\gamma^4-1017\gamma^2+955)}{453600},\\
a_8(\gamma)&=\frac{\gamma(4\gamma^2-1)(4656\gamma^6-74556\gamma^4+304600\gamma^2-262185)}{762048000},\\
a_{10}(\gamma)&=\frac{\gamma(4\gamma^2-1)}{150885504000}
 \bigl(9236\gamma^8-311180\gamma^6+3236824\gamma^4-11339733\gamma^2+9322110\bigr),
\end{aligned}
\tag{4.4}
\]
recovering archived (9.5)–(9.6) and adding the new \(n=10\) value (0.10). For
\(n=3,5,7,9,11\) formula (0.8) gives \(a_n(\gamma)\equiv0\). These algebraic
identities are checked exactly in `verify.py`. We do not assert a separate
general proof of \(a_n\equiv0\) for all odd \(n\), although the formula makes it
a finite algebraic identity in each odd case.

---

## 5. Deterministic verification

`verify.py` uses exact SymPy rational arithmetic for all symbolic polynomial
identities and deterministic mpmath arithmetic (fixed precision, fixed
truncations, fixed rational arguments, no randomness) for numerical
corroboration. It checks:

1. exact equality of formula (0.8) with the archived polynomials \(a_2,a_4,a_6,a_8\);
2. exact value of the new \(a_{10}\) polynomial (4.4);
3. exact vanishing of formula (0.8) for \(n=3,5,7,9,11\);
4. oddness, rational coefficients, degree bound \(\le n+1\), and \(a_n(0)=0\)
   for \(n=2,\dots,10\);
5. the comparison identity (3.1) numerically for \(n=2,3,4\) at
   \(\delta=\frac13\) (Lemma 2), and the identity (2.4) (Lemma 1);
6. the main identity (0.7) numerically to better than \(10^{-35}\) for
   \(n=2,3,\dots,8\) at \(\gamma=\frac13\) and for \(n=10\) at
   \(\gamma=\frac13,\frac14,\frac15\), using the archived exact formula (1.8)
   for \(\log\det_\zeta P_{2\gamma}\) (with the archived rapid tail correction)
   and the explicit formula (1.9) for \(\mathcal B_n'(0;b\pm\gamma)\).

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.

---

## 6. Scope, limitations, and relation to archived work

* **What is new.** The proof of (0.7) for every \(n\ge2\) and \(0<\gamma<n/2\);
  the explicit formula (0.8) for the anomaly polynomial \(a_n(\gamma)\); the
  structural statement that \(a_n\) is an odd rational polynomial of degree at
  most \(n+1\); the exact verification of the archived \(n=2,4,6,8\) polynomials;
  and the new explicitly computed case \(n=10\). The key new step is the
  Hurwitz-asymptotic comparison Lemma 2, which computes the finite obstruction
  from the only non-commuting terms (those with Hurwitz argument \(w=1\) and
  \(A(0)=0\)) and yields \(\Delta_n\).
* **What is imported.** All definitions and the exact determinant formula
  (1.6)–(1.8) are archived (`swarm_smy4wuytj_m8`, Theorem 5.1 and §9); the
  Stirling coefficients (1.1)–(1.3) and the regularised sums (1.4)–(1.5) are
  archived Lemma 2.1–2.3; the spectrum is Imported Fact A of the archive. The
  standard Hurwitz expansion (1.11) and Stirling expansion (1.10) are classical
  inputs recorded in `sources.md`. No archived identity is re-proved; the
  numerical relation (0.7) is upgraded to a theorem.
* **What is not claimed.** (i) No statement is made about general manifolds; the
  result concerns the round sphere spectrum (0.3). (ii) We do not prove a closed
  form for the individual \(\mathcal B_n'(0;z)\) or for \(\omega_{n,r}\) beyond
  their archived definitions; the anomaly formula is finite and explicit in
  terms of \(Q_n\) and the archived \(c_k\). (iii) We do not claim a general
  proof that \(a_n\equiv0\) for all odd \(n\) (only the finite cases listed in
  §4.2 are checked symbolically; the archived odd cases \(n=3,5,7\) are
  recovered). (iv) No complexity or optimality assertion is made about the
  polynomials \(a_n\). (v) No literature-priority claim is made.
* **Relation to archived open questions.** This report settles exactly the
  open refinement stated at the end of §9 of
  `results/fractional_qseries_modular_findings_ii/swarm_smy4wuytj_m8/report.md`:
  “A proof of (9.4) in general would require a separate Euler–Maclaurin
  comparison of the double sum; we leave it as an open refinement.” It does not
  touch the other open problems of the archived volumes.
