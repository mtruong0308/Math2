# Positive-power Riesz kernels on spheres as Pontryagin forms: alternating finite-index windows, mass regularization, and ghost counting

**Member m5, swarm `smy5elw3c` (direction d7).** No literature-priority claim is made. The split between archived/classical inputs and new material is recorded in §5 and in `sources.md`.

---

## 0. Summary of results

Let \(d\ge 1\), let \(S^d=\{x\in\mathbb R^{d+1}:|x|=1\}\) carry its round measure \(d\sigma\), and for \(s>0\) define the integral operator
\[
K_s f(x):=\int_{S^d}|x-y|^{2s} f(y)\,d\sigma(y),\qquad x\in S^d .
\tag{0.1}
\]
Its kernel is continuous, so \(K_s\) is compact and self-adjoint on \(L^2(S^d)=L^2(S^d,d\sigma)\). As recalled in §1, \(K_s\) is (up to a scalar that changes sign at integers) the negative-order conformal fractional boundary operator \(P_{-s-d/2}^{S^d}\) on the conformal boundary of the ball; the present report determines its inertia and mass regularization. Let \(\mathcal H_k\) be the spherical harmonics of degree \(k\) and
\[
N_k:=\dim\mathcal H_k=
\begin{cases}
1,&k=0,\\[1mm]
\dfrac{(2k+d-1)(k+d-2)!}{k!\,(d-1)!},&k\ge 1,
\end{cases}
\tag{0.2}
\]
(equivalently \(N_k=\binom{k+d}{d}-\binom{k+d-2}{d}\) for \(k\ge1\)). The operator \(K_s\) is rotation invariant, hence diagonal on each \(\mathcal H_k\).

**Main theorem 1 (exact spectrum and negative index).** For every \(d\ge1\) and \(s>0\), \(K_s\) acts on \(\mathcal H_k\) as multiplication by \(\lambda_k(s)\operatorname{Id}_{\mathcal H_k}\), where
\[
\boxed{\;
\lambda_k(s)=\pi^{d/2}2^{d+2s}\frac{\Gamma(\frac d2+s)}{\Gamma(-s)}
             \frac{\Gamma(k-s)}{\Gamma(k+d+s)},\qquad k\ge0.
\;}
\tag{0.3}
\]
Moreover \(\lambda_1(s)<0\), and for \(k\ge1\)
\[
\boxed{\;
\lambda_1(s)=-\frac{s\,\pi^{d/2}2^{d+2s}\Gamma(\frac d2+s)}{\Gamma(d+1+s)},\qquad
\lambda_0(s)=-\frac{d+s}{s}\,\lambda_1(s),
\qquad
\lambda_k(s)=\lambda_1(s)\prod_{j=1}^{k-1}\frac{j-s}{j+d+s}.
\;}
\tag{0.4}
\]
Consequently \(|\lambda_{k+1}(s)|/|\lambda_k(s)|=|k-s|/(d+s+k)<1\) whenever \(\lambda_k(s)\ne0\), so \(\lambda_1(s)\) is the unique least (most negative) eigenvalue, with eigenspace \(\mathcal H_1\) of dimension \(N_1=d+1\).

Define
\[
\kappa_j:=\sum_{i=0}^{j}N_{2i+1}\qquad(j\ge0).
\tag{0.5}
\]
The negative index \(n_-(K_s):=\sup\{\dim V:V\subset L^2(S^d),\ \langle K_s f,f\rangle<0\ \forall f\in V\setminus\{0\}\}\) is finite **if and only if**
\[
\boxed{\quad s=0\quad\text{or}\quad s\in[2j+1,\,2j+2]\ \text{for some }j\in\mathbb Z_{\ge0}.\quad}
\tag{0.6}
\]
On the closed window \(s\in[2j+1,2j+2]\) one has the constant value
\[
\boxed{\quad n_-(K_s)=\kappa_j.\quad}
\tag{0.7}
\]
For every other \(s>0\) (i.e. \(s\in(2j,2j+1)\), \(j\ge0\)) one has \(n_-(K_s)=\infty\). At \(s=0\), \(K_0\) has rank \(1\) and \(n_-(K_0)=0\).

The complete inertia triples \((n_-,n_0,n_+)\) are:
- \(s=0\): \((0,\infty,1)\).
- \(s\in(2j,2j+1)\), \(j\ge0\): \(n_-=\infty\), \(n_0=0\), \(n_+=\sum_{i=0}^{j}N_{2i}\).
- \(s\in(2j+1,2j+2)\) non-integer: \(n_-=\kappa_j\), \(n_0=0\), \(n_+=\infty\).
- \(s=2j+1\) (odd integer): \(n_-=\kappa_j\), \(n_+=\sum_{i=0}^{j}N_{2i}\), \(n_0=\infty\).
- \(s=2j+2\) (even integer): \(n_-=\kappa_j\), \(n_+=\sum_{i=0}^{j+1}N_{2i}\), \(n_0=\infty\).

For example, \(d=1\): \(\kappa_j=2j+2\); \(d=2\): \(\kappa_j=(j+1)(2j+3)\); \(d=3\): \(\kappa_j=\frac23(j+1)(j+2)(2j+3)\). In particular, for \(1\le s\le2\) the only negative directions are the \(d+1\) first spherical harmonics \(\mathcal H_1\).

**Main theorem 2 (mass regularization and Pontryagin structure).** For \(\mu\in\mathbb R\) set
\[
K_{s,\mu}:=K_s+\mu I,\qquad
\mathcal Q_{s,\mu}(f):=\langle K_s f,f\rangle_{L^2}+\mu\|f\|_{L^2}^2.
\tag{0.8}
\]
1. If \(\mu<0\), then \(n_-(K_{s,\mu})=\infty\) for every \(s>0\).
2. If \(\mu=0\), the inertia is that of Theorem 1.
3. If \(\mu>0\), then \(n_-(K_{s,\mu})\) is finite and equals
   \[
   \boxed{\quad \kappa(s,\mu):=\sum_{k=0}^{\infty}N_k\,\mathbf 1_{\{\lambda_k(s)<-\mu\}}<\infty,\quad}
   \tag{0.9}
   \]
   while \(n_+(K_{s,\mu})=\infty\). The nullity is
   \(\mathfrak n(s,\mu):=\sum_{k:\,\lambda_k(s)=-\mu}N_k<\infty\).
   If \(\mathfrak n(s,\mu)=0\), then \(K_{s,\mu}\) is bounded and invertible, and with
   \[
   J_{s,\mu}:=\operatorname{sgn}(K_{s,\mu})=\sum_{k=0}^{\infty}
      \operatorname{sgn}\bigl(\lambda_k(s)+\mu\bigr)\,P_{\mathcal H_k},
   \tag{0.10}
   \]
   \(J_{s,\mu}\) is a bounded self-adjoint involution commuting with \(K_s\), and
   \[
   \langle J_{s,\mu}K_{s,\mu}f,f\rangle
   =\sum_{k=0}^{\infty}|\lambda_k(s)+\mu|\,\|P_{\mathcal H_k}f\|^2>0
   \qquad(f\ne0).
   \tag{0.11}
   \]
   Equivalently, the positive and negative spectral subspaces of \(K_{s,\mu}\), namely \(H_-=\bigoplus_{\lambda_k(s)<-\mu}\mathcal H_k\) (finite-dimensional) and \(H_+=H_-^\perp\), are orthogonal and nondegenerate for the form \(\langle K_{s,\mu}\cdot,\cdot\rangle_{L^2}\), and \(K_{s,\mu}\ge c_0>0\) on \(H_+\) for some \(c_0>0\), while it is negative definite on \(H_-\). Hence this Hermitian form is the form of a Pontryagin space \(\Pi_{\kappa(s,\mu)}\). Its fundamental symmetry is \(J_{s,\mu}=\operatorname{sgn}(K_{s,\mu})\), and the associated Hilbert inner product is \(\langle |K_{s,\mu}|f,g\rangle_{L^2}\); \(K_s\) commutes with \(J_{s,\mu}\), hence is self-adjoint in the Krein space. If \(\mathfrak n(s,\mu)>0\), the radical is
   \(\bigoplus_{\lambda_k(s)=-\mu}\mathcal H_k\), and the quotient form is nondegenerate with negative index \(\kappa(s,\mu)\).
4. **Sharp positivity threshold.** For every \(s>0\),
   \[
   \boxed{\quad \mathcal Q_{s,\mu}\ge0\ \Longleftrightarrow\
   \mu\ge \mu_c(s):=-\lambda_1(s)
   =\frac{s\,\pi^{d/2}2^{d+2s}\Gamma(\frac d2+s)}{\Gamma(d+1+s)}>0.\quad}
   \tag{0.12}
   \]
   At \(\mu=\mu_c(s)\), \(\ker K_{s,\mu_c}=\mathcal H_1\) (dimension \(d+1\)) and the form is semidefinite with this radical. For \(\mu>\mu_c(s)\) it is positive definite; for \(0\le\mu<\mu_c(s)\) its negative index is at least \(N_1=d+1\), and equals \(d+1\) for \(\mu\) just below \(\mu_c(s)\).
5. **Low-mass behaviour.** If \(s\in[2j+1,2j+2]\), then
   \[
   \lim_{\mu\downarrow0}\kappa(s,\mu)=\kappa_j,
   \tag{0.13}
   \]
   the limit being already attained for \(0<\mu<\min\{-\lambda_k(s):\lambda_k(s)<0\}\). If \(s\in(2j,2j+1)\), then \(\lim_{\mu\downarrow0}\kappa(s,\mu)=\infty\), with
   \[
   \boxed{\quad
   \kappa(s,\mu)=\frac{2}{d!}
   \left(\frac{A_d(s)}{\mu}\right)^{\frac{d}{d+2s}}
   \left(1+O\!\left(\mu^{\frac{1}{d+2s}}\right)\right),
   \qquad
   A_d(s):=\frac{\pi^{d/2}2^{d+2s}\Gamma(\frac d2+s)}{|\Gamma(-s)|}.
   \quad}
   \tag{0.14}
   \]

**Exact trace identities.** For every \(s>0\), \(K_s\) is trace class and
\[
\boxed{\quad \sum_{k=0}^{\infty}N_k\lambda_k(s)=\operatorname{Tr}K_s=0,\qquad
\sum_{k=0}^{\infty}N_k\lambda_k(s)^2=\operatorname{Tr}(K_s^2)=|S^d|\,\lambda_0(2s).\quad}
\tag{0.15}
\]

---

## 1. Inputs: spherical harmonics and the Riesz-kernel eigenvalue formula

We use the standard spherical-harmonic decomposition \(L^2(S^d)=\bigoplus_{k\ge0}\mathcal H_k\), the multiplicity formula (0.2), and the Funk--Hecke theorem (see `sources.md` for classical references and archived sources).

The archived conformal-fractional-Laplacian report (Part V of `results/fractional_qft_string_findings.tex`) defines
\[
P_\sigma^{S^d}=\frac{\Gamma(\mathcal A+\frac12+\sigma)}{\Gamma(\mathcal A+\frac12-\sigma)},\qquad
\mathcal A Y_k=\Bigl(k+\frac{d-1}{2}\Bigr)Y_k,
\tag{1.1}
\]
so that \(P_\sigma^{S^d}Y_k=\frac{\Gamma(k+\frac d2+\sigma)}{\Gamma(k+\frac d2-\sigma)}Y_k\), and gives its integral kernel for \(\Delta\in(0,d)\), \(\Delta\ne d/2\), as
\[
P_{\Delta-d/2}^{S^d}
  =\kappa_{d,\Delta}\int_{S^d}[2\sin(\theta(x,y)/2)]^{-2\Delta}(\cdot)\,d\sigma(y),
\qquad
\kappa_{d,\Delta}:=\frac{\Gamma(\Delta)}
{\pi^{d/2}2^{d-2\Delta}\Gamma(d/2-\Delta)}
\tag{1.2}
\]
(Part V, Theorem 1.2). Equivalently, for \(\Delta<d/2\) (with exceptional values by analytic continuation),
\[
\int_{S^d}[2\sin(\theta(x,y)/2)]^{-2\Delta}\,
   \frac{C_k^{(d-1)/2}(x\cdot y)}{C_k^{(d-1)/2}(1)}\,d\sigma(y)
   =
   \pi^{d/2}2^{d-2\Delta}\frac{\Gamma(\frac d2-\Delta)}{\Gamma(\Delta)}
   \frac{\Gamma(k+\Delta)}{\Gamma(k+d-\Delta)} ,
\tag{1.3}
\]
where \(C_k^{(\cdot)}\) are Gegenbauer polynomials and the case \(d=1\) is interpreted by the Chebyshev limit \(\lambda\to0\). Formula (1.3) is the classical Funk--Hecke/Riesz-kernel evaluation (archived as (1.11) in Part V); it is used as an input identity and is not claimed as new.

We shall take \(\Delta=-s\). Then \([2\sin(\theta/2)]^{2s}=|x-y|^{2s}\), and (1.3) gives the eigenvalues (0.3) for \(s<0\) initially. For fixed \(k\), the left side extends holomorphically in \(s\) to \(\operatorname{Re}s>-d/2\), because \(\log|x-y|\) is integrable on \(S^d\times S^d\) for \(\operatorname{Re}s>-d/2\), and the right side is meromorphic; equality extends to all \(s>0\), with removable singularities at integers. This proves (0.3).

**Archived separation.** Part V treats the positivity strip of \(P_\sigma\) and the first negative mode for \(d/2<\sigma<d/2+1\). Our range is \(\Delta=-s<0\), i.e. \(\sigma=-s-d/2<-d/2\), where
\[
P_{-s-d/2}^{S^d}=\kappa_{d,-s}\,K_s,\qquad
\kappa_{d,-s}=\frac{\Gamma(-s)}{\pi^{d/2}2^{d+2s}\Gamma(d/2+s)}
\tag{1.4}
\]
(at integer \(s\) both sides are read as the continuous limits; poles cancel in the product \(\kappa_{d,-s}K_s\)). Since \(\kappa_{d,-s}\) changes sign at integers \(s\), the inertia of \(K_s\) is not simply read off from the spectral multiplier \(P_\sigma\); in particular Part V does not contain the alternating finite/infinite index classification below. No theorem of the Krein I/II archives is used or reproved here.

---

## 2. Product formula and proof of Theorem 1

### Lemma 1 (product formula)

For every \(s>0\),
\[
\lambda_1(s)=-\frac{s\,\pi^{d/2}2^{d+2s}\Gamma(\frac d2+s)}{\Gamma(d+1+s)}<0,
\quad
\lambda_0(s)=\frac{d+s}{s}\,\bigl(-\lambda_1(s)\bigr),
\quad
\lambda_k(s)=\lambda_1(s)\prod_{j=1}^{k-1}\frac{j-s}{j+d+s}\quad(k\ge1).
\tag{2.1}
\]

**Proof.** Put \(\lambda_1=\pi^{d/2}2^{d+2s}\Gamma(\frac d2+s)/\Gamma(-s)\cdot\Gamma(1-s)/\Gamma(d+1+s)\). Since \(\Gamma(1-s)=(-s)\Gamma(-s)\), \(\lambda_1=-s\,\pi^{d/2}2^{d+2s}\Gamma(\frac d2+s)/\Gamma(d+1+s)<0\). For \(k\ge1\),
\[
\frac{\lambda_k(s)}{\lambda_1(s)}
=\frac{\Gamma(k-s)}{\Gamma(1-s)}\frac{\Gamma(d+1+s)}{\Gamma(k+d+s)}
=\prod_{j=1}^{k-1}\frac{j-s}{j+d+s},
\]
using \(\Gamma(z+k-1)/\Gamma(z)=\prod_{j=0}^{k-2}(z+j)\) with \(z=1-s\) and \(z=d+1+s\). Finally,
\[
\frac{\lambda_0(s)}{\lambda_1(s)}
=\frac{\Gamma(-s)}{\Gamma(d+s)}\frac{\Gamma(d+1+s)}{\Gamma(1-s)}
=-\frac{d+s}{s}.
\]
Integer values follow by continuity/removable limits. \(\square\)

For every \(k\ge1\),
\[
\frac{|\lambda_{k+1}(s)|}{|\lambda_k(s)|}=\frac{|k-s|}{d+s+k}<1
\tag{2.2}
\]
whenever the denominator is nonzero: if \(s\le k\), \(k-s<k+s+d\); if \(s>k\), \(s-k<s+k+d\). Thus the magnitudes strictly decrease until a zero occurs, and \(\lambda_1(s)\) is the unique most negative eigenvalue.

### 2.1 Sign rules

**Non-integer \(s\).** Write \(m=\lfloor s\rfloor\). Since \(\lambda_1<0\), (2.1) gives
\[
\operatorname{sgn}\lambda_k(s)=
\begin{cases}
(-1)^k,&0\le k\le m,\\[1mm]
(-1)^{m+1},&k\ge m+1.
\end{cases}
\tag{2.3}
\]
Indeed, for \(1\le k\le m\) the \(k-1\) factors \(j-s\) (\(1\le j\le k-1\)) are negative, so their product has sign \((-1)^{k-1}\), and multiplication by \(\lambda_1<0\) gives \((-1)^k\). For \(k=m+1\), all \(m\) factors are negative; for \(k\ge m+2\), the first \(m\) factors are negative and the remaining ones positive; in both cases multiplication by \(\lambda_1<0\) gives \((-1)^{m+1}\).

**Integer \(s=m\ge0\).** If \(m=0\), (2.1) gives \(\lambda_1(0)=0\), hence \(\lambda_k(0)=0\) for \(k\ge1\), while \(\lambda_0(0)=|S^d|>0\). If \(m\ge1\), the product in (2.1) contains the factor \(j=m\) exactly when \(k\ge m+1\); hence
\[
\lambda_k(m)\ne0\ (0\le k\le m),\qquad
\operatorname{sgn}\lambda_k(m)=(-1)^k,\qquad
\lambda_k(m)=0\ (k\ge m+1).
\tag{2.4}
\]
In particular \(\operatorname{Ran}K_m=\bigoplus_{k=0}^m\mathcal H_k\) and \(\ker K_m\) is infinite-dimensional.

### 2.2 Counting negative directions

Since \(K_s\) is diagonal with Hermitian eigenvalues \(\lambda_k(s)\) of multiplicity \(N_k\), \(n_-(K_s)\) is finite exactly when only finitely many \(\lambda_k(s)\) are negative, and then it is the sum of the multiplicities of the negative eigenvalues.

- If \(s\in(2j+1,2j+2)\) (so \(m=2j+1\) is odd), (2.3) says \(\lambda_k<0\) exactly for \(k=1,3,\dots,2j+1\), and \(\lambda_k>0\) for all \(k\ge m+1\). Thus \(n_-=\kappa_j\), \(n_0=0\), \(n_+=\infty\).
- If \(s\in(2j,2j+1)\) (so \(m=2j\) is even), (2.3) gives \(\lambda_k<0\) for every \(k\ge m+1\), hence \(n_-=\infty\); the positive modes are the even \(k\le m\), so \(n_+=\sum_{i=0}^{j}N_{2i}\) and \(n_0=0\).
- If \(s=m\) is an integer:
  - \(m=0\): \(n_-=0\), \(n_0=\infty\), \(n_+=1\);
  - \(m=2j+1\): negative modes are odd \(k\le2j+1\), so \(n_-=\kappa_j\); positive modes are even \(k\le2j\), so \(n_+=\sum_{i=0}^{j}N_{2i}\); \(n_0=\infty\);
  - \(m=2j+2\): negative modes are odd \(k\le2j+1\), so \(n_-=\kappa_j\); positive modes are even \(k\le2j+2\), so \(n_+=\sum_{i=0}^{j+1}N_{2i}\); \(n_0=\infty\).

This proves (0.6)--(0.7) and the inertia list, i.e. Theorem 1. \(\square\)

---

## 3. Mass regularization: proof of Theorem 2

### 3.1 Finiteness and the formula for \(\kappa(s,\mu)\)

By (2.1),
\[
|\lambda_k(s)|=\mu_c(s)\prod_{j=1}^{k-1}\frac{|j-s|}{j+d+s},
\qquad
\mu_c(s):=-\lambda_1(s)=\frac{s\,\pi^{d/2}2^{d+2s}\Gamma(\frac d2+s)}{\Gamma(d+1+s)}.
\tag{3.1}
\]
Combined with the Gamma-ratio asymptotics
\[
\frac{\Gamma(k+a)}{\Gamma(k+b)}=k^{a-b}\bigl(1+O(k^{-1})\bigr)
\qquad(k\to\infty),
\tag{3.2}
\]
one obtains
\[
|\lambda_k(s)|=A_d(s)\,k^{-(d+2s)}\bigl(1+O(k^{-1})\bigr),\qquad
A_d(s):=\frac{\pi^{d/2}2^{d+2s}\Gamma(\frac d2+s)}{|\Gamma(-s)|}
\tag{3.3}
\]
for non-integer \(s\); at integer \(s=m\), \(\lambda_k(m)=0\) for all \(k>m\).

If \(\mu>0\), then \(K_s+\mu I\) is a compact perturbation of \(\mu I\), with essential spectrum \(\{\mu\}\); its negative eigenspaces are those \(\mathcal H_k\) with \(\lambda_k(s)<-\mu\), and only finitely many such \(k\) exist because \(\lambda_k(s)\to0\). Hence (0.9) and \(n_+=\infty\) (all \(\lambda_k+\mu\to\mu>0\)). The nullity is finite because \(\lambda_k(s)\to0\) and \(|\lambda_k|\) is strictly decreasing for large \(k\) until a zero. If \(\mu<0\), then \(\lambda_k(s)+\mu<0\) for all sufficiently large \(k\), so \(n_-=\infty\).

When \(\mathfrak n(s,\mu)=0\), \(K_{s,\mu}\) is bounded and invertible; defining \(J_{s,\mu}\) by (0.10) gives a bounded self-adjoint involution commuting with \(K_s\), and
\[
\langle J_{s,\mu}K_{s,\mu}f,f\rangle
=\sum_{k\ge0}|\lambda_k(s)+\mu|\,\|P_{\mathcal H_k}f\|^2>0\quad(f\ne0).
\]
Moreover the spectral decomposition gives a fundamental decomposition of the nondegenerate Hermitian form \(\langle K_{s,\mu}\cdot,\cdot\rangle_{L^2}\): on \(H_-=\bigoplus_{\lambda_k+\mu<0}\mathcal H_k\) (finite-dimensional) it is negative definite, while on \(H_+=H_-^\perp\) it is positive definite and bounded above and below by positive constants (since the remaining eigenvalues are bounded away from \(0\)). Its fundamental symmetry is \(J_{s,\mu}=\operatorname{sgn}(K_{s,\mu})\); the associated Hilbert inner product is \(\langle |K_{s,\mu}|f,g\rangle_{L^2}\), equivalent to the original \(L^2\) inner product. Since \(K_s\) commutes with \(J_{s,\mu}\), it is self-adjoint in this Krein space. Thus the form is a Pontryagin form of index \(\kappa(s,\mu)\). If \(\mathfrak n(s,\mu)>0\), the kernel is \(\bigoplus_{\lambda_k(s)=-\mu}\mathcal H_k\), the radical, and dividing it out gives the nondegenerate quotient of index \(\kappa(s,\mu)\).

### 3.2 Sharp positivity threshold

By (2.2), \(\lambda_1(s)\) is the minimum of the spectrum and the eigenspace is \(\mathcal H_1\) (dimension \(N_1=d+1\)). Hence
\[
\langle K_s f,f\rangle\ge \lambda_1(s)\|f\|^2
\qquad\text{for all }f\in L^2(S^d),
\tag{3.4}
\]
with equality precisely on \(\mathcal H_1\). Therefore
\[
\mathcal Q_{s,\mu}(f)=\langle K_s f,f\rangle+\mu\|f\|^2\ge0\ \forall f
\quad\Longleftrightarrow\quad \mu\ge-\lambda_1(s)=\mu_c(s)>0,
\]
which is (0.12). At \(\mu=\mu_c(s)\), \(\ker K_{s,\mu_c}=\mathcal H_1\); for \(\mu>\mu_c\), all \(\lambda_k+\mu>0\) and \(K_{s,\mu}>0\); for \(\mu\) just below \(\mu_c\), only the eigenvalue \(\lambda_1\) satisfies \(\lambda_1+\mu<0\), so \(\kappa(s,\mu)=N_1=d+1\).

### 3.3 Low-mass limit and asymptotic ghost count

If \(s\in[2j+1,2j+2]\), the negative eigenvalues are precisely the odd \(k\le2j+1\), finitely many and bounded away from zero. For \(0<\mu<\min\{-\lambda_k(s):\lambda_k(s)<0\}\), all of them remain negative and all other eigenvalues remain positive, so \(\kappa(s,\mu)=\kappa_j\). This proves (0.13).

Now let \(s\in(2j,2j+1)\). Then \(m=2j\), and for \(k\ge m+1>s\), (2.1) gives \(\lambda_k(s)<0\) and
\[
-\lambda_k(s)=A_d(s)\frac{\Gamma(k-s)}{\Gamma(k+d+s)}
=A_d(s)k^{-p}\bigl(1+O(k^{-1})\bigr),\qquad p:=d+2s,
\]
by (3.2). Put \(K_\mu:=(A_d(s)/\mu)^{1/p}\). For large \(k\), the inequality \(-\lambda_k(s)>\mu\) is \(k<K_\mu(1+O(K_\mu^{-1}))\), so the boundary index satisfies \(k_*(\mu)=K_\mu+O(1)\). Using
\[
N_k=\frac{2}{(d-1)!}k^{d-1}\bigl(1+O(k^{-1})\bigr)\qquad(k\to\infty),
\tag{3.5}
\]
we get
\[
\kappa(s,\mu)
=\frac{2}{(d-1)!}\sum_{k\le k_*(\mu)}k^{d-1}\bigl(1+O(k^{-1})\bigr)+O(1)
=\frac{2}{d!}\,K_\mu^d\bigl(1+O(K_\mu^{-1})\bigr),
\]
which is (0.14). In particular \(\kappa(s,\mu)\to\infty\) as \(\mu\downarrow0\). Theorem 2 is proved. \(\square\)

---

## 4. Consequences and examples

### 4.1 Trace identities

For \(s>0\), (3.3) and (3.5) give \(\sum_k N_k|\lambda_k(s)|<\infty\), so \(K_s\) is trace class. The continuous kernel \(|x-y|^{2s}\) vanishes on the diagonal, so the classical trace formula for continuous trace-class kernels gives
\[
\operatorname{Tr}K_s=\int_{S^d}|x-x|^{2s}\,d\sigma(x)=0.
\]
Also
\[
\operatorname{Tr}(K_s^2)
=\int_{S^d}\int_{S^d}|x-y|^{4s}\,d\sigma(y)\,d\sigma(x)
=|S^d|\int_{S^d}|x-y|^{4s}\,d\sigma(y)
=|S^d|\,\lambda_0(2s).
\]
This proves (0.15). \(\square\)

### 4.2 Rank-one perturbations inside a spherical-harmonic channel

If \(\varphi\in\mathcal H_m\) is a unit vector and \(\beta\in\mathbb R\), the form
\[
\mathcal Q_{s,\mu;\beta}(f)
:=\langle K_s f,f\rangle+\mu\|f\|^2+\beta|\langle f,\varphi\rangle|^2
\]
is orthogonal-direct on \(\mathbb C\varphi\) and \(\{\varphi\}^\perp\): on \(\mathbb C\varphi\) the eigenvalue is \(\lambda_m(s)+\mu+\beta\), while on \(\{\varphi\}^\perp\) it is the restriction of \(\mathcal Q_{s,\mu}\). Thus the negative index is obtained from \(\kappa(s,\mu)\) by replacing the single eigenvalue \(\lambda_m(s)+\mu\) with \(\lambda_m(s)+\mu+\beta\). At \(\beta=-(\lambda_m(s)+\mu)\) the channel becomes neutral. This gives explicit finite-rank boundary potentials with exact neutrality thresholds.

### 4.3 Ghost interpretation

For \(1\le s\le2\) the indefinite form \(\langle K_s f,f\rangle\) has exactly the \(d+1\)-dimensional negative space \(\mathcal H_1\); the constant mode is positive. The mass threshold \(\mu_c(s)=-\lambda_1(s)\) is the first ghost-condensation point, with neutral space \(\mathcal H_1\). For \(s\in[2j+1,2j+2]\) the ghosts are exactly the odd spherical harmonics of degrees \(1,3,\dots,2j+1\); on the integer endpoints an infinite neutral subspace \(\bigoplus_{k\ge 2j+2}\mathcal H_k\) (odd endpoint) or \(\bigoplus_{k\ge2j+3}\mathcal H_k\) (even endpoint) appears. For \(0<s<1\) all non-constant harmonics are negative (the classical conditional negative-definiteness window), while every \(\mu>0\) leaves a finite number of ghosts whose count diverges as \(\mu\downarrow0\) according to (0.14).

---

## 5. Scope, limitations, and what is not claimed

1. **Object.** The results concern the integral operator with kernel \(|x-y|^{2s}\) on the round sphere \(S^d\), \(s>0\). They do not treat general Riemannian manifolds, general domains in \(\mathbb R^d\), restricted/spectral fractional Laplacians on \(\mathbb R^d\), or nonlocal boundary value problems in a ball beyond the spherical-harmonic operator (0.1).
2. **Parameter range.** Only \(s\ge0\) is covered; \(s=0\) is the rank-one positive kernel \(1\). Negative \(s\) makes the kernel singular and is not treated. The archived family \(P_\sigma\) is used only as the input kernel identity (1.2)--(1.3); no new assertion is made about \(P_\sigma\) outside the range corresponding to \(K_s\).
3. **Krein/Pontryagin statements.** For \(\mu>0\) noncritical, the form is literally a Pontryagin space on \(L^2(S^d)\). For \(\mu=0\) and non-integer finite windows, the form is nondegenerate with finite negative index but is not bounded below in \(L^2\); its completion in the form norm is the Pontryagin space. At integer endpoints the nullity is infinite and only the quotient by the kernel is finite-dimensional nondegenerate. No claim is made about other completions.
4. **Perturbations.** The exact thresholds are for scalar mass terms \(\mu I\) and, in §4.2, rank-one terms supported on a single spherical harmonic. General sign-changing continuous potentials and point interactions are not diagonalized here.
5. **Physics.** The words "ghost", "mass" and "Pontryagin index" are used in the linear-algebra/Krein-space sense only. No Gaussian field with covariance \(K_s\), no reflection-positivity statement, and no interacting model is claimed.
6. **Archived inputs.** Spherical-harmonic decomposition, the Funk--Hecke/Riesz kernel formula (1.3), and the kernel identity (1.2) are classical/archived inputs (Part V of `results/fractional_qft_string_findings.tex`; see `sources.md`). The new material is the product formula (0.4), the exact sign/inertia classification of Theorem 1, the mass regularization and sharp threshold/asymptotic law of Theorem 2, the Pontryagin-space realization, and the trace identities. No literature-priority claim is made.

---

## 6. Verification

`verify.py` performs deterministic symbolic and high-precision checks of:
- the multiplicity formula (0.2) and the values of \(\kappa_j\);
- the product formula (0.4), including integer limits and the relation \(\lambda_0/\lambda_1=-(d+s)/s\);
- the Funk--Hecke eigenvalue formula against direct numerical quadrature for \(d=1,2,3\);
- the sign rules (2.3)--(2.4) and the finite/infinite inertia classification;
- exact and numerical trace identities (0.15);
- the positivity threshold (0.12), the critical nullity \(\mathcal H_1\), and the asymptotic law (0.14).

The output is in `verify_output.txt` and ends with `ALL CHECKS PASSED`.
