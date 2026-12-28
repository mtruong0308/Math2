# Zero-mode obstruction and Stieltjes regularization for reflection positivity of the periodic Weyl fractional Gaussian covariance

**Member:** `m2` — **swarm:** `smy5apaiy` — **direction:** `d3`.

**Status.** Complete, self-contained proof of Theorems A and B below, with an
exact zeta-value obstruction for the zero-mode-free covariance and an exact
Stieltjes/Green-kernel proof of reflection positivity after mass
regularization. Deterministic verification is in `verify.py`; its saved
output `verify_output.txt` has 46 checks and ends with `ALL CHECKS PASSED`.
Imported/archived statements and classical facts are separated from the new
material in `sources.md`. No literature-priority claim is made.

---

## 1. Definitions and the archived starting point

Let \(\beta>0\) and let
\[
\mathbb T_\beta=\mathbb R/\beta\mathbb Z,\qquad
\omega_n=\frac{2\pi n}{\beta}\quad(n\in\mathbb Z).
\]
For \(f\in L^2(\mathbb T_\beta)\) write
\[
\widehat f_n:=\frac1\beta\int_0^\beta f(\tau)e^{-i\omega_n\tau}\,d\tau,
\qquad
f(\tau)=\sum_{n\in\mathbb Z}\widehat f_n e^{i\omega_n\tau}.
\]
The periodic Weyl fractional derivative of order \(\alpha>0\), with principal
branch and zero mode set to zero, is the Fourier multiplier
\[
(D_{W,\beta}^{\alpha}f)(\tau)
  =\sum_{n\ne0}(i\omega_n)^\alpha\widehat f_n e^{i\omega_n\tau},
\qquad
(i\omega_n)^\alpha
  =|\omega_n|^\alpha e^{i\,\operatorname{sgn}(n)\pi\alpha/2}.
\tag{1.1}
\]
This is the operator already defined in
`results/fractional_general_relativity_findings.tex`, equation (1.10), and
classified as the translation-invariant periodic fractional derivative in
Proposition 6.3 of that volume.  Its real Hermitian symbol
\[
\operatorname{Re}(i\omega_n)^\alpha
   =\cos\!\left(\frac{\pi\alpha}{2}\right)|\omega_n|^\alpha
\tag{1.2}
\]
is also the archived formula (3.6) of
`results/fractional_qft_string_findings/swarm_smy45encj_m8/report.md`.
What was explicitly left open there (same report, §9, item 6) is whether the
periodic Weyl operator with \(0<\alpha<1\) produces a reflection-positive
thermal Gaussian covariance on the circle.

For real \(u\in L^2(\mathbb T_\beta)\), pairing the \(n\) and \(-n\)
Fourier modes gives
\[
\int_0^\beta u(\tau)(D_{W,\beta}^{\alpha}u)(\tau)\,d\tau
 =2\beta\cos\!\left(\frac{\pi\alpha}{2}\right)
   \sum_{n=1}^{\infty}|\omega_n|^\alpha|\widehat u_n|^2.
\tag{1.3}
\]
Thus the real quadratic form of \(D_{W,\beta}^{\alpha}\) is positive on the
mean-zero subspace for \(0<\alpha<1\), vanishes identically on real fields
at \(\alpha=1\), and is negative on the mean-zero subspace for
\(1<\alpha<2\).  Equation (1.3) alone does not decide reflection positivity.

We use the reflection
\[
(\theta f)(\tau):=f(-\tau),\qquad \theta(\tau)=-\tau \pmod\beta,
\]
and the positive half-circle \(I:=(0,\beta/2)\).  For a translation-invariant
real covariance distribution
\[
C(\tau)=\sum_{n\in\mathbb Z}c_n e^{i\omega_n\tau},
\qquad c_{-n}=c_n\in\mathbb R,
\tag{1.4}
\]
the Osterwalder--Schrader quadratic form on real test functions supported in
\(I\) is
\[
Q_C(f):=\int_I\int_I f(s)f(t)\,C(s+t)\,ds\,dt.
\tag{1.5}
\]
Equivalently, with
\[
A_n(f):=\int_I f(s)e^{i\omega_n s}\,ds,
\tag{1.6}
\]
one has the absolutely convergent spectral expression
\[
Q_C(f)=\sum_{n\in\mathbb Z}c_n\,A_n(f)^2
\tag{1.7}
\]
whenever \(f\) is smooth and compactly supported in \(I\).  Reflection
positivity in the time direction means \(Q_C(f)\ge0\) for every real \(f\)
supported in \(I\).

---

## 2. Theorem A: the zero-mode-free periodic Weyl covariance is not reflection positive

The real Hermitian precision of \(D_{W,\beta}^{\alpha}\) for
\(0<\alpha<1\) is
\[
A_{\alpha}^{\mathrm H}=\cos\!\left(\frac{\pi\alpha}{2}\right)|D|^\alpha
\quad\text{on }L^2_0(\mathbb T_\beta),
\qquad
|D|^\alpha e^{i\omega_n\tau}=|\omega_n|^\alpha e^{i\omega_n\tau}.
\]
The Moore--Penrose covariance on the mean-zero subspace has nonzero-mode
coefficients proportional to \(|\omega_n|^{-\alpha}\).  The positive scalar
\(\sec(\pi\alpha/2)\) does not affect the sign of any quadratic form, so we
study the normalized pinned covariance
\[
C_\alpha^{(0)}(\tau)
  :=\sum_{n\in\mathbb Z\setminus\{0\}}|\omega_n|^{-\alpha}e^{i\omega_n\tau},
\qquad c_0:=0.
\tag{2.1}
\]
Equivalently, if one instead symmetrizes the inverse
\((D_{W,\beta}^{\alpha})^{-1}\), the nonzero coefficients become
\(\operatorname{Re}((i\omega_n)^{-\alpha})=
\cos(\pi\alpha/2)|\omega_n|^{-\alpha}\), which is a positive constant
multiple of (2.1) for fixed \(0<\alpha<1\).  Thus both natural real
symmetrizations have the same reflection-positivity sign.

### Theorem A (exact zero-mode obstruction)

Let \(\beta>0\) and \(0<\alpha<1\).  The pinned covariance
\(C_\alpha^{(0)}\) of (2.1) is **not** reflection positive on
\(\mathbb T_\beta\).  More precisely, for the half-circle indicator
\[
\mathbf 1_I(\tau)=\begin{cases}1,&0<\tau<\beta/2,\\0,&\text{otherwise},\end{cases}
\tag{2.2}
\]
one has the exact value
\[
\boxed{\displaystyle
Q_{C_\alpha^{(0)}}(\mathbf 1_I)
  =-8\left(\frac{\beta}{2\pi}\right)^{\alpha+2}
     \left(1-2^{-(\alpha+2)}\right)\zeta(\alpha+2)<0.}
\tag{2.3}
\]
The same formula holds with the exponent \(\alpha\) replaced by any
\(p>0\), for the pinned covariance \(c_n=|\omega_n|^{-p}\;(n\ne0)\), \(c_0=0\).
In particular, the negative value persists for a smooth real test function
supported in \(I\).

### Proof

For \(0<\alpha<1\), put \(f=\mathbf 1_I\) and
\[
A_n:=A_n(f)=\int_0^{\beta/2}e^{i\omega_n s}\,ds
   =\frac{e^{i\omega_n\beta/2}-1}{i\omega_n}
   =\frac{(-1)^n-1}{i\omega_n}.
\tag{2.4}
\]
If \(n\ne0\) is even, then \(A_n=0\).  If \(n\) is odd, then
\[
A_n=-\frac{2}{i\omega_n}=\frac{2i}{\omega_n},
\qquad
A_n^2=-\frac4{\omega_n^2}.
\tag{2.5}
\]
The zero-mode term is absent because \(c_0=0\).  The series below is
absolutely convergent since \(\alpha+2>1\); summing the pairs \(\pm n\)
for positive odd \(n\) gives
\[
\begin{aligned}
Q_{C_\alpha^{(0)}}(\mathbf 1_I)
 &=\sum_{n\ne0}|\omega_n|^{-\alpha}A_n^2\\
 &=2\sum_{\substack{n\ge1\\ n\ {\rm odd}}}
     |\omega_n|^{-\alpha}\left(-\frac4{\omega_n^2}\right)\\
 &=-8\sum_{\substack{n\ge1\\ n\ {\rm odd}}}
      \left(\frac{2\pi n}{\beta}\right)^{-(\alpha+2)}\\
 &=-8\left(\frac{\beta}{2\pi}\right)^{\alpha+2}
     \sum_{\substack{n\ge1\\ n\ {\rm odd}}}\frac1{n^{\alpha+2}}.
\end{aligned}
\tag{2.6}
\]
The odd Dirichlet series equals
\[
\sum_{\substack{n\ge1\\ n\ {\rm odd}}}n^{-s}
 =\zeta(s)-\sum_{k\ge1}(2k)^{-s}
 =(1-2^{-s})\zeta(s),
\tag{2.7}
\]
and \(s=\alpha+2>1\).  Substitution gives (2.3).  Every factor in (2.3)
except the leading minus sign is strictly positive, so
\(Q_{C_\alpha^{(0)}}(\mathbf 1_I)<0\).

Finally, the indicator is an \(L^2\) limit of smooth functions compactly
supported inside \(I\).  For real \(g\) and \(f\), with
\(G_n=A_n(g)\) and \(A_n=A_n(f)\), the weight
\(c_n=|\omega_n|^{-\alpha}\) is bounded on \(n\ne0\).  Hence, by
Cauchy--Schwarz,
\[
\begin{aligned}
|Q_C(g)-Q_C(f)|
 &\le \sum_{n\ne0}c_n|G_n-A_n|\,|G_n+A_n|\\
 &\le C_\alpha
 \left(\sum_{n\ne0}|G_n-A_n|^2\right)^{1/2}
 \left(\sum_{n\ne0}|G_n+A_n|^2\right)^{1/2}\\
 &=C'_\alpha\,\|g-f\|_{L^2}\|g+f\|_{L^2}.
\end{aligned}
\tag{2.8}
\]
Consequently the strictly negative value (2.3) persists under \(L^2\)
approximation by smooth compactly supported functions.  This proves
Theorem A.  The assertion for general \(p>0\) is identical: the series
\(\sum_{\mathrm{odd}}n^{-(p+2)}\) still converges absolutely. \(\square\)

---

## 3. Theorem B: any positive mass/zero-mode regularization restores reflection positivity

The obstruction in Theorem A concerns the singular pinned limit \(c_0=0\).
We now add a positive mass or, equivalently, a finite zero-mode variance.
Let \(q>0\) and define the precision eigenvalues
\[
a_{\alpha,q}(n):=q+|\omega_n|^\alpha\qquad(n\in\mathbb Z,
\ \omega_0=0),
\tag{3.1}
\]
so \(a_{\alpha,q}(0)=q>0\).  For \(0<\alpha<1\) this differs from the
Hermitian precision of \(D_{W,\beta}^{\alpha}\) only by a positive scalar
and a positive mass term.  The corresponding Gaussian covariance has
Fourier coefficients
\[
c_{\alpha,q}(n):=\frac1{q+|\omega_n|^\alpha}.
\tag{3.2}
\]
Thus \(c_{\alpha,q}(0)=1/q>0\).

### Theorem B (mass regularization is reflection positive)

Let \(\beta>0\), \(0<\alpha<1\), and \(q>0\).  The covariance kernel with
coefficients (3.2),
\[
C_{\alpha,q}(\tau)=\sum_{n\in\mathbb Z}
   \frac{e^{i\omega_n\tau}}{q+|\omega_n|^\alpha},
\tag{3.3}
\]
is reflection positive on \(\mathbb T_\beta\): for every real function \(f\)
supported in the half-circle \(I=(0,\beta/2)\),
\[
Q_{C_{\alpha,q}}(f)\ge0.
\tag{3.4}
\]
More explicitly, for smooth \(f\) compactly supported in \(I\),
\[
\boxed{\displaystyle
\begin{aligned}
Q_{C_{\alpha,q}}(f)
 &=\int_0^\infty \rho_{\alpha,q}(t)\,
   \frac{\beta}{4\sqrt t\,\sinh(\sqrt t\,\beta/2)}
   \Bigg[
     \left(\int_0^{\beta/2}
        f(s)e^{\sqrt t\,(\beta/4-s)}\,ds\right)^2\\
 &\hspace{46mm}
     +\left(\int_0^{\beta/2}
        f(s)e^{-\sqrt t\,(\beta/4-s)}\,ds\right)^2
   \Bigg]\,dt\ge0,
\end{aligned}}
\tag{3.5}
\]
where
\[
\rho_{\alpha,q}(t):=
\frac{\sin(\pi\alpha/2)}{\pi}\,
\frac{t^{\alpha/2}}
 {q^2+2q\,t^{\alpha/2}\cos(\pi\alpha/2)+t^{\alpha}}>0,
\qquad t>0.
\tag{3.6}
\]
Thus adding any positive mass \(m=(q)^{1/\alpha}>0\), or any positive
zero-mode precision \(q>0\), gives a reflection-positive Gaussian
covariance on the thermal circle.

### Proof

We establish two elementary lemmas.

#### Lemma 1 (Stieltjes representation)

Let \(0<\beta_0<1\) and \(q>0\).  For every \(z\ge0\),
\[
\frac{1}{q+z^{\beta_0}}
 =\int_0^\infty \frac{\rho_{\beta_0,q}(t)}{z+t}\,dt,
\qquad
\rho_{\beta_0,q}(t):=
\frac{\sin(\pi\beta_0)}{\pi}\,
\frac{t^{\beta_0}}
 {q^2+2q\,t^{\beta_0}\cos(\pi\beta_0)+t^{2\beta_0}}.
\tag{3.7}
\]
The same identity holds for \(z\in\mathbb C\setminus(-\infty,0]\) with the
principal branch of \(z^{\beta_0}\).

**Proof of Lemma 1.**  Put \(E=e^{i\pi\beta_0}\).  For \(t>0\), the
upper and lower boundary values of \(f(z)=1/(q+z^{\beta_0})\) at
\(z=-t\) are
\[
f_+(-t)=\frac{1}{q+t^{\beta_0}E},\qquad
f_-(-t)=\frac{1}{q+t^{\beta_0}E^{-1}}.
\]
The algebraic identity
\[
f_+(-t)-f_-(-t)
 =\frac{t^{\beta_0}(E^{-1}-E)}
        {(q+t^{\beta_0}E)(q+t^{\beta_0}E^{-1})}
 =-2\pi i\,\rho_{\beta_0,q}(t)
\tag{3.8}
\]
follows from \(E^{-1}-E=-2i\sin(\pi\beta_0)\); it is verified
symbolically in `verify.py`.  The denominator in (3.7) equals
\[
|q+t^{\beta_0}e^{i\pi\beta_0}|^2
 =(q+t^{\beta_0}\cos\pi\beta_0)^2
   +(t^{\beta_0}\sin\pi\beta_0)^2>0,
\tag{3.9}
\]
because \(0<\beta_0<1\) implies \(\sin(\pi\beta_0)>0\).  Define
\[
H(z):=\int_0^\infty\frac{\rho_{\beta_0,q}(t)}{z+t}\,dt,
\qquad z\in\mathbb C\setminus(-\infty,0].
\]
The integral converges locally uniformly away from the cut: as \(t\downarrow0\)
the density behaves like \(t^{\beta_0}\), and as \(t\to\infty\) it behaves
like \(t^{-\beta_0}\).  The boundary jump of \(H\) across \((-t,0)\) is
\(-2\pi i\rho_{\beta_0,q}(t)\), exactly as in (3.8).  Hence \(f-H\)
extends across the open negative real axis; it is bounded near \(0\) because
\(\beta_0>0\), and both \(f(z)=O(|z|^{-\beta_0})\) and
\(H(z)=O(|z|^{-\beta_0})\), in particular both tend to \(0\) as
\(|z|\to\infty\).  Thus \(f-H\) is entire and tends to \(0\) at infinity,
so it is identically zero by Liouville's theorem.  Evaluating the
Stieltjes integral at \(z=0\) also converges and yields \(1/q\).  This proves
Lemma 1. \(\square\)

#### Lemma 2 (massive circle Green kernel and positive rank-two form)

For \(\mu>0\), the periodic Green kernel of \(-\partial_\tau^2+\mu^2\) on
\(\mathbb T_\beta\) is
\[
G_{\beta,\mu}(\tau)
 :=\sum_{n\in\mathbb Z}\frac{e^{i\omega_n\tau}}{\omega_n^2+\mu^2}
 =\frac{\beta}{2\mu\sinh(\mu\beta/2)}
   \cosh\!\left(\mu\left(\frac{\beta}{2}-|\tau|\right)\right),
 \qquad |\tau|\le\beta.
\tag{3.10}
\]
For \(s,t\in(0,\beta/2)\), so that \(s+t\in(0,\beta)\),
\[
\boxed{\displaystyle
G_{\beta,\mu}(s+t)
 =\frac{\beta}{4\mu\sinh(\mu\beta/2)}
 \left[
   e^{\mu(\beta/4-s)}e^{\mu(\beta/4-t)}
  +e^{-\mu(\beta/4-s)}e^{-\mu(\beta/4-t)}
 \right].}
\tag{3.11}
\]
Consequently, for every real \(f\),
\[
\boxed{\displaystyle
Q_{G_{\beta,\mu}}(f)
 =\frac{\beta}{4\mu\sinh(\mu\beta/2)}
 \left[
   \left(\int_0^{\beta/2}f(s)e^{\mu(\beta/4-s)}\,ds\right)^2
  +\left(\int_0^{\beta/2}f(s)e^{-\mu(\beta/4-s)}\,ds\right)^2
 \right]\ge0.}
\tag{3.12}
\]

**Proof of Lemma 2.**  The candidate in (3.10) is even, periodic, solves
\((-\partial_\tau^2+\mu^2)G=0\) away from \(\tau=0\), has a derivative jump
\(G'(0+)-G'(0-)=-2\mu C\) with
\(C=\beta/(2\mu\sinh(\mu\beta/2))\), and therefore
\((-\partial_\tau^2+\mu^2)G=\beta\,\delta_0\) on the circle, which is the
Fourier-series identity \(\sum_{n\in\mathbb Z}e^{i\omega_n\tau}
=\beta\sum_{k\in\mathbb Z}\delta(\tau-k\beta)\).  Uniqueness holds for
\(\mu>0\).  Equation (3.11) is the identity
\[
\cosh(X+Y)=\frac12\left(e^Xe^Y+e^{-X}e^{-Y}\right)
\]
with \(X=\mu(\beta/4-s)\), \(Y=\mu(\beta/4-t)\).  Integrating
\(f(s)G_{\beta,\mu}(s+t)f(t)\) gives (3.12). \(\square\)

#### Completion of the proof of Theorem B

Set \(\beta_0:=\alpha/2\in(0,1/2)\subset(0,1)\) and put
\(s=\omega_n^2\ge0\).  Then
\[
|\omega_n|^\alpha=(\omega_n^2)^{\alpha/2}=s^{\beta_0},
\]
so Lemma 1 gives
\[
c_{\alpha,q}(n)
 =\frac{1}{q+(\omega_n^2)^{\beta_0}}
 =\int_0^\infty
   \frac{\rho_{\alpha,q}(t)}{\omega_n^2+t}\,dt,
\qquad
\rho_{\alpha,q}(t)=\rho_{\beta_0,q}(t)\ge0,
\tag{3.13}
\]
with \(\rho_{\alpha,q}\) exactly as in (3.6).

Let \(f\in C_c^\infty(0,\beta/2)\) be real.  Its Fourier coefficients
\(A_n=A_n(f)\) decay faster than any power, and
\[
\sum_{n\in\mathbb Z}|A_n|^2c_{\alpha,q}(n)<\infty,
\]
so the substitution of (3.13) into (1.7) is justified by Tonelli/Fubini
on the absolute series:
\[
\begin{aligned}
Q_{C_{\alpha,q}}(f)
 &=\sum_{n\in\mathbb Z}A_n^2c_{\alpha,q}(n)\\
 &=\sum_{n\in\mathbb Z}A_n^2\int_0^\infty
     \frac{\rho_{\alpha,q}(t)}{\omega_n^2+t}\,dt\\
 &=\int_0^\infty\rho_{\alpha,q}(t)
    \left[\sum_{n\in\mathbb Z}
      \frac{A_n^2}{\omega_n^2+t}\right]dt\\
 &=\int_0^\infty\rho_{\alpha,q}(t)\,
    Q_{G_{\beta,\sqrt t}}(f)\,dt.
\end{aligned}
\tag{3.14}
\]
Here the bracket is the double integral of \(f\) against
\(G_{\beta,\sqrt t}(s+t)\), i.e. its spectral expansion.  By Lemma 2 the
bracket is nonnegative for every \(t>0\), and by (3.6) the density
\(\rho_{\alpha,q}(t)\) is strictly positive.  This proves (3.5) and hence
\(Q_{C_{\alpha,q}}(f)\ge0\) on a dense core of test functions.  Reflection
positivity extends to all supported \(L^2\) test functions by the same
continuity argument (2.8), since the coefficients \(c_{\alpha,q}(n)\) are
bounded. \(\square\)

### Remark 3.1 (range of the Stieltjes mechanism)

The proof of Lemma 1 works for every \(0<\beta_0<1\), i.e. for
\[
\frac{1}{q+|\omega_n|^{p}},\qquad 0<p<2,
\tag{3.15}
\]
because \(p=2\beta_0\).  For \(p=2\), (3.15) is simply the local massive
Green resolvent \((q+\omega_n^2)^{-1}\), which is nonnegative by Lemma 2
with \(\mu=\sqrt q\).  Thus (3.2) is a Stieltjes-type sufficient class for
reflection positivity on the circle for all \(0<p\le2\).  We do not claim a
necessary classification of all reflection-positive kernels here.

---

## 4. Sharpness, endpoints, and interpretation

1. **The literal zero-mode-free periodic Weyl model fails.**  For every
   \(0<\alpha<1\), the symmetrized real precision of
   \(D_{W,\beta}^{\alpha}\) is positive on the mean-zero subspace, but the
   natural Moore--Penrose covariance (2.1) fails reflection positivity
   (Theorem A).  The negative direction is explicitly the half-circle
   indicator (and any smooth approximation to it), with exact value (2.3).
   Positivity of the Hermitian symbol is therefore **not** sufficient for
   reflection positivity.

2. **Squaring the derivative does not cure the pinned obstruction.**  If
   one uses \(D_{W,\beta}^{\alpha*}D_{W,\beta}^{\alpha}=|D|^{2\alpha}\)
   and removes the zero mode, the pinned covariance coefficients are
   \(|\omega_n|^{-2\alpha}\) with \(c_0=0\).  This is the general
   \(p=2\alpha>0\) case of Theorem A, and (2.3) with \(\alpha\) replaced by
   \(2\alpha\) is still strictly negative.  Hence squaring the Weyl
   derivative alone does not restore reflection positivity.

3. **Any positive mass restores positivity.**  For every \(q>0\),
   Theorem B proves reflection positivity of (3.3).  For physical mass
   \(m>0\), \(q=m^\alpha>0\) (and the same for the squared operator with
   \(q=m^{2\alpha}\)).  This resolves the positive side of the open model:
   a positive zero-mode variance must be retained.

4. **The \(q\downarrow0\) limit is not the pinned covariance.**  In (3.3),
   \(c_{\alpha,q}(0)=1/q\to\infty\) as \(q\downarrow0\), while for each
   fixed \(n\ne0\), \(c_{\alpha,q}(n)\to|\omega_n|^{-\alpha}\).  Thus the
   massless limit retains an infinitely dispersed zero mode and remains
   reflection positive for every \(q>0\); the pinned choice \(c_0=0\) is a
   discontinuous boundary condition, not a limit of the positive-mass
   family.  The zero and nonzero modes cannot be separated in the
   positivity proof.

5. **Upper endpoint of the real Hermitian action.**  For \(1<\alpha<2\),
   \(\cos(\pi\alpha/2)<0\) by (1.2), so (1.3) is negative definite on the
   mean-zero subspace; no positive Gaussian measure with that precision
   exists.  At \(\alpha=1\), \(\cos(\pi/2)=0\) and (1.3) vanishes
   identically on real fields.  Thus in the interval \(0<\alpha\le2\) the
   real Hermitian quadratic form is positive only for \(0<\alpha<1\) and
   degenerate at \(\alpha=1\).  At \(\alpha=0\) the precision symbol is
   constant on nonzero modes; the pinned covariance is the distribution
   \(\beta\delta_0-1\) (Fourier coefficients \(c_n=1\) for \(n\ne0\),
   \(c_0=0\)), and the \(p\downarrow0\) limit of (2.3) is
   \(-8(1-\tfrac14)\zeta(2)=-\pi^2<0\).

6. **What is settled relative to the archived open question.**  The report
   `results/fractional_qft_string_findings/swarm_smy45encj_m8/report.md`,
   §9 item 6, asks whether the periodic Weyl fractional derivative with
   \(0<\alpha<1\) gives a positive transfer matrix/OS measure on the thermal
   circle.  The answer proved here is sharp: with its zero mode literally
   set to zero and the real Hermitian precision, **no**; with any positive
   mass/zero-mode regularization, **yes** (reflection positivity holds).
   The Stieltjes proof also identifies a concrete sufficient class of
   memory/precision kernels, (3.15), for \(0<p\le2\).

---

## 5. Scope, limitations, and what is not claimed

* **Archived inputs not re-claimed.**  The periodic Weyl operator (1.1),
  the Fourier-multiplier classification, and the Hermitian symbol (1.2) are
  archived in `results/fractional_general_relativity_findings.tex`
  (equation (1.10) and Proposition 6.3) and
  `results/fractional_qft_string_findings/swarm_smy45encj_m8/report.md`
  (equation (3.6) and §9 item 6).  The Stieltjes inversion formula, the
  Fourier solution of the massive Green equation, and the
  Osterwalder--Schrader definition of reflection positivity are classical
  facts, listed separately in `sources.md`.

* **New content.**  (i) The exact obstruction formula (2.3) for the
  zero-mode-free covariance and its general-\(p\) extension; (ii) the
  exact Stieltjes density (3.6) and the positive matrix/rank-two proof
  (3.5) of Theorem B for the periodic Weyl mass regularization; (iii) the
  resulting sharp distinction between pinned zero mode and positive mass
  regularization on the thermal circle.

* **What is not claimed.**  This is a free Gaussian reflection-positivity
  theorem in one Euclidean time dimension.  No interacting model, no
  spatial dimensions, no full Osterwalder--Schrader reconstruction theorem
  beyond the reflection-positivity condition, and no Lorentzian QFT
  construction is proved.  We do not classify all Bernstein/subordination
  memory kernels, only show the explicit Stieltjes class \(0<p\le2\).
  We make no claim about periodic finite-size lattice analogues beyond what
  is implied by the sampling of the continuum covariance, and no
  literature-priority claim.  The result does not assert that the
  fractional Weyl model is a physically viable replacement for local QFT.

---

## 6. Deterministic verification

`verify.py` (Python, exact SymPy algebra plus deterministic
mpmath/numpy checks; no randomness) checks:

1. the paired Weyl symbol identity
   \((i\omega)^\alpha+(-i\omega)^\alpha
    =2|\omega|^\alpha\cos(\pi\alpha/2)\) and the sign of the cosine on
   \((0,1)\) and \((1,2)\);
2. the exact half-circle Fourier coefficients
   \(A_n=i\beta/(\pi n)\) for odd \(n\) and \(A_n=0\) for nonzero even
   \(n\), the paired expression in (2.6), and negativity of (2.3) for
   several rational/decimal \(\alpha\) and general \(p\);
3. the exact boundary-jump algebra (3.8) and positivity of the Stieltjes
   denominator, with high-precision quadrature confirmation of (3.7) for
   several \((\beta_0,q,z)\), including the zero-mode value \(z=0\);
4. the hyperbolic rank-two factorization (3.11), the Fourier/eigenfunction
   Green formula (3.10), and positivity of the rank-two quadratic form;
5. an exact assembled Fubini benchmark at \(\alpha=\tfrac12\), \(\beta=2\pi\),
   \(q=1\): the direct Fourier sum of the massive covariance and the
   Stieltjes/Green integral (3.14) agree to high precision, and a sampled
   kernel matrix is positive semidefinite.

The saved output `verify_output.txt` ends with the required line
`ALL CHECKS PASSED`.
