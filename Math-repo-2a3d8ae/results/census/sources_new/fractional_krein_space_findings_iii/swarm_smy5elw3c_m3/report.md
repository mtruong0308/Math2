# Sharp reflection-positivity threshold for the spectral fractional Dirichlet Gaussian covariance on an interval

**Member:** `m3` — **swarm:** `smy5elw3c` — **direction:** `d6`.

**Status.** Complete, self-contained proof of Theorem 1 below. The deterministic
verification script `verify.py` (saved output in `verify_output.txt`) checks
the symbolic identities and high-precision numerical inequalities; its output
ends with `ALL CHECKS PASSED`. Archived/classical facts are separated from
the new material in `sources.md`. No literature-priority claim is made.

---

## 1. Setting, the reflection form, and the theorem

Let \(A\) be the Dirichlet Laplacian on \((0,1)\),
\[
A=-\frac{d^{2}}{dx^{2}},\qquad
D(A)=H^{2}(0,1)\cap H^{1}_{0}(0,1),
\]
with orthonormal eigenbasis
\[
\phi_{n}(x)=\sqrt{2}\,\sin(n\pi x),\qquad
A\phi_{n}=(n\pi)^{2}\phi_{n}\qquad(n\ge 1).
\tag{1.1}
\]
For \(p>0\) let
\[
C_{p}:=A^{-p},\qquad
C_{p}(x,y)=\sum_{n=1}^{\infty}(n\pi)^{-2p}\phi_{n}(x)\phi_{n}(y)
=2\sum_{n=1}^{\infty}(n\pi)^{-2p}\sin(n\pi x)\sin(n\pi y).
\tag{1.2}
\]
The kernel \(C_{p}\) is understood in the distributional/eigenfunction-expansion
sense. It is the covariance kernel of the centred fractional Gaussian field on
\((0,1)\) with Dirichlet endpoints and precision operator \(A^{p}\); the extreme
cases are \(C_{1}(x,y)=\min(x,y)-xy\) (Brownian bridge) and \(p=0\), where
\(C_{0}\) is the identity distribution.

Let
\[
I:=(0,\tfrac12),\qquad
(\theta f)(x):=f(1-x).
\tag{1.3}
\]
For a real test function \(f\) supported in \(I\), put
\[
Q_{p}(f):=\int_{I}\int_{I}f(x)f(y)\,C_{p}(x,1-y)\,dx\,dy.
\tag{1.4}
\]
For \(f\in C_{c}^{\infty}(I)\) one has, by \(\sin(n\pi(1-y))=(-1)^{n+1}\sin(n\pi y)\),
\[
Q_{p}(f)
 =2\sum_{n=1}^{\infty}(-1)^{n+1}(n\pi)^{-2p}c_{n}(f)^{2},
\qquad
c_{n}(f):=\int_{0}^{1/2}f(x)\sin(n\pi x)\,dx,
\tag{1.5}
\]
the series being absolutely convergent for every \(p>0\) because
\(c_{n}(f)=O(n^{-\infty})\) for \(f\in C_{c}^{\infty}(I)\). When \(p>1/2\)
the reflected kernel \(K_{p}(x,y):=C_{p}(x,1-y)\) is continuous on
\(\overline I\times\overline I\), so \(Q_{p}\) extends continuously to
\(L^{2}(I)\). Reflection positivity of \(C_{p}\) with respect to the midpoint
reflection \(\theta\) means \(Q_{p}(f)\ge 0\) for all such \(f\).

### Theorem 1 (sharp threshold)

Let \(A\), \(C_{p}\), and \(Q_{p}\) be as above.

1. **Positivity for \(0<p\le 1\).** For every \(0<p\le1\), \(Q_{p}(f)\ge0\)
   for all real \(f\) supported in \(I\) (and for all \(f\in L^{2}(I)\) in
   the continuous-kernel range \(p>1/2\)). More precisely:
   * if \(0<p<1\), then \(Q_{p}\) is given by the positive integral
     \[
     Q_{p}(f)=\frac{\sin(\pi p)}{\pi}
     \int_{0}^{\infty}t^{-p}
     \frac{\left(\int_{0}^{1/2}f(x)\sinh(\sqrt t\,x)\,dx\right)^{2}}
          {\sqrt t\,\sinh(\sqrt t)}\,dt
     \ge 0,
     \tag{1.6}
     \]
     and \(Q_{p}(f)=0\) implies \(f=0\) (strict positive definiteness on
     \(C_{c}^{\infty}(I)\));
   * at the endpoint \(p=1\),
     \[
     C_{1}(x,1-y)=xy\qquad(x,y\in I),\qquad
     Q_{1}(f)=\left(\int_{0}^{1/2}x f(x)\,dx\right)^{2}\ge0,
     \tag{1.7}
     \]
     a positive rank-one form whose kernel consists of the functions
     orthogonal to \(x\) on \(I\).
2. **Failure for every \(p>1\).** For every \(p>1\) there is a real test
   function supported in \(I\) with \(Q_{p}(f)<0\); hence \(C_{p}\) is not
   reflection positive. Explicit witnesses are:
   * for \(1<p<2\),
     \[
     f_{0}(x)=x-\frac13,\qquad
     Q_{p}(f_{0})=
     \frac{\sin(\pi p)}{\pi}
     \int_{0}^{\infty}t^{-p}
     \frac{\left(\int_{0}^{1/2}(x-\frac13)\sinh(\sqrt t\,x)\,dx\right)^{2}}
          {\sqrt t\,\sinh(\sqrt t)}\,dt<0;
     \tag{1.8}
     \]
   * for \(p\ge2\),
     \[
     g(x)=2\sin(3\pi x),\qquad Q_{p}(g)<0.
     \tag{1.9}
     \]
   In particular, among all \(p>0\), reflection positivity holds **if and only
   if** \(0<p\le1\). (If one includes \(p=0\), the reflected form is
   identically zero for test functions supported in the open half-interval,
   hence nonnegative.)

The two failure ranges meet at the endpoint \(p=2\), where the spectral
kernel becomes a polynomial; this is discussed in Remark 4 below.

---

## 2. Resolvent Green kernel and its reflection factorization

For \(t>0\) put \(k=\sqrt t\). The kernel of \((A+t)^{-1}\) is
\[
G_{k}(x,z)=\frac{\sinh(k\min(x,z))\,\sinh(k(1-\max(x,z)))}{k\sinh k}.
\tag{2.1}
\]
Indeed, for fixed \(z\in(0,1)\), \(G_{k}(\cdot,z)\) solves
\((-\partial_{x}^{2}+k^{2})u=0\) on \((0,z)\) and \((z,1)\), satisfies
\(G_{k}(0,z)=G_{k}(1,z)=0\), is continuous at \(x=z\), and its derivative has
the jump
\[
\partial_{x}G_{k}(z+,z)-\partial_{x}G_{k}(z-,z)
=-\frac{\sinh(kz)\cosh(k(1-z))+\cosh(kz)\sinh(k(1-z))}{\sinh k}
=-1,
\]
which is the jump of the Green function of \(-\partial_{x}^{2}+k^{2}\).

Now let \(x,y\in I=(0,1/2)\) and set \(z=1-y\in(1/2,1)\). Then \(x<z\), so
\(\min(x,z)=x\), \(\max(x,z)=z\), and \(1-\max(x,z)=y\). Formula (2.1)
therefore factorizes on the reflected square:
\[
G_{k}(x,1-y)=\frac{\sinh(kx)\sinh(ky)}{k\sinh k},
\qquad x,y\in I.
\tag{2.2}
\]
Consequently, for every real \(f\) supported in \(I\),
\[
\int_{I}\int_{I}f(x)f(y)\,G_{k}(x,1-y)\,dx\,dy
 =\frac{1}{k\sinh k}
   \left(\int_{0}^{1/2}f(x)\sinh(kx)\,dx\right)^{2}\ge0.
\tag{2.3}
\]
This rank-one positivity of the reflected *resolvent* kernel is the key
positivity mechanism for \(0<p\le1\) (and, with a sign reversal after a
finite difference in \(p\), the obstruction mechanism for \(1<p<2\)).

---

## 3. Proof of positivity for \(0<p\le1\)

### 3.1 The range \(0<p<1\)

For \(0<p<1\) and \(\lambda>0\), the Beta integral gives
\[
\int_{0}^{\infty}\frac{t^{-p}}{\lambda+t}\,dt
 =\lambda^{-p}\int_{0}^{\infty}\frac{s^{-p}}{1+s}\,ds
 =\lambda^{-p}\frac{\pi}{\sin(\pi(1-p))}
 =\lambda^{-p}\frac{\pi}{\sin(\pi p)}.
\tag{3.1}
\]
Hence, in the functional calculus of the nonnegative self-adjoint operator \(A\),
\[
A^{-p}=\frac{\sin(\pi p)}{\pi}\int_{0}^{\infty}t^{-p}(A+t)^{-1}\,dt.
\tag{3.2}
\]
The integral converges in operator norm: near \(t=0\), the norm of
\((A+t)^{-1}\) is at most \(\pi^{-2}\) and \(\int_{0}^{1}t^{-p}dt<\infty\);
near \(t=\infty\), the norm is at most \(t^{-1}\) and
\(\int_{1}^{\infty}t^{-p-1}dt<\infty\). Passing to the reflected quadratic
form using (2.2) and (2.3) yields (1.6). Since \(\sin(\pi p)>0\) and the
integrand in (1.6) is nonnegative, \(Q_{p}(f)\ge0\).

If \(Q_{p}(f)=0\), then
\(\int_{0}^{1/2}f(x)\sinh(kx)\,dx=0\) for all \(k>0\). The function
\(k\mapsto\int_{0}^{1/2}f(x)\sinh(kx)\,dx\) is entire, so all its odd
moments \(\int_{0}^{1/2}x^{2m+1}f(x)\,dx\) vanish. For
\(f\in C_{c}^{\infty}(I)\), supported in some \([a,b]\subset(0,1/2)\), the
substitution \(y=x^{2}\) and the Weierstrass theorem show that the odd
monomials \(x^{2m+1}=x\,y^{m}\) have dense linear span in \(C[a,b]\). Thus
\(f=0\). This proves strict positivity for \(0<p<1\) on \(C_{c}^{\infty}(I)\).

### 3.2 The endpoint \(p=1\)

For \(p=1\), \(C_{1}=A^{-1}\) is the Green function of the Dirichlet
Laplacian:
\[
C_{1}(x,z)=\min(x,z)-xz.
\tag{3.3}
\]
Indeed, as a function of \(x\) it vanishes at \(x=0,1\), is continuous at
\(x=z\), is linear on each side, and has derivative jump
\(\partial_{x}C_{1}(z+,z)-\partial_{x}C_{1}(z-,z)=-1\). If
\(x,y\in I\), then \(x<1-y\), so
\[
C_{1}(x,1-y)=\min(x,1-y)-x(1-y)=x-x(1-y)=xy.
\]
Therefore
\[
Q_{1}(f)=\int_{I}\int_{I}f(x)f(y)\,xy\,dx\,dy
 =\left(\int_{0}^{1/2}x f(x)\,dx\right)^{2}\ge0.
\tag{3.4}
\]
This proves part 1 of Theorem 1.

---

## 4. Proof of failure for \(p>1\)

### 4.1 The range \(1<p<2\): a finite-difference resolvent identity

For \(1<p<2\) and \(\lambda>0\),
\[
\int_{0}^{\infty}t^{-p}\left(\frac{1}{\lambda+t}-\frac{1}{\lambda}\right)\,dt
 =-\frac{1}{\lambda}\int_{0}^{\infty}\frac{t^{1-p}}{\lambda+t}\,dt.
\]
Putting \(t=\lambda s\) and using the Beta integral (now with exponent
\(1-p\in(-1,0)\)) gives
\[
\int_{0}^{\infty}\frac{t^{1-p}}{\lambda+t}\,dt
 =\lambda^{1-p}\int_{0}^{\infty}\frac{s^{1-p}}{1+s}\,ds
 =\lambda^{1-p}\,\frac{\pi}{\sin(\pi(2-p))}
 =-\lambda^{1-p}\frac{\pi}{\sin(\pi p)},
\]
where \(\sin(\pi(2-p))=-\sin(\pi p)\). Hence
\[
\lambda^{-p}
 =\frac{\sin(\pi p)}{\pi}
 \int_{0}^{\infty}t^{-p}
 \left(\frac{1}{\lambda+t}-\frac{1}{\lambda}\right)\,dt,
 \qquad 1<p<2.
\tag{4.1}
\]
For \(1<p<2\) the integral converges in operator norm: as \(t\to0\),
\[
(A+t)^{-1}-A^{-1}=-tA^{-1}(A+t)^{-1}=O(t),
\]
and \(t^{1-p}\) is integrable at \(0\); as \(t\to\infty\),
\(\|(A+t)^{-1}-A^{-1}\|\le 2\|A^{-1}\|\), and \(t^{-p}\) is integrable at
infinity. Thus, by the spectral theorem,
\[
A^{-p}=\frac{\sin(\pi p)}{\pi}
 \int_{0}^{\infty}t^{-p}\big((A+t)^{-1}-A^{-1}\big)\,dt,
 \qquad 1<p<2.
\tag{4.2}
\]
Taking the reflected quadratic form, using (2.2)--(2.3) for the resolvent and
(3.3)--(3.4) for \(A^{-1}\), gives, for every real \(f\) supported in \(I\),
\[
Q_{p}(f)=\frac{\sin(\pi p)}{\pi}\int_{0}^{\infty}t^{-p}
\left[
 \frac{\left(\int_{0}^{1/2}f(x)\sinh(\sqrt t\,x)\,dx\right)^{2}}
      {\sqrt t\,\sinh(\sqrt t)}
 -\left(\int_{0}^{1/2}x f(x)\,dx\right)^{2}
\right]dt.
\tag{4.3}
\]
Now choose
\[
f_{0}(x)=x-\frac13.
\]
Then
\[
\int_{0}^{1/2}x f_{0}(x)\,dx
 =\int_{0}^{1/2}x\left(x-\frac13\right)dx
 =\frac{1}{24}-\frac{1}{24}=0.
\tag{4.4}
\]
Let \(F(k):=\int_{0}^{1/2}(x-\frac13)\sinh(kx)\,dx\). Termwise expansion of
\(\sinh(kx)\) (justified by uniform convergence on compacts in \(k\)) gives
\[
F(k)=\sum_{m=0}^{\infty}\frac{k^{2m+1}}{(2m+1)!}
\left(\frac{(1/2)^{2m+3}}{2m+3}
      -\frac{1}{3}\frac{(1/2)^{2m+2}}{2m+2}\right).
\]
The \(m=0\) coefficient is \(1/24-1/24=0\), while for \(m\ge1\) the bracket is
\[
\left(\frac12\right)^{2m+2}
\left(\frac{1}{2(2m+3)}-\frac{1}{3(2m+2)}\right)
 =\left(\frac12\right)^{2m+2}
  \frac{m}{3(2m+3)(2m+2)}>0.
\tag{4.5}
\]
Therefore \(F(k)>0\) for every \(k>0\). In particular \(F\) is not identically
zero. Substituting (4.4) into (4.3), the bracket in (4.3) equals
\(F(\sqrt t)^{2}/(\sqrt t\sinh\sqrt t)>0\) for every \(t>0\), and the weight
\(t^{-p}>0\) is integrable. Since \(\sin(\pi p)<0\) for \(1<p<2\), we obtain
\[
Q_{p}(f_{0})<0,\qquad 1<p<2.
\tag{4.6}
\]
This is (1.8). For \(p\in(1,2)\), \(K_{p}(x,y)=C_{p}(x,1-y)\) is continuous
on \(\overline I^{2}\), so \(Q_{p}\) is continuous in \(L^{2}(I)\); multiplying
\(f_{0}\) by a smooth cutoff supported in \(I\) and converging to \(f_{0}\) in
\(L^{2}(I)\) yields a \(C_{c}^{\infty}(I)\) witness with negative \(Q_{p}\)
as well.

### 4.2 The range \(p\ge2\): the single-mode witness \(g(x)=2\sin(3\pi x)\)

Let
\[
g(x)=2\sin(3\pi x),\qquad x\in I,
\]
and extend it by zero to \((0,1)\). Its sine coefficients are
\[
c_{n}(g)=\int_{0}^{1/2}2\sin(3\pi x)\sin(n\pi x)\,dx.
\]
Direct product-to-sum integration gives
\[
c_{3}(g)=\frac12,\qquad c_{n}(g)=0\quad(n\ \text{odd},\ n\ne3),
\tag{4.7}
\]
and for \(n=2k\) (\(k\ge1\))
\[
c_{2k}(g)=\frac{4k(-1)^{k+1}}{\pi(9-4k^{2})}.
\tag{4.8}
\]
Substituting into (1.5):
\[
Q_{p}(g)
 =\frac{1}{2(3\pi)^{2p}}
  -2\sum_{k=1}^{\infty}(2k\pi)^{-2p}
     \frac{16k^{2}}{\pi^{2}(4k^{2}-9)^{2}},
\]
that is,
\[
Q_{p}(g)
 =\frac{1}{2(3\pi)^{2p}}
  -\frac{32}{\pi^{2}(2\pi)^{2p}}
   \sum_{k=1}^{\infty}\frac{k^{2-2p}}{(4k^{2}-9)^{2}}.
\tag{4.9}
\]
The series converges absolutely for every \(p>0\); all its terms are
positive. Keeping only the \(k=1\) term (whose denominator is
\((4-9)^{2}=25\)) yields
\[
Q_{p}(g)\le
 \frac{1}{2(3\pi)^{2p}}-\frac{32}{25\pi^{2}(2\pi)^{2p}}.
\tag{4.10}
\]
The right-hand side is strictly negative if and only if
\[
\frac{32}{25\pi^{2}(2\pi)^{2p}}
>\frac{1}{2(3\pi)^{2p}}
\iff
\frac{64}{25\pi^{2}}\left(\frac{3}{2}\right)^{2p}>1.
\]
For \(p\ge2\),
\[
\frac{64}{25\pi^{2}}\left(\frac{3}{2}\right)^{2p}
\ge
\frac{64}{25\pi^{2}}\cdot\frac{81}{16}
=\frac{324}{25\pi^{2}}
>\frac{324}{250}=\frac{162}{125}>1,
\tag{4.11}
\]
where we used the classical bound \(\pi^{2}<10\). Hence
\[
Q_{p}(g)<0\qquad\text{for every }p\ge2.
\tag{4.12}
\]
This proves (1.9). Since \(p\ge2>1/2\), the reflected kernel is continuous
on \(\overline I^2\) and \(Q_{p}\) is continuous on \(L^{2}(I)\); multiplying
\(g\) by smooth cutoffs supported in \(I\) and converging to \(g\) in
\(L^{2}(I)\) therefore gives a \(C_{c}^{\infty}(I)\) witness with negative
\(Q_{p}\) as well. This completes the proof of failure for all \(p>1\).

### Remark 4 (the endpoint \(p=2\), and why a second witness is needed)

At \(p=2\), the kernel can be computed by convolution of \(C_{1}\) with itself,
\(C_{2}(x,z)=\int_{0}^{1}C_{1}(x,w)C_{1}(w,z)\,dw\). Splitting the integral at
\(x<z\) and integrating polynomials gives
\[
C_{2}(x,z)=\frac{x(z-1)\bigl(x^{2}+z^{2}-2z\bigr)}{6},\qquad 0<x<z<1,
\]
and hence for \(x,y\in I=(0,1/2)\),
\[
C_{2}(x,1-y)=\frac{xy\bigl(1-x^{2}-y^{2}\bigr)}{6}.
\tag{4.13}
\]
Consequently
\[
Q_{2}(f)=\frac{1}{6}\left[
 \left(\int_{I}x f(x)\,dx\right)^{2}
 -2\left(\int_{I}x f(x)\,dx\right)
  \left(\int_{I}x^{3}f(x)\,dx\right)
\right].
\tag{4.14}
\]
Thus \(Q_{2}(f)=0\) for every zero-first-moment test function (in particular
for \(f_{0}=x-\frac13\)), which explains why the witness of the range
\(1<p<2\) degenerates exactly at \(p=2\). Nevertheless \(Q_{2}\) is not
positive semidefinite: for example, with \(f(x)=x-\frac{97}{300}\) (which is
\(x-\frac13+\frac{1}{100}\)) one has, from (4.14),
\[
Q_{2}(f)=-\frac{11}{46080000}<0.
\]
The single-mode witness \(g=2\sin(3\pi x)\) gives another explicit negative
value at \(p=2\), as guaranteed by (4.10)--(4.11).

---

## 5. Sharpness, scope, limitations, and relation to the archive

1. **Sharpness.** The threshold \(p=1\) is exact: \(Q_{p}\ge0\) for
   \(0<p\le1\) and \(Q_{p}\not\ge0\) for every \(p>1\). At \(p=1\) the form is
   positive but not strictly positive (rank one, kernel
   \(\{f:\int_{I}x f=0\}\)). For \(0<p<1\) it is strictly positive on
   \(C_{c}^{\infty}(I)\). For \(p>1\) there is an explicit negative direction
   (4.6) in the range \(1<p<2\) and (4.12) in the range \(p\ge2\).
2. **What is archived and what is new.** The archived periodic Weyl
   covariance analysis in
   `results/fractional_krein_space_findings_ii/swarm_smy5apaiy_m2/report.md`
   concerns a different operator (periodic Weyl fractional derivative on a
   circle), a pinned zero mode, and a Stieltjes/mass regularization; it does
   not cover the Dirichlet spectral fractional Laplacian on an interval. The
   full-space massive fractional scalar reflection-positivity theorem in
   `results/fractional_qft_string_findings/swarm_smy45encj_m1/report.tex`
   concerns \(\mathbb R^{d}\) and the symbol
   \(\big((|p|^{2})^{s}+\mu^{2s}\big)^{-1}\); it is not the Dirichlet
   spectral fractional Laplacian on \((0,1)\) with massless covariance
   \(A^{-p}\). The heat-semigroup positivity theorem on \(S^{1}\) in
   `results/fractional_differential_geometry_findings_ii/swarm_smy518nlu_m1/report.md`
   is a different positivity notion (pointwise heat-kernel positivity). The
   present theorem is a new interval/Dirichlet statement; its proof uses only
   elementary spectral calculus, the explicit Dirichlet Green kernel, and the
   two Beta integral identities (3.1) and (4.1). No archived theorem is used
   as a black box except the standard spectral theorem for \(A\) and the
   definition of the Dirichlet Green function.
3. **Why no zero mode does not give a contradiction.** On the circle the
   pinned zero-mode-free Weyl covariance fails reflection positivity for all
   orders, whereas the Dirichlet covariance on an interval has no zero mode
   either and is reflection positive for \(0<p\le1\). The difference is the
   geometry of the reflected kernel: on the interval the resolvent kernel
   factorizes as the positive rank-one kernel (2.2), a property that fails on
   the circle without mass. This is a qualitative distinction, not a
   re-proof of the archived result.
4. **Krein/OS interpretation.** For \(p>1/2\) the operator \(K_{p}\) on
   \(L^{2}(I)\) with kernel \(K_{p}(x,y)=C_{p}(x,1-y)\) is compact
   self-adjoint (its kernel is continuous on \(\overline I^2\)). Reflection
   positivity is exactly \(K_{p}\ge0\). Theorem 1 shows that \(K_{p}\ge0\)
   for \(0<p\le1\) (strictly positive for \(0<p<1\), rank one at \(p=1\))
   and that for every \(p>1\) the negative index \(n_{-}(K_{p})\ge1\);
   the explicit vectors (1.8) and (1.9) are negative directions of the
   compressed reflection form. The theorem does not decide whether
   \(n_{-}(K_{p})\) is finite or infinite for \(p>1\).
5. **Scope and limitations.** The result is one-dimensional and concerns the
   midpoint reflection \(x\mapsto1-x\) and the spectral (functional-calculus)
   fractional Dirichlet Laplacian, not the restricted fractional Laplacian
   with exterior data, not Neumann/periodic boundary conditions, not
   higher-dimensional domains, not interacting fields, and not an
   Osterwalder--Schrader reconstruction theorem (only the reflection-positivity
   quadratic form is proved). The endpoint \(p=0\) is degenerate (identity
   covariance) and is mentioned only as a limiting remark. No claim is made
   about the number of negative eigenvalues of the compact reflected operator
   for \(p>1\), nor about \(p<0\), nor about higher-order/multi-dimensional
   analogues. No literature-priority claim is made.

---

## 6. Deterministic verification

`verify.py` checks, without any randomness:

1. the Green-function identities for \(C_{1}\) and \(G_{k}\) (boundary values,
   derivative jump \(-1\), and the reflected factorization (2.2));
2. the scalar Beta-integral identities (3.1) and (4.1), the sign of
   \(\sin(\pi p)\) on \((0,1)\) and \((1,2)\), and the two kernel formulas;
3. for \(0<p<1\), the positivity of the reflected resolvent quadratic form
   (2.3), the moment identity (4.4) and positivity of the Taylor coefficients
   (4.5) of \(F\);
4. high-precision negative values of \(Q_{p}\) for the explicit witnesses
   \(f_{0}=x-\frac13\) at \(p\in(1,2)\) and \(g=2\sin(3\pi x)\) at \(p\ge2\);
5. the exact coefficient formulas (4.7)--(4.8), the one-term bound (4.11)
   using \(\pi^{2}<10\), and the endpoint polynomial kernel (4.13)--(4.14)
   including the rational negative value at \(f=x-\frac{97}{300}\);
6. sanity checks of the \(p=1/2\) closed-form reflected kernel and finite
   Nystrom eigenvalues at sample parameters.
