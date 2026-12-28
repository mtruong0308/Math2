# Direct maximum-principle and heat-semigroup positivity witnesses for spectral fractional Laplacians on spheres for every real order α>1

## 0. Result and relation to the archived open point

Let \(S^n_R=\{x\in\mathbb R^{n+1}:|x|=R\}\), \(n\ge 1\), \(R>0\), and let
\[
L_R:=-\Delta_{S^n_R}\ge 0
\]
be the positive Laplace--Beltrami operator. For \(\alpha>0\), let \(L_R^\alpha\) be its **spectral fractional power** (functional calculus for the self-adjoint operator \(L_R\)), and let \(T_t^{(\alpha)}:=e^{-tL_R^\alpha}\), \(t\ge0\), be the associated heat semigroup. This is the same spectral operator as in Part I of the archived findings volume and in `.ultramath/smy3iinmw/m7/report.md`.

The archived report settled the threshold: \(T_t^{(\alpha)}\) is positivity preserving for \(0<\alpha\le1\), and is not positivity preserving for \(\alpha>1\). However, as stated in its Open point 5, the only explicit witness was the local calculation at \(\alpha=2\) on \(S^2\); the exclusion for general real \(\alpha>1\) used Courrège's generator-order theorem. The present note removes that reliance and gives a closed-form elementary witness valid for **every real \(\alpha>1\) and every dimension \(n\ge1\)** (including \(n=1\), which was not covered by the earlier proposition).

We prove two equivalent-facing forms of the obstruction:

1. **Positive maximum-principle violation.** An explicit smooth strictly positive function \(f_*\) on \(S^n\), depending only on the first coordinate \(z=x_1/R\), attains its unique global maximum at the south pole \(p=-Re_1\) and satisfies
   \[
   (L_R^\alpha f_*)(p)<0 ,
   \]
   whereas any positivity-preserving Markov semigroup generator \(-L_R^\alpha\) would require \((L_R^\alpha f)(p)\ge0\) at every nonnegative maximum.

2. **Direct heat-flow negativity with an explicit time interval.** The explicit nonnegative function
   \[
   f_0(x)=\left(1+\frac{x_1}{R}\right)^2\ge0
   \]
   satisfies, at the south pole \(p=-Re_1\),
   \[
   \bigl(T_t^{(\alpha)}f_0\bigr)(p)
   =\frac{n+2}{n+1}-2e^{-t(n/R^2)^\alpha}
     +\frac{n}{n+1}e^{-t(2(n+1)/R^2)^\alpha}<0
   \]
   for every \(0<t<R^{2\alpha}t_*(n,\alpha)\), with the explicit positive constant
   \[
   t_*(n,\alpha):=
   \frac{2\bigl(1-\rho_n^{\,\alpha-1}\bigr)}
        {[\,2(n+1)\,]^\alpha},
   \qquad
   \rho_n:=\frac{n}{2(n+1)}\in\left(0,\frac12\right).
   \]
   At the midpoint \(t_{\rm half}=\tfrac12 R^{2\alpha}t_*(n,\alpha)\) one has the uniform bound
   \[
   \bigl(T_{t_{\rm half}}^{(\alpha)}f_0\bigr)(p)
   \le -\frac{n}{2(n+1)}
      \bigl(1-\rho_n^{\,\alpha-1}\bigr)^2<0 .
   \]

The proof uses only the first two nonzero spherical-harmonic levels \(l=1,2\), so all quantities are finite explicit combinations of exponentials; no infinite series, stationary-phase argument, or Courrège theorem is used. The constant vanishes at \(\alpha=1\), exactly at the already-known positivity threshold. At \(\alpha=2,n=2\) the value \(K=16\) recovers the archived exact number; see Section 6.

All numerical checks are in `verify.py`; the saved output is in `verification_output.txt`.

---

## 1. Setting on the unit sphere and scaling in \(R\)

It is enough to prove the statements for \(R=1\), because \(S_R^n\) is the image of \(S^n=S^n_1\) under \(x\mapsto Rx\). If \(L_1=-\Delta_{S^n}\), then
\[
L_R=R^{-2}U^{-1}L_1U,\qquad Uf(x)=f(x/R),
\]
hence
\[
L_R^\alpha=R^{-2\alpha}U^{-1}L_1^\alpha U,
\qquad
e^{-tL_R^\alpha}=U^{-1}e^{-(tR^{-2\alpha})L_1^\alpha}U.
\tag{1.1}
\]
Thus all time thresholds on \(S_R^n\) are \(R^{2\alpha}\) times those on \(S^n\). We write \(L:=L_1\) below and restore \(R\) at the end.

By the spectral theorem for the compact self-adjoint operator \(L\), with eigenvalues
\[
\lambda_l=l(l+n-1),\qquad l=0,1,2,\dots,
\]
the operator \(L^\alpha\) acts on the eigenspace of degree \(l\) spherical harmonics by multiplication by \(\lambda_l^\alpha\), and
\[
T_t^{(\alpha)}Y_l=e^{-t\lambda_l^\alpha}Y_l .
\tag{1.2}
\]
In particular \(L^\alpha 1=0\) and \(T_t^{(\alpha)}1=1\). Since the functions used below are spherical harmonic polynomials of degree at most \(2\), they lie in every Sobolev space and in the domain of every power \(L^\alpha\), \(\alpha>0\).

---

## 2. Low-degree spherical harmonics in one coordinate

Let \(e_1=(1,0,\dots,0)\in\mathbb R^{n+1}\) and set \(z=x_1\in[-1,1]\) on \(S^n\). For a smooth function \(f=f(z)\) depending only on the first coordinate, the Laplace--Beltrami operator is
\[
\Delta_{S^n}f(z)=(1-z^2)f''(z)-nz f'(z),
\tag{2.1}
\]
so
\[
Lf(z)=- (1-z^2)f''(z)+n z f'(z).
\tag{2.2}
\]
Formula (2.1) follows from the ambient-coordinate formula
\(\Delta_{S^n}f=\sum_{i,j}(\delta_{ij}-x_ix_j)\partial_i\partial_jf-n\sum_i x_i\partial_i f\) for \(f=f(x_1)\), or from the zonal reduction of the spherical Laplacian.

Define
\[
h_2(z):=z^2-\frac{1}{n+1}.
\tag{2.3}
\]
Direct differentiation gives
\[
Lz=nz,\qquad
Lh_2=- (1-z^2)\cdot2+nz\cdot2z
     =2(n+1)\Bigl(z^2-\frac{1}{n+1}\Bigr)
     =2(n+1)h_2.
\tag{2.4}
\]
Thus \(z\) is a degree-1 spherical harmonic with eigenvalue \(\lambda_1=n\), and \(h_2\) is a degree-2 zonal spherical harmonic with eigenvalue \(\lambda_2=2(n+1)\). Consequently, for every real \(\alpha>0\),
\[
L^\alpha z=n^\alpha z,\qquad
L^\alpha h_2=[2(n+1)]^\alpha h_2,\qquad
L^\alpha 1=0.
\tag{2.5}
\]
For \(n=1\), \(z=\cos\theta\) and \(h_2=\cos^2\theta-\frac12=\frac12\cos2\theta\); (2.4)--(2.5) agree with the Fourier eigenvalues \(1\) and \(4\) on the unit circle.

The two functions used in the proof are
\[
f_0(z):=(1+z)^2
      =1+2z+z^2
      =\frac{n+2}{n+1}+2z+h_2(z),
\tag{2.6}
\]
and
\[
f_*(z):=4+\frac{1}{n+1}-(1+z)^2
      =3-2z-h_2(z).
\tag{2.7}
\]
Indeed, using \(z^2=h_2+1/(n+1)\), the first identity is immediate, and
\(4+\frac{1}{n+1}-(1+2z+z^2)=3+\frac{1}{n+1}-2z-z^2=3-2z-h_2\).
Both functions are smooth and depend only on \(z\).

Their elementary pointwise properties are:
\[
f_0(z)\ge0,\qquad f_0(z)=0\iff z=-1,
\tag{2.8}
\]
and
\[
f_*(z)=4+\frac{1}{n+1}-(1+z)^2\ge 4+\frac{1}{n+1}-4=\frac{1}{n+1}>0,
\tag{2.9}
\]
with unique global maximum at \(z=-1\), where the \((1+z)^2\) term vanishes:
\[
f_*(-1)=4+\frac{1}{n+1}>0.
\tag{2.10}
\]
Let
\[
p:=-e_1\in S^n,\qquad z(p)=-1,\qquad h_2(p)=1-\frac{1}{n+1}=\frac{n}{n+1}.
\tag{2.11}
\]

---

## 3. The positive sign constant \(K\)

For \(n\ge1\) and \(\alpha>1\), set
\[
A:=n^\alpha,\qquad B:=[\,2(n+1)\,]^\alpha,\qquad
d:=\frac{n}{n+1},\qquad
\rho:=\frac{n}{2(n+1)}\in\left(0,\frac12\right),
\tag{3.1}
\]
and define
\[
K:=dB-2A.
\tag{3.2}
\]
We claim that
\[
K=dB\bigl(1-\rho^{\,\alpha-1}\bigr)
  =2n^\alpha\left[\left(2+\frac{2}{n}\right)^{\alpha-1}-1\right]>0.
\tag{3.3}
\]
Indeed,
\[
dB=\frac{n}{n+1}\,2^\alpha(n+1)^\alpha
   =n\,2^\alpha (n+1)^{\alpha-1},
\]
so
\[
\frac{2A}{dB}
 =\frac{2n^\alpha}{n\,2^\alpha (n+1)^{\alpha-1}}
 =2^{1-\alpha}\left(\frac{n}{n+1}\right)^{\alpha-1}
 =\left(\frac{n}{2(n+1)}\right)^{\alpha-1}
 =\rho^{\,\alpha-1}.
\tag{3.4}
\]
Hence \(K=dB(1-\rho^{\alpha-1})\). Also
\[
K=n2^\alpha(n+1)^{\alpha-1}-2n^\alpha
 =2n^\alpha\left[2^{\alpha-1}\left(\frac{n+1}{n}\right)^{\alpha-1}-1\right]
 =2n^\alpha\left[\left(2+\frac{2}{n}\right)^{\alpha-1}-1\right].
\]
Since \(0<\rho<1\) and \(\alpha-1>0\), one has \(0<\rho^{\alpha-1}<1\); hence \(K>0\). At \(\alpha=1\), \(\rho^0=1\) and \(K=0\). Thus the strict positivity used below is exactly a phenomenon of the range \(\alpha>1\).

---

## 4. Direct positive maximum-principle violation

### 4.1. The operator value at the positive maximum

Using (2.5)--(2.7),
\[
L^\alpha f_*(z)
 =3\,L^\alpha 1-2L^\alpha z-L^\alpha h_2(z)
 =-2A z-B h_2(z).
\tag{4.1}
\]
Evaluating at \(p\) with \(z(p)=-1\) and \(h_2(p)=n/(n+1)=d\) gives
\[
(L^\alpha f_*)(p)
 =-2A(-1)-B\frac{n}{n+1}
 =2A-dB
 =-K<0.
\tag{4.2}
\]
Here \(f_*(p)=\max_{S^n}f_*=4+\frac{1}{n+1}>0\) by (2.9)--(2.10).

### 4.2. The positive maximum principle is violated

Suppose, for contradiction, that \(T_t^{(\alpha)}=e^{-tL^\alpha}\) is positivity preserving for every \(t\ge0\). Since \(T_t^{(\alpha)}1=1\), for any smooth \(f\) and any point \(p\) where \(f(p)=\max f\ge0\), we have \(f(p)1-f\ge0\) pointwise, so positivity gives
\[
T_t^{(\alpha)}\bigl(f(p)1-f\bigr)\ge0
\quad\Longrightarrow\quad
\bigl(T_t^{(\alpha)}f\bigr)(p)\le f(p)\,T_t^{(\alpha)}1=f(p).
\tag{4.3}
\]
Dividing \((T_t^{(\alpha)}f)(p)-f(p)\le0\) by \(t>0\) and letting \(t\downarrow0\) yields
\[
(-L^\alpha f)(p)\le0,
\qquad\text{i.e.}\qquad
(L^\alpha f)(p)\ge0.
\tag{4.4}
\]
This is the positive maximum principle for the generator \(-L^\alpha\). Taking \(f=f_*\) and using (4.2) gives
\[
(L^\alpha f_*)(p)=-K<0,
\]
contradicting (4.4). Therefore \(T_t^{(\alpha)}\) is **not** positivity preserving.

This proof is self-contained: it does not invoke Courrège's theorem, Hunt's theorem, or any characterization of Feller generators, and it applies to every real \(\alpha>1\), noninteger as well as integer.

---

## 5. Direct heat-flow negativity with an explicit time threshold

The previous section proves that no positivity-preserving semigroup can be generated by \(-L^\alpha\). For completeness we also exhibit the failure directly along the explicit heat orbit of a nonnegative function, with a quantitative interval of times.

Let \(f_0(z)=(1+z)^2\ge0\), with the decomposition (2.6). Applying \(T_t^{(\alpha)}\) using (1.2) and (2.5) gives the exact finite formula
\[
\bigl(T_t^{(\alpha)}f_0\bigr)(z)
 =\frac{n+2}{n+1}
  +2e^{-At}z
  +e^{-Bt}h_2(z).
\tag{5.1}
\]
At the south pole \(p\), where \(z=-1\) and \(h_2=n/(n+1)=d\), this is
\[
G(t):=\bigl(T_t^{(\alpha)}f_0\bigr)(p)
 =\frac{n+2}{n+1}-2e^{-At}+d\,e^{-Bt}.
\tag{5.2}
\]
Since \(c:=\frac{n+2}{n+1}\) satisfies \(c=2-d\), equivalently \(c-2+d=0\), we can rewrite
\[
G(t)=2\bigl(1-e^{-At}\bigr)-d\bigl(1-e^{-Bt}\bigr).
\tag{5.3}
\]
In particular
\[
G(0)=0,\qquad
G'(0)=2A-dB=-K<0.
\tag{5.4}
\]
For \(x\ge0\) the elementary inequalities
\[
x-\frac{x^2}{2}\le 1-e^{-x}\le x
\tag{5.5}
\]
hold (the upper bound follows from convexity of \(e^{-x}\), the lower bound from \(e^{-x}\le1-x+x^2/2\)). Applying the upper bound to \(1-e^{-At}\) and the lower bound to \(1-e^{-Bt}\) in (5.3) gives, for every \(t\ge0\),
\[
G(t)
 \le 2At-d\left(Bt-\frac{B^2t^2}{2}\right)
 =-\bigl(dB-2A\bigr)t+\frac{dB^2}{2}t^2
 =-Kt+\frac{dB^2}{2}t^2 .
\tag{5.6}
\]
Since \(K>0\), define
\[
t_*:= \frac{2K}{dB^2}
 =\frac{2\bigl(1-\rho^{\,\alpha-1}\bigr)}{B}
 =\frac{2\bigl(1-\rho^{\,\alpha-1}\bigr)}{[\,2(n+1)\,]^\alpha}>0,
\qquad
t_{\rm half}:=\frac{t_*}{2}=\frac{1-\rho^{\,\alpha-1}}{B}.
\tag{5.7}
\]
The right side of (5.6) is \(\frac{dB^2}{2}t(t-t_*)\), which is strictly negative for \(0<t<t_*\). Hence
\[
G(t)<0\qquad\text{for every }0<t<t_*.
\tag{5.8}
\]
At the midpoint \(t=t_{\rm half}\), (5.6) and \(K=dB(1-\rho^{\alpha-1})\) give the explicit bound
\[
G(t_{\rm half})
 \le -\frac{K^2}{2dB^2}
 =-\frac{d}{2}\bigl(1-\rho^{\,\alpha-1}\bigr)^2
 =-\frac{n}{2(n+1)}\bigl(1-\rho^{\,\alpha-1}\bigr)^2<0.
\tag{5.9}
\]
Thus \(T_t^{(\alpha)}f_0\) takes a negative value at \(p\) although \(f_0\ge0\) everywhere. This is a direct, quantitative failure of positivity preservation.

Restoring the radius \(R\) via (1.1), the same statements hold on \(S_R^n\) with \(t_*(n,\alpha)\) replaced by \(R^{2\alpha}t_*(n,\alpha)\) and \(t_{\rm half}\) by \(R^{2\alpha}t_{\rm half}\).

---

## 6. Sharpness, special cases, and consistency with the archived results

### 6.1. Sharpness at \(\alpha=1\)

At \(\alpha=1\), \(K=dB-2A=0\) (equivalently \(\rho^{\alpha-1}=1\)), so (4.2) gives \((Lf_*)(p)=0\), which does not violate the weak positive maximum principle, and the derivative (5.4) of \(G\) vanishes. This is consistent with the archived threshold: for \(0<\alpha\le1\) the semigroup is positivity preserving (by subordination to the ordinary heat semigroup), whereas for every \(\alpha>1\) the strict inequality \(K>0\) produces the witness above. The condition \(\alpha>1\) in the theorem is therefore sharp.

### 6.2. The case \(\alpha=2,n=2\)

Here \(A=2^2=4\), \(B=6^2=36\), \(d=2/3\), so \(K=dB-2A=24-8=16\), and (4.2) gives
\[
(L^2f_*)(p)=-16.
\]
The archived report used on \(S^2\) (with \(z=\cos\theta\)) the function \(\tilde f(z)=4+2z-z^2\), attaining its maximum \(5\) at the north pole \(z=1\), and computed \(L^2\tilde f(1)=-16\) (equations (7.5)--(7.8) of `.ultramath/smy3iinmw/m7/report.md`). Reflecting \(z\mapsto -z\) gives \(4-2z-z^2\); subtracting the constant \(2/3\) gives our \(f_*(z)=3+\frac13-2z-z^2\). Constants lie in the kernel of \(L^2\), so the two computations agree exactly. Our witness thus contains the archived \(\alpha=2,S^2\) calculation as a special case, while extending it to every \(\alpha>1\) and every \(n\ge1\), including the noninteger orders that were not directly witnessed before.

### 6.3. What is new here

* A single finite-dimensional spherical-harmonic witness valid for **every real \(\alpha>1\)** and every \(n\ge1\), including noninteger orders.
* A self-contained proof of the positive maximum-principle violation that does not invoke Courrège's order theorem.
* An exact closed-form heat-flow value and an explicit time interval \(0<t<C(n,\alpha)\) on which a nonnegative initial function becomes negative, with the explicit midpoint bound (5.9).
* Extension to \(n=1\) and explicit radius scaling.

No claim of literature priority is made; the classical inputs are the spherical-harmonic spectrum and the spectral functional calculus, while the explicit witness and constants are derived here.

---

## 7. Summary of exact formulas

For \(n\ge1\), \(\alpha>1\), \(R>0\), on \(S_R^n\) with \(z=x_1/R\),
\[
\rho=\frac{n}{2(n+1)},\qquad
f_*(x)=4+\frac{1}{n+1}-\left(1+\frac{x_1}{R}\right)^2\ge\frac{1}{n+1},
\qquad
p=-Re_1,
\]
\[
\bigl(L_R^\alpha f_*\bigr)(p)
 =R^{-2\alpha}\Bigl(2n^\alpha-[\,2(n+1)\,]^\alpha\frac{n}{n+1}\Bigr)
 =-R^{-2\alpha}K<0,
\]
where
\[
K=2n^\alpha\left[\left(2+\frac{2}{n}\right)^{\alpha-1}-1\right]
 =\frac{n}{n+1}[\,2(n+1)\,]^\alpha
   \left(1-\left(\frac{n}{2(n+1)}\right)^{\alpha-1}\right)>0.
\]
For \(f_0(x)=(1+x_1/R)^2\ge0\),
\[
\bigl(e^{-tL_R^\alpha}f_0\bigr)(p)
 =\frac{n+2}{n+1}
  -2e^{-t(n/R^2)^\alpha}
  +\frac{n}{n+1}e^{-t(2(n+1)/R^2)^\alpha}<0
\]
whenever
\[
0<t<
\frac{2R^{2\alpha}\bigl(1-\rho^{\,\alpha-1}\bigr)}
     {[\,2(n+1)\,]^\alpha}.
\]
At half this threshold the value is at most
\[
-\frac{n}{2(n+1)}\bigl(1-\rho^{\,\alpha-1}\bigr)^2<0.
\]

---

## 8. Scope and limitations

This note treats only the spectral fractional power of the round-sphere Laplace--Beltrami operator on a fixed round sphere \(S_R^n\). It does not treat conformal fractional operators, non-round metrics, Lorentzian functional calculi, or nonlinear constraints, and it makes no physical claim about fractional gravity. It also does not reprove the positivity results for \(0<\alpha\le1\) or any other archived statement; those are used only for comparison and sharpness. The result is an explicit finite-dimensional counterexample/witness and an exact identity, with deterministic verification in `verify.py`.
