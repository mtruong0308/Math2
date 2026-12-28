# Exact logarithmic endpoint at Sobolev order \(s=1/2\) in the Riemann–Weil explicit formula

**Status and scope.** This report proves one narrow endpoint theorem left open in the archived Part V report of the original Riemann-hypothesis swarm (`smy3fiw8o/m3`, reproducibly included in `results/riemann_hypothesis_findings.tex` as Part V). The Riemann Hypothesis (RH) is never proved or assumed here. All results below are unconditional analysis of the separated Riemann–Weil explicit formula. No literature-priority claim is made.

---

## 0. Summary

The archived Part V proved that, on compactly supported even test functions in the logarithmic variable, the Riemann–Weil identity has a canonical continuous extension to the Bessel-potential Sobolev space \(H^s(\mathbb R)\) exactly for \(s>1/2\). At \(s=1/2\), the prime evaluation functional and the archimedean term both fail; the archived report explicitly left open sharper endpoint spaces with exact logarithmic corrections.

Here we settle the logarithmic Hilbert-scale refinement. For \(\alpha\in\mathbb R\) define
\[
  \|g\|_{X_\alpha}^{\,2}
   :=\frac1{2\pi}\int_{\mathbb R}
     (1+\xi^2)^{1/2}\bigl(\log(e+|\xi|)\bigr)^{\alpha}
     |\widehat g(\xi)|\,^2\,d\xi .
  \tag{0.1}
\]
Thus \(X_0=H^{1/2}(\mathbb R)\) in the standard Bessel normalization, \(X_\alpha\subset H^{1/2}\) for \(\alpha>0\), and \(X_\alpha\supset H^{1/2}\) for \(\alpha<0\).

**Main theorem (Theorem 3.1 below).** For \(\alpha>3\), the separated Riemann–Weil identity extends continuously and absolutely to every real even \(g\in X_\alpha\) with compact support. The exponent \(3\) is exact: for every \(\alpha\le3\) and every \(L>0\), the archimedean term is unbounded on the compactly supported subspace of \(X_\alpha\); explicit smooth even compactly supported packets \(g_N\in C_c^\infty((-L,L))\) with \(\sup_N\|g_N\|_{X_\alpha}<\infty\) and archimedean term \(\to+\infty\) are constructed in Section 4.

The individual thresholds in the same logarithmic scale are also exact:
\[
\begin{array}{ll}
\text{point evaluation }g(x_0)\text{ bounded on }X_\alpha
   &\Longleftrightarrow\quad \alpha>1,\\[2mm]
\text{archimedean functional bounded on }X_\alpha
   &\Longleftrightarrow\quad \alpha>3,\\[2mm]
\text{weighted zero sampling on compact support controlled}
   &\Longleftarrow\quad \alpha>3\quad\text{(and the controlling series diverges at }\alpha=3).
\end{array}
\]
Thus fixing the atomic point obstruction (which only needs \(\alpha>1\)) does not yet repair the explicit formula: the archimedean term and zero sampling require the strictly stronger exponent \(3\). At \(\alpha=3\) the obstruction is logarithmic (\(\sum 1/(k\log k)\)).

---

## 1. Conventions and the classical explicit formula

Let \(\widehat g(\xi)=\int_{\mathbb R}g(x)e^{-ix\xi}\,dx\) and \(g(x)=(2\pi)^{-1}\int_{\mathbb R}\widehat g(\xi)e^{ix\xi}\,d\xi\). Put
\[
  L(\xi):=\log(e+|\xi|),\qquad
  W_\alpha(\xi):=(1+\xi^2)^{1/4}L(\xi)^{\alpha/2}.
  \tag{1.1}
\]
Then \(\|g\|_{X_\alpha}=\|W_\alpha\widehat g\|_{L^2(\mathbb R)}/\sqrt{2\pi}\). Since \(W_\alpha\) is continuous, positive, and tends to \(+\infty\) at infinity for every \(\alpha\in\mathbb R\), \(X_\alpha\subset L^2(\mathbb R)\), and \(X_\alpha\) is a Hilbert space with norm (0.1).

Let \(\rho=\beta+i\gamma\) run over the nontrivial zeros of \(\zeta\), counted with multiplicity, and put
\[
  z_\rho:=\frac{\rho-\frac12}{i}
        =\gamma+i\Bigl(\frac12-\beta\Bigr).
  \tag{1.2}
\]
Then \(0<\beta<1\), so \(|\operatorname{Im}z_\rho|<\frac12\). The zero multiset is invariant under \(z\mapsto-z\) and \(z\mapsto\bar z\).

We use the classical Riemann–Weil explicit formula in the following compact-support form.

### Theorem 1.1 (classical Riemann–Weil identity)

Let \(g\in C_c^\infty(\mathbb R)\) be real and even. Then the following identity holds, with the zero sum absolutely convergent:
\[
 \sum_{\rho}\widehat g(z_\rho)
 =
 2\int_{\mathbb R}\cosh\!\Bigl(\frac{x}{2}\Bigr)g(x)\,dx
 -g(0)\log\pi
 +\frac1{2\pi}\int_{\mathbb R}\widehat g(t)\,
   \operatorname{Re}\psi\!\Bigl(\frac14+\frac{it}{2}\Bigr)\,dt
 -2\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}\,g(\log n).
 \tag{1.3}
\]
Here \(\psi=\Gamma'/\Gamma\) is the digamma function and \(\Lambda\) is the von Mangoldt function.

This is the \(g\)-variable form of the classical explicit formula; it is the same identity used in archived Part V (formula (1.6) there). Only this classical input and the classical Riemann–von Mangoldt zero count are quoted; every endpoint estimate below is proved directly.

For later use define
\[
 \phi(t):=\operatorname{Re}\psi\!\Bigl(\frac14+\frac{it}{2}\Bigr),
 \qquad
 A(g):=\frac1{2\pi}\int_{\mathbb R}\widehat g(t)\phi(t)\,dt .
 \tag{1.4}
\]

---

## 2. Elementary endpoint estimates

### 2.1 An explicit digamma bound

#### Lemma 2.1 (Binet bound)

For every real \(y\) with \(|y|\ge1\),
\[
 \left|
   \operatorname{Re}\psi\!\Bigl(\frac14+iy\Bigr)
   -\frac12\log\!\Bigl(\frac1{16}+y^2\Bigr)
 \right|
 \le \frac{2}{3|y|}.
 \tag{2.1}
\]
Consequently, with \(\phi(t)=\operatorname{Re}\psi(\frac14+\frac{it}{2})\),
\[
 \frac12 L(t)\le \phi(t)\le 2L(t)\qquad(|t|\ge8).
 \tag{2.2}
\]

#### Proof

Use Binet's formula, valid for \(\operatorname{Re}z>0\):
\[
 \psi(z)=\log z-\frac1{2z}
  -2\int_0^\infty\frac{t}{(t^2+z^2)(e^{2\pi t}-1)}\,dt .
\]
Take \(z=\frac14+iy\), \(y\ne0\). Since
\[
 \operatorname{Im}(t^2+z^2)=\operatorname{Im}(z^2)=2\operatorname{Re}z\,\operatorname{Im}z=\frac y2,
\]
we have \(|t^2+z^2|\ge |y|/2\). Also
\[
 \int_0^\infty\frac{t\,dt}{e^{2\pi t}-1}
 =\frac1{4\pi^2}\int_0^\infty\frac{u\,du}{e^u-1}
 =\frac1{4\pi^2}\cdot\frac{\pi^2}{6}=\frac1{24}.
\]
Thus the integral in Binet's formula is bounded in modulus by
\[
 \int_0^\infty\frac{t\,dt}{(|y|/2)(e^{2\pi t}-1)}=\frac{2}{|y|}\cdot\frac1{24}=\frac1{12|y|},
\]
and its contribution after multiplication by \(2\) is at most \(1/(6|y|)\). Also \(|1/(2z)|\le 1/(2|z|)\le 1/(2|y|)\) because \(|z|\ge |y|\). Since \(\operatorname{Re}\log z=\log|z|=\frac12\log(1/16+y^2)\), (2.1) follows.

For \(|t|\ge8\), set \(y=t/2\), so \(|y|\ge4\). Put
\[
 \ell(t):=\frac12\log\!\Bigl(\frac1{16}+\frac{t^2}{4}\Bigr)=\log|z|,
 \qquad z=\frac14+\frac{it}{2}.
\]
From (2.1), \(|\phi(t)-\ell(t)|\le 4/(3|t|)\). We have \(\ell(t)\le\log(e+|t|)=L(t)\) because \(\sqrt{1/16+t^2/4}\le e+|t|\). Hence
\[
 \phi(t)\le \ell(t)+\frac4{3|t|}\le L(t)+\frac4{3|t|}\le 2L(t)
 \qquad (|t|\ge8).
\]
For the lower bound, \(\ell(t)\ge\log(|t|/2)\) and
\[
 \log\frac{|t|}{2}-\frac4{3|t|}-\frac12\log(e+|t|)\ge 0\qquad(|t|\ge8).
\]
Indeed at \(t=8\) the left side is \(\log4-\frac16-\frac12\log(e+8)>0.03\), and its derivative
\[
 \frac1{|t|}+\frac4{3|t|^2}-\frac1{2(e+|t|)}
 >\frac1{|t|}-\frac1{2(e+|t|)}>0.
\]
Therefore \(\phi(t)\ge\frac12L(t)\) for \(|t|\ge8\). This proves (2.2). \(\square\)

### 2.2 Point evaluations

#### Lemma 2.2 (point-trace threshold)

Let \(x_0\in\mathbb R\). The functional \(g\mapsto g(x_0)\), initially defined on Schwartz functions, extends to a continuous linear functional on \(X_\alpha\) if and only if \(\alpha>1\). For \(\alpha>1\) one may take
\[
 |g(x_0)|\le C_{\mathrm{pt}}(\alpha)\|g\|_{X_\alpha},
 \qquad
 C_{\mathrm{pt}}(\alpha)^2
   :=\frac1{2\pi}\int_{\mathbb R}
     (1+\xi^2)^{-1/2}L(\xi)^{-\alpha}\,d\xi <\infty .
 \tag{2.3}
\]
Moreover, for \(\alpha>1\) every \(g\in X_\alpha\) has a bounded continuous representative
\(g(x)=(2\pi)^{-1}\int_{\mathbb R}\widehat g(\xi)e^{ix\xi}\,d\xi\), and
\(g(x)\to0\) as \(|x|\to\infty\).
At \(\alpha=1\) the integral diverges logarithmically: \(\int_1^R d\xi/(\xi\log\xi)\sim\log\log R\).

#### Proof

For Schwartz \(g\),
\[
 g(x_0)=\frac1{2\pi}\int_{\mathbb R}\widehat g(\xi)e^{ix_0\xi}\,d\xi
 =\frac1{2\pi}\int_{\mathbb R}
   \bigl(W_\alpha(\xi)\widehat g(\xi)\bigr)
   \frac{e^{ix_0\xi}}{W_\alpha(\xi)}\,d\xi .
\]
Cauchy–Schwarz gives (2.3) when the integral is finite. Since
\[
 W_\alpha(\xi)^{-2}=(1+\xi^2)^{-1/2}L(\xi)^{-\alpha}
 \sim |\xi|^{-1}(\log|\xi|)^{-\alpha}\qquad(|\xi|\to\infty),
\]
the integral converges exactly for \(\alpha>1\). When it does,
\(\widehat g=(W_\alpha\widehat g)W_\alpha^{-1}\in L^1(\mathbb R)\cap L^2(\mathbb R)\);
hence the Fourier integral defining \(g(x)\) converges absolutely and uniformly,
gives a continuous representative with \(g(x)\to0\) as \(|x|\to\infty\), and
yields the pointwise bound (2.3).

If \(\alpha\le1\), put for \(R>1\)
\[
 \widehat g_R(\xi):=\mathbf 1_{|\xi|\le R}\,W_\alpha(\xi)^{-2}.
\]
Then \(\widehat g_R\) is even and real, so \(g_R\) is real and even, and
\[
 \|g_R\|_{X_\alpha}^2
 =\frac1{2\pi}\int_{|\xi|\le R}W_\alpha(\xi)^{-2}\,d\xi ,
 \qquad
 g_R(0)=\frac1{2\pi}\int_{|\xi|\le R}W_\alpha(\xi)^{-2}\,d\xi .
\]
Hence \(g_R(0)/\|g_R\|_{X_\alpha}
 =\bigl(\frac1{2\pi}\int_{|\xi|\le R}W_\alpha^{-2}\,d\xi\bigr)^{1/2}\to\infty\).
In Fourier space the point evaluation corresponds under the unitary identification
\(g\mapsto W_\alpha\widehat g\in L^2(\mathbb R_\xi)\) to the vector
\(e^{ix_0\xi}/W_\alpha(\xi)\); the last quotient is the norm of its truncation,
and by the Riesz representation theorem the evaluation is bounded exactly when
this vector belongs to \(L^2\). Thus the point evaluation is unbounded for
\(\alpha\le1\). \(\square\)

### 2.3 The archimedean term

#### Lemma 2.3 (archimedean threshold)

The functional \(A\) of (1.4), initially defined on Schwartz functions, extends continuously to \(X_\alpha\) if and only if \(\alpha>3\). For \(\alpha>3\),
\[
 |A(g)|\le C_{\mathrm{arch}}(\alpha)\|g\|_{X_\alpha},
 \qquad
 C_{\mathrm{arch}}(\alpha)^2
 :=\frac1{2\pi}\int_{\mathbb R}
 (1+\xi^2)^{-1/2}L(\xi)^{-\alpha}\phi(\xi)^2\,d\xi <\infty .
 \tag{2.4}
\]
The integral diverges for every \(\alpha\le3\): by (2.2) its tail is comparable to
\[
 \int_8^\infty \frac{d\xi}{\xi(\log\xi)^{\alpha-2}},
\]
which converges iff \(\alpha-2>1\), i.e. \(\alpha>3\). At \(\alpha=3\) it behaves like \(\log\log R\).

#### Proof

The sufficiency and formula (2.4) follow by Cauchy–Schwarz:
\[
 A(g)=\frac1{2\pi}\int_{\mathbb R}
   \bigl(W_\alpha(\xi)\widehat g(\xi)\bigr)
   \frac{\phi(\xi)}{W_\alpha(\xi)}\,d\xi .
\]
If \(\alpha\le3\), let \(R>1\) and choose \(\widehat g_R(\xi)=\mathbf 1_{|\xi|\le R}\,W_\alpha(\xi)^{-2}\phi(\xi)\). This is even and real (for \(|t|\ge2\), \(\phi\) is real and even; at finitely many points no matter). Then
\[
 A(g_R)=\frac1{2\pi}\int_{|\xi|\le R}W_\alpha(\xi)^{-2}\phi(\xi)^2\,d\xi,
 \qquad
 \|g_R\|_{X_\alpha}^2=\frac1{2\pi}\int_{|\xi|\le R}W_\alpha(\xi)^{-2}\phi(\xi)^2\,d\xi .
\]
Thus \(A(g_R)/\|g_R\|_{X_\alpha}
 =\bigl(\frac1{2\pi}\int_{|\xi|\le R}W_\alpha^{-2}\phi^2\bigr)^{1/2}\to\infty\).
Equivalently, \(\phi/W_\alpha\) is the Fourier-side representing vector of \(A\);
the quotient is the norm of its truncation, so by Riesz representation \(A\) is
bounded exactly when \(\phi/W_\alpha\in L^2\), which is (2.4). \(\square\)

**Remark 2.4.** Lemma 2.2 and Lemma 2.3 are logically independent: for \(1<\alpha\le3\) all point evaluations are bounded, while the archimedean term is still unbounded. This is the reason the final exponent is \(3\), not \(1\).

### 2.4 A compact-support multiplier lemma

#### Lemma 2.5 (multiplication by smooth compactly supported functions)

Let \(\alpha\in\mathbb R\) and \(a\in C_c^\infty(\mathbb R)\). Then multiplication by \(a\) is bounded on \(X_\alpha\), with
\[
 \|a g\|_{X_\alpha}\le M_\alpha(a)\|g\|_{X_\alpha},
 \qquad
 M_\alpha(a):=\frac1{2\pi}\int_{\mathbb R}|\widehat a(\eta)|\,R_\alpha(\eta)\,d\eta <\infty,
 \tag{2.5}
\]
where
\[
 R_\alpha(\eta):=2^{\,1/4+|\alpha|/2}(1+\eta^2)^{1/4}L(\eta)^{|\alpha|/2}.
\]
In particular, real even \(C_c^\infty((-L-1,L+1))\)-functions are dense in the real even subspace of \(X_\alpha\) consisting of functions supported in \([-L,L]\).

#### Proof

For all \(u,\eta\in\mathbb R\),
\[
 1+(u+\eta)^2\le 2(1+u^2)(1+\eta^2).
\]
Also the function \(t\mapsto L(t)=\log(e+t)\) satisfies \(L(a+b)\le L(a)+L(b)\le 2L(a)L(b)\) for \(a,b\ge0\), and the same inequality with the two arguments interchanged. Raising to the power \(1/4\), respectively to the power \(\alpha/2\) (using the absolute value of the exponent in the negative case), gives
\[
 W_\alpha(u+\eta)\le R_\alpha(\eta)W_\alpha(u).
 \tag{2.6}
\]
Now \(\widehat{ag}=(2\pi)^{-1}\widehat a*\widehat g\). Using (2.6),
\[
 W_\alpha(\xi)|(\widehat{ag})(\xi)|
 \le \frac1{2\pi}\int_{\mathbb R}|\widehat a(\eta)|R_\alpha(\eta)
      W_\alpha(\xi-\eta)|\widehat g(\xi-\eta)|\,d\eta.
\]
Minkowski's integral inequality in \(L^2(\mathbb R_\xi)\) yields (2.5). Since \(a\) is smooth and compactly supported, \(\widehat a\) decays faster than any power, while \(R_\alpha(\eta)\) grows like \(|\eta|^{1/2}(\log|\eta|)^{|\alpha|/2}\); hence \(M_\alpha(a)<\infty\).

For density, let \(g\in X_\alpha\) be real even with support in \([-L,L]\), and choose a fixed even \(\chi\in C_c^\infty((-L-1,L+1))\) with \(\chi=1\) on \([-L,L]\). For \(R>0\) define \(\widehat h_R=\mathbf 1_{|\xi|\le R}\widehat g\). Then \(h_R\in C^\infty(\mathbb R)\) is real and even and \(h_R\to g\) in \(X_\alpha\) by dominated convergence in the weighted Fourier integral. By (2.5) with \(a=\chi\), \(\chi h_R\to\chi g=g\) in \(X_\alpha\). Each \(\chi h_R\) is smooth, compactly supported in \((-L-1,L+1)\), real, and even. This proves density. \(\square\)

### 2.5 Weighted sampling of zeta zeros

#### Lemma 2.6 (weighted zero sampling)

Let \(\alpha>3\) and \(L>0\). There is an explicit constant \(C_{\mathrm{zs}}=C_{\mathrm{zs}}(\alpha,L)\) such that, for every \(g\in X_\alpha\) with \(\operatorname{supp}g\subset[-L,L]\),
\[
 \sum_{\rho}|\widehat g(z_\rho)|
 \le C_{\mathrm{zs}}\|g\|_{X_\alpha}.
 \tag{2.7}
\]
In particular, the zero sum is absolutely convergent and continuous in the \(X_\alpha\)-norm on this compact-support subspace.

#### Proof

Let \(G(z)=\widehat g(z)=\int_{-L}^L g(x)e^{-izx}\,dx\); this is entire because \(g\) is compactly supported and square-integrable. Let \(r_0=\frac1{10}\), and partition the real axis into intervals \(I_k=[k-\frac12,k+\frac12)\), \(k\in\mathbb Z\). Put
\[
 M_k:=\#\{\rho:\gamma_\rho\in I_k\}.
\]
The classical Riemann–von Mangoldt zero count gives a finite absolute constant \(C_0\ge1\) such that
\[
 M_k\le C_0 L_k,\qquad L_k:=\log(e+|k|),\qquad k\in\mathbb Z.
 \tag{2.8}
\]
Define
\[
 A_k:=\int_{k-2}^{k+2}\int_{-3/5}^{3/5}|G(u+iv)|^2\,dv\,du .
 \tag{2.9}
\]
Choose a fixed even \(\chi_L\in C_c^\infty((-L-1,L+1))\) equal to \(1\) on \([-L,L]\), and put
\[
 \mathcal M_{\alpha,L}:=\sup_{|v|\le3/5}M_\alpha(\chi_L e^{vx})<\infty .
\]
Since \(\operatorname{supp}g\subset[-L,L]\), for \(|v|\le3/5\) the function \(g_v(x):=e^{vx}g(x)=\chi_L(x)e^{vx}g(x)\) has
\[
 \|g_v\|_{X_\alpha}\le \mathcal M_{\alpha,L}\|g\|_{X_\alpha},
 \qquad
 \widehat{g_v}(u)=G(u+iv).
 \tag{2.10}
\]
For \(|u-k|\le2\) one has the elementary lower bounds
\[
 (1+u^2)^{1/2}\ge 5^{-1/2}(1+k^2)^{1/2},
 \qquad
 L(u)\ge \frac1{\log(e+2)}L_k\quad(\alpha>0),
\]
valid for all \(k\in\mathbb Z\). Hence, with
\[
 c_0=c_0(\alpha):=\frac1{\sqrt5\,(\log(e+2))^\alpha},
\]
we have \(W_\alpha(u)^2\ge c_0(1+k^2)^{1/2}L_k^\alpha\) on \(|u-k|\le2\). Since each real \(u\) belongs to at most five of the blocks \([k-2,k+2]\),
\[
 \begin{aligned}
 \sum_{k\in\mathbb Z}(1+k^2)^{1/2}L_k^\alpha A_k
 &\le \frac1{c_0}\sum_{k\in\mathbb Z}
   \int_{-3/5}^{3/5}\int_{k-2}^{k+2}
     W_\alpha(u)^2|G(u+iv)|^2\,du\,dv \\
 &\le \frac{5}{c_0}\int_{-3/5}^{3/5}\|W_\alpha\widehat{g_v}\|_2^2\,dv \\
 &= \frac{10\pi}{c_0}\int_{-3/5}^{3/5}\|g_v\|_{X_\alpha}^2\,dv
 \le C_3\|g\|_{X_\alpha}^2,
 \end{aligned}
 \tag{2.11}
\]
where
\[
 C_3:=\frac{12\pi}{c_0}\mathcal M_{\alpha,L}^2 .
 \tag{2.12}
\]
Now let \(z_\rho=\gamma_\rho+i\eta_\rho\) be a zero with \(\gamma_\rho\in I_k\). Then \(|\eta_\rho|<\frac12\), so the closed disc \(|w-z_\rho|\le r_0=1/10\) is contained in the rectangle \([k-2,k+2]\times[-3/5,3/5]\). Since \(|G|^2\) is subharmonic, the mean-value inequality gives
\[
 |G(z_\rho)|^2
 \le \frac1{\pi r_0^2}\int_{|w-z_\rho|\le r_0}|G(w)|^2\,dA(w)
 \le \frac1{\pi r_0^2}A_k.
\]
Summing over the \(M_k\) zeros in \(I_k\) and using Cauchy–Schwarz,
\[
 \sum_{\gamma_\rho\in I_k}|G(z_\rho)|
 \le \sqrt{M_k}\,\Bigl(\sum_{\gamma_\rho\in I_k}|G(z_\rho)|^2\Bigr)^{1/2}
 \le \frac{M_k}{\sqrt{\pi r_0^2}}\,A_k^{1/2}.
\]
Therefore, by (2.8) and Cauchy–Schwarz again,
\[
 \begin{aligned}
 \sum_\rho |G(z_\rho)|
 &\le \frac{C_0}{\sqrt{\pi r_0^2}}
   \sum_{k\in\mathbb Z}L_k A_k^{1/2} \\
 &\le \frac{C_0}{\sqrt{\pi r_0^2}}
 \left(\sum_{k\in\mathbb Z}\frac{L_k^2}{(1+k^2)^{1/2}L_k^\alpha}\right)^{1/2}
 \left(\sum_{k\in\mathbb Z}(1+k^2)^{1/2}L_k^\alpha A_k\right)^{1/2}\\
 &\le \frac{C_0\sqrt{C_3}}{\sqrt{\pi r_0^2}}\,
      S_\alpha^{1/2}\,\|g\|_{X_\alpha},
 \end{aligned}
\]
where
\[
 S_\alpha:=\sum_{k\in\mathbb Z}\frac{L_k^{\,2-\alpha}}{\sqrt{1+k^2}} .
 \tag{2.13}
\]
The series \(S_\alpha\) converges if and only if \(\alpha>3\), since for \(|k|\ge2\) its terms are comparable to \((\log|k|)^{2-\alpha}/|k|\). At \(\alpha=3\) it diverges like \(\sum 1/(|k|\log|k|)\). Thus (2.7) holds with
\[
 C_{\mathrm{zs}}(\alpha,L)
 :=\frac{C_0}{\sqrt{\pi r_0^2}}\sqrt{C_3 S_\alpha}
 =\frac{10\,C_0}{\sqrt{\pi}}\sqrt{C_3 S_\alpha}
 \tag{2.14}
\]
because \(r_0=1/10\). \(\square\)

---

## 3. The exact endpoint theorem

#### Theorem 3.1 (continuous Riemann–Weil identity on \(X_\alpha\))

Fix \(\alpha>3\) and \(L>0\). Let \(g\in X_\alpha(\mathbb R)\) be real and even with \(\operatorname{supp}g\subset[-L,L]\). Then:

1. \(g\) has a continuous representative, \(g(0)\) and \(g(\pm\log n)\) are well defined for all \(n\ge2\), and only finitely many prime terms are nonzero.
2. The boundary integral, the prime sum, the archimedean integral \(A(g)\), and the zero sum \(\sum_\rho\widehat g(z_\rho)\) all converge absolutely.
3. Identity (1.3) holds for \(g\).

Moreover, the identity is continuous in the \(X_\alpha\)-norm on the real even compact-support subspace, with zero-sum bound (2.7) and archimedean bound (2.4).

#### Proof

The boundary term and the prime term require \(g\) on a compact set and point values. Since \(\alpha>3>1\), Lemma 2.2 gives continuous point evaluations. Since \(\operatorname{supp}g\subset[-L,L]\), only \(2\le n\le e^L\) occur in the prime sum, and \(\cosh(x/2)\) is bounded on \([-L,L]\), so the first two terms of (1.3) are well defined. The archimedean term converges absolutely by Lemma 2.3 because \(\phi/W_\alpha\in L^2\) for \(\alpha>3\). The zero sum converges absolutely by Lemma 2.6.

Now choose, by Lemma 2.5, real even \(g_j\in C_c^\infty((-L-1,L+1))\) with \(g_j\to g\) in \(X_\alpha\). For each \(j\), Theorem 1.1 gives (1.3). We pass to the limit term by term:

* \(\int\cosh(x/2)g_j\to\int\cosh(x/2)g\) by Cauchy–Schwarz on \([-L-1,L+1]\).
* \(g_j(0)\to g(0)\) and \(g_j(\pm\log n)\to g(\pm\log n)\) for the finitely many \(n\le e^{L+1}\) by Lemma 2.2; terms with \(e^L<n\le e^{L+1}\) have limit \(g(\pm\log n)=0\).
* \(A(g_j)\to A(g)\) by Lemma 2.3.
* \(\sum_\rho\widehat{g_j}(z_\rho)\to\sum_\rho\widehat g(z_\rho)\) by Lemma 2.6 applied to \(g_j-g\).

Hence (1.3) passes to \(g\), and the absolute convergence statements are those already proved. \(\square\)

### Corollary 3.2 (position relative to the archived Sobolev threshold)

Since \(X_0=H^{1/2}(\mathbb R)\) and \(X_\alpha\subset H^{1/2}\) for \(\alpha>0\), Theorem 3.1 gives a strictly finer positive endpoint than the archived \(H^s\), \(s>1/2\), result: it permits test functions of exactly \(H^{1/2}\)-logarithmic regularity \(H^{1/2}(\log H)^{\alpha/2}\) with any \(\alpha>3\), though no positive logarithmic power reaches \(H^{1/2+\varepsilon}\) for any \(\varepsilon>0\). The borderline \(\alpha=0\) is the archived critical space \(H^{1/2}\), where the identity fails; the refined exact logarithmic threshold is \(\alpha=3\).

---

## 4. Sharpness for \(\alpha\le3\): explicit compactly supported packets

We now prove that no exponent \(\alpha\le3\) can work. The mechanism is the archimedean functional \(A\), even when all point evaluations are already bounded (\(1<\alpha\le3\)).

### Lemma 4.1 (separated cosine packets)

Fix \(L>0\) and \(\alpha\in\mathbb R\). Choose a real even \(\eta\in C_c^\infty((-L/4,L/4))\) with \(\eta\ge0\), \(\eta(0)>0\). Then there exist \(D_0\ge1\) and \(C_\eta>0\) such that for every \(D\ge D_0\) and every finite real sequence \((a_k)_{k=1}^N\),
\[
 \left\|\eta(x)\sum_{k=1}^N a_k\cos(Dkx)\right\|_{X_\alpha}^{\,2}
 \le C_\eta\sum_{k=1}^N a_k^2(1+D^2k^2)^{1/2}L(Dk)^\alpha .
 \tag{4.1}
\]
For \(g_N(x):=\eta(x)\sum_{k=1}^N a_k\cos(Dkx)\), one has
\[
 A(g_N)=\sum_{k=1}^N a_k J_k,
 \qquad
 J_k:=\frac1{2\pi}\int_{\mathbb R}\widehat\eta(s)\phi(s+Dk)\,ds .
 \tag{4.2}
\]
Moreover, there exist \(k_1\ge1\) and constants \(0<c_\eta\le C_\eta'<\infty\) such that for all \(k\ge k_1\),
\[
 c_\eta\log(e+Dk)\le J_k\le C_\eta'\log(e+Dk).
 \tag{4.3}
\]

#### Proof

Fourier inversion gives
\[
 \widehat{g_N}(t)=\frac12\sum_{k=1}^N a_k
   \bigl[\widehat\eta(t-Dk)+\widehat\eta(t+Dk)\bigr].
 \tag{4.4}
\]
The weight \(W_\alpha\) is slowly varying on bounded frequency intervals, and \(\widehat\eta\) is Schwartz. Write \(w_k:=W_\alpha(Dk)^2=(1+D^2k^2)^{1/2}L(Dk)^\alpha\), and set
\[
 G_{k\ell}:=\frac1{2\pi}\int_{\mathbb R}W_\alpha(t)^2
 \,\widehat e_k(t)\widehat e_\ell(t)\,dt,
 \qquad
 \widehat e_k(t):=\frac12\bigl[\widehat\eta(t-Dk)+\widehat\eta(t+Dk)\bigr].
\]
For every \(m\ge1\) there is \(A_m<\infty\) with
\(|\widehat\eta(s)|\le A_m(1+|s|)^{-m}\) and
\(|\widehat\eta'(s)|\le A_m(1+|s|)^{-m}\) (the derivative bound is used only to compare weights on bounded intervals). On the support where \(t\) stays within distance \(1\) of \(Dk\), the ratio \(W_\alpha(t)^2/w_k\) is bounded uniformly in \(k\); outside that region the polynomial growth of \(W_\alpha(t)^2/w_k\) is absorbed by the Schwartz decay of \(\widehat\eta\). Hence
\[
 G_{kk}\le C_1 w_k .
\]
For \(k\ne\ell\), on the region near \(Dk\) we have
\(|t-D\ell|\ge \frac34D|k-\ell|\) and \(\widehat\eta(t-D\ell)\) is bounded by
\(A_m(1+\frac34D|k-\ell|)^{-m}\); the same holds with \(k,\ell\) interchanged, and the bumps near \(-Dk,-D\ell\) give the same bounds. Using
\(w_k/w_\ell\le C_\alpha(1+|k-\ell|)^{1+|\alpha|}\) (a consequence of the definition of \(w_k\) and \(D\ge1\)) and taking \(m>3+|\alpha|\), we obtain
\[
 \frac{|G_{k\ell}|}{\sqrt{w_kw_\ell}}
 \le C_2(1+D|k-\ell|)^{-2}
 \qquad(k\ne\ell),
\]
with \(C_2\) independent of \(D\) (the constants in the Schwartz bounds depend on \(\eta,\alpha,m\), not on \(D\)). Choosing \(D_0\) so large that
\(C_2\sum_{m\ne0}(1+D|m|)^{-2}\le\frac12\) for all \(D\ge D_0\), the Schur test gives
\[
 \sum_{k,\ell=1}^N a_ka_\ell G_{k\ell}
 \le C_3\sum_{k=1}^N a_k^2w_k ,
\]
which is (4.1). This is the standard almost-orthogonality argument for separated frequency packets.

Formula (4.2) follows by inserting (4.4) into (1.4) and using \(\phi\) even and \(\widehat\eta\) even:
\[
 A(g_N)=\frac{1}{4\pi}\sum_{k=1}^N a_k
  \int_{\mathbb R}[\widehat\eta(t-Dk)+\widehat\eta(t+Dk)]\phi(t)\,dt
 =\sum_{k=1}^N a_k J_k.
\]
For (4.3), write for the moment
\[
 \widetilde J_k:=\int_{\mathbb R}\widehat\eta(s)\phi(s+Dk)\,ds=2\pi J_k .
\]
Since \(\eta\ge0\) and \(\eta(0)>0\), we have \(\widehat\eta(0)=\int_{\mathbb R}\eta>0\). For fixed \(s\), the asymptotic (2.1) gives
\[
 \frac{\phi(s+Dk)}{L(Dk)}
 =\frac{\log(Dk+s)+o(1)}{\log(e+Dk)}\longrightarrow 1
 \qquad(k\to\infty).
\]
Moreover, by (2.1) and \(\log(e+t)\ge1\), for \(Dk+|s|\ge8\),
\[
 |\phi(s+Dk)|\le C L(s+Dk)\le 2C L(s)L(Dk),
\]
while for the finitely many remaining \(k\) the bound is absorbed into constants; the function \(s\mapsto L(s)|\widehat\eta(s)|\) belongs to \(L^1(\mathbb R)\) because \(\widehat\eta\) is Schwartz. Dominated convergence therefore gives
\[
 \frac{\widetilde J_k}{L(Dk)}\longrightarrow
 \int_{\mathbb R}\widehat\eta(s)\,ds=2\pi\eta(0)>0.
\]
Hence \(J_k/L(Dk)\to\eta(0)>0\), which in particular yields \(k_1\ge1\) and constants \(0<c_\eta\le C_\eta'<\infty\) with (4.3). \(\square\)

### 4.2 A coefficient lemma

For \(\alpha\le3\) and \(k\ge2\) put
\[
 L_k^\ast:=\log(e+k),\qquad
 c_k:=\frac{(L_k^\ast)^{1-\alpha/2}}{\sqrt k},
 \qquad
 A_k:=\sum_{j=2}^k c_j^2 .
 \tag{4.5}
\]
Then \(A_k\to\infty\), because
\[
 c_k^2\sim \frac{(\log k)^{2-\alpha}}{k},
\]
and for \(\alpha\le3\) the exponent satisfies \(2-\alpha\ge-1\), so \(\sum c_k^2=\infty\). Define for \(k\ge2\)
\[
 b_k:=\frac{c_k}{\sqrt{A_k}\,\log(e+A_k)},
 \qquad
 a_k:=\frac{b_k}{\sqrt{k}\,(L_k^\ast)^{\alpha/2}}.
 \tag{4.6}
\]
Then
\[
 \sum_{k=2}^\infty b_k^2<\infty
 \qquad\text{and}\qquad
 \sum_{k=2}^\infty a_k L_k^\ast=\infty .
 \tag{4.7}
\]

#### Proof

Since \(A_k-A_{k-1}=c_k^2\) and \(A\mapsto (A\log^2(e+A))^{-1}\) is decreasing,
\[
 b_k^2=\frac{A_k-A_{k-1}}{A_k\log^2(e+A_k)}
 \le\int_{A_{k-1}}^{A_k}\frac{dA}{A\log^2(e+A)} ,
\]
so \(\sum b_k^2<\infty\). Also
\[
 a_kL_k^\ast=b_k c_k
 =\frac{c_k^2}{\sqrt{A_k}\log(e+A_k)}.
\]
Because \(c_k^2\to0\) and \(A_k\to\infty\), we have \(c_k^2/A_k\to0\), the ratio
\(\log(e+A_{k-1})/\log(e+A_k)\to1\), and the decreasing function
\(G(A)=1/(\sqrt A\log(e+A))\) satisfies \(G(A_{k-1})\le2G(A_k)\) for all \(k\ge K\) with some \(K\ge3\). Therefore, for \(k\ge K\),
\[
 \frac{c_k^2}{\sqrt{A_k}\log(e+A_k)}
 \ge \frac12\int_{A_{k-1}}^{A_k}\frac{dA}{\sqrt A\log(e+A)} .
\]
Summing,
\[
 \sum_{k=2}^N a_kL_k^\ast
 \ge \frac12\int_{A_{K-1}}^{A_N}\frac{dA}{\sqrt A\log(e+A)}
 \longrightarrow\infty,
\]
because \(\int^\infty dA/(\sqrt A\log A)=\infty\). This proves (4.7). \(\square\)

### 4.3 Sharpness theorem

#### Theorem 4.2 (failure for every \(\alpha\le3\))

Let \(\alpha\le3\) and \(L>0\). There exists a sequence of real even functions
\(g_N\in C_c^\infty((-L,L))\) such that
\[
 \sup_{N\ge N_0}\|g_N\|_{X_\alpha}<\infty,
 \qquad
 A(g_N)\longrightarrow+\infty .
 \tag{4.8}
\]
Consequently the archimedean functional \(A\) is unbounded on the compactly supported subspace of \(X_\alpha\); in particular, the Riemann–Weil identity cannot extend as a bounded identity to \(X_\alpha\) for any \(\alpha\le3\).

#### Proof

Choose \(\eta\in C_c^\infty((-L/4,L/4))\) as in Lemma 4.1, and choose \(D\ge D_0\). Choose \(k_0\ge k_1\) so large that \(Dk\ge8\) for \(k\ge k_0\). For \(k\ge k_0\) replace the initial index \(2\) in (4.5)–(4.6) by \(k_0\) (this changes only finitely many terms and preserves the conclusions). Define
\[
 g_N(x):=\eta(x)\sum_{k=k_0}^N a_k\cos(Dkx),
 \qquad N\ge k_0 .
\]
Then \(g_N\in C_c^\infty((-L,L))\), is real and even. By (4.1) and (4.6),
\[
 \|g_N\|_{X_\alpha}^2
 \le C_\eta\sum_{k=k_0}^N a_k^2(1+D^2k^2)^{1/2}L(Dk)^\alpha .
\]
For \(k\ge k_0\), the multiplier
\((1+D^2k^2)^{1/2}L(Dk)^\alpha\) is bounded by a constant depending on \(D,\alpha\) times
\(k(L_k^\ast)^\alpha\). Hence
\[
 \|g_N\|_{X_\alpha}^2
 \le C_\eta'\sum_{k=k_0}^N a_k^2\,k(L_k^\ast)^\alpha
 =C_\eta'\sum_{k=k_0}^N b_k^2\le C_\eta''<\infty .
\]
On the other hand, by (4.2) and (4.3),
\[
 A(g_N)=\sum_{k=k_0}^N a_kJ_k
 \ge c_\eta\sum_{k=k_0}^N a_k\log(e+Dk)
 \ge c_\eta\sum_{k=k_0}^N a_k L_k^\ast
 \longrightarrow+\infty
\]
by (4.7). This proves (4.8). \(\square\)

### Remark 4.3 (point evaluation at \(\alpha\le1\))

The same packet construction with the residual sequence
\(c_k=(kL_k^\alpha)^{-1/2}\) gives, for \(\alpha\le1\), smooth even compactly supported \(h_N\) with
\(\sup_N\|h_N\|_{X_\alpha}<\infty\) while
\(h_N(0)=\eta(0)\sum_{k\le N}a_k\to\infty\). Thus the point-trace threshold \(\alpha>1\) of Lemma 2.2 is also sharp on compactly supported smooth tests. We omit the repetition of the identical Schur-test argument.

---

## 5. Interpretation and limitations

1. **One further obstruction beyond the atom.** The archived Part V identified the atomic prime measure as the source of the \(H^{1/2}\) threshold. In the logarithmic Hilbert scale, point evaluation at \(\log2\) is repaired as soon as \(\alpha>1\). Nevertheless, the archimedean term requires \(\alpha>3\). Thus a logarithmic power correction of order \(1<\alpha\le3\) makes every prime term finite but still does not make the classical identity a bounded formula: the high-frequency logarithm \(\phi(t)\sim\log|t|\) and the logarithmic zero density combine to force the cubic logarithmic weight. At \(\alpha=3\) the failure is exactly logarithmic.

2. **Zero sampling.** Our sufficient weighted sampling estimate uses the same series
\(\sum L_k^{2-\alpha}/\sqrt{1+k^2}\), which converges exactly for \(\alpha>3\). This is the second, independent appearance of the exponent \(3\).

3. **Relation to Weil positivity.** At \(\alpha>3\), the Weil quadratic form \(g=F*\widetilde F\) extends continuously to the compactly supported real-even \(X_\alpha\)-scale; positivity there is the same classical Weil criterion, not a new proof of RH. For \(\alpha\le3\), the form is not a bounded functional because the archimedean term already fails on smooth tests with bounded \(X_\alpha\)-norm.

4. **What is not claimed.** We do not prove RH. We do not settle the full Lorentz–Sobolev/Besov classification, nor distributional renormalization of the atomic obstruction, nor localization of Weil positivity to a fixed support interval. The sharpness theorem at \(\alpha\le3\) proves unboundedness on smooth compactly supported tests; it does not assert that a single \(g\in X_\alpha\) has a divergent archimedean integral, although such a single function may likely be obtained by a diagonal gliding-hump argument. The constant \(C_0\) in (2.8) is left as an admissible classical zero-density constant and is not optimized. No claim of literature priority is made.

---

## 6. Numerical corroboration

The deterministic script `verify.py` (saved output `verify_output.txt`) performs the following checks:

1. **Binet/digamma bound (2.1) and comparability (2.2):** evaluates the left side of (2.1) at sample \(y\) and checks the explicit constant \(2/3\); checks (2.2) on sample frequencies.
2. **Point-trace integral (2.3):** truncated integrals at increasing \(R\) show divergence at \(\alpha\le1\) and convergence for \(\alpha>1\).
3. **Archimedean dual integral (2.4):** truncated integrals at \(\alpha=2,3,4\) show divergence for \(\alpha\le3\) and convergence for \(\alpha=4\).
4. **Zero-sampling series (2.13):** partial sums for \(\alpha=2.5,3,3.5,4\) show divergence at and below \(3\), convergence above \(3\).
5. **Coefficient construction (4.5)–(4.7):** at \(\alpha=3\) and \(\alpha=2\), partial sums show \(\sum b_k^2\) converging while \(\sum b_kc_k=\sum a_kL_k^\ast\) diverges.
6. **Explicit formula (1.3) for a compactly supported test:** for \(g(x)=(1-x^2)^4\mathbf 1_{|x|\le1}\in X_\alpha\) (\(\alpha>3\)), numerical evaluation of both sides with 40 zeta zeros agrees to below \(10^{-8}\) (observed residual \(3.2\times10^{-9}\)), corroborating signs and constants.

These computations corroborate the analytic proofs; they are not used as hypotheses in any proof.

---

## 7. Open points and limitations

1. RH remains open and is never used as a theorem.
2. Only the logarithmic Hilbert family \(X_\alpha\) is classified here. The exact behavior of standard Lorentz–Sobolev \(H^{1/2,1}\), Besov \(B^{1/2}_{2,q}\), and weighted spaces with non-power-log weights is not settled in this report, beyond the observation that the present proof shows the precise logarithmic Hilbert threshold \(\alpha=3\).
3. Distributional renormalization of the atomic prime term (as opposed to logarithmic regularization) and localization of Weil positivity on a fixed support interval remain open from the archived Part V report.
4. Our sharpness statement is the exact negation of boundedness on smooth compactly supported tests; a pointwise divergent representative in \(X_\alpha\), \(\alpha\le3\), and the sharp status of the zero-sum functional at \(\alpha=3\) are not asserted.
