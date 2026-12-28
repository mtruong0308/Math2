# Exact zero-sampling threshold in the iterated-logarithmic Lorentz scale for the Riemann–Weil explicit formula

**Status and scope.** This report settles one concrete open point left by the accepted report `smy58ipnt/m6` (its Limitations item 3: weights other than the pure logarithmic weight \(W_\alpha=(1+\xi^2)^{1/4}\ell^{\alpha/2}\)): it determines the exact threshold for absolute zero sampling and boundedness of the zero-sum functional on compactly supported real even tests in the three-parameter iterated-logarithmic Lorentz family
\[
  W_{\alpha,\beta}(\xi)
  :=(1+\xi^2)^{1/4}\ell(\xi)^{\alpha/2}L(\xi)^{\beta/2},
  \qquad
  \ell(\xi):=\log(e+|\xi|),\quad
  L(\xi):=\log(e+\ell(\xi)).
\]
The Riemann Hypothesis is neither proved nor assumed; the classical Riemann–Weil explicit formula is used only in its unconditional compact-support form. No literature-priority claim is made. Prior accepted inputs and the new results proved here are separated in `sources.md`.

---

## 0. Summary

Let \(1\le q\le\infty\) and put \(q'=q/(q-1)\) for \(1<q<\infty\), \(q'=\infty\) for \(q=1\), \(q'=1\) for \(q=\infty\). Define
\[
  \|g\|_{X_{\alpha,\beta;q}}
  :=\frac1{\sqrt{2\pi}}
    \bigl\|W_{\alpha,\beta}\,\widehat g\bigr\|_{L^{2,q}}^* ,
\tag{0.1}
\]
with the standard Lorentz \(L^{2,q}\)-quasi-norm of `smy578f5e/m5` (a norm for \(1\le q\le\infty\)). When \(\beta=0\), \(X_{\alpha,0;q}=X_{\alpha,q}\) is exactly the two-parameter scale of `smy58ipnt/m6`.

Define condition \((\mathcal T_{\alpha,\beta;q})\) by
\[
  \begin{cases}
    q=1:\quad \alpha>2,\ \ \text{or}\ \ \bigl(\alpha=2\ \text{and}\ \beta\ge0\bigr),\\[1mm]
    1<q<\infty:\quad \alpha>4-\dfrac2q,\ \ \text{or}\ \
      \Bigl(\alpha=4-\dfrac2q\ \text{and}\ \beta>2-\dfrac2q\Bigr),\\[2mm]
    q=\infty:\quad \alpha>4,\ \ \text{or}\ \ \bigl(\alpha=4\ \text{and}\ \beta>2\bigr).
  \end{cases}
\tag{0.2}
\]

**Main theorem (Theorem 2.1).** Fix \(L>0\). For real even \(g\in C_c^\infty((-L,L))\), the following are equivalent:

1. the absolute zero-sampling inequality
   \[
     \sum_\rho |\widehat g(z_\rho)|\le C(\alpha,\beta,q,L)\,\|g\|_{X_{\alpha,\beta;q}}
   \tag{0.3}
   \]
   holds with a finite constant;
2. the zero-sum functional \(Z(g):=\sum_\rho\widehat g(z_\rho)\) is bounded in the \(X_{\alpha,\beta;q}\)-norm on \(C_{c,L}^\infty\);
3. condition \((\mathcal T_{\alpha,\beta;q})\) holds.

Moreover, whenever \((\mathcal T_{\alpha,\beta;q})\) fails, there is an explicit sequence of real even \(g_N\in C_c^\infty((-L,L))\), independent of the zeta zeros, with
\[
  \sup_N\|g_N\|_{X_{\alpha,\beta;q}}<\infty,
  \qquad
  A(g_N)\longrightarrow+\infty,
  \qquad
  Z(g_N)=A(g_N)+O_{\alpha,\beta,q,L}(1)\longrightarrow+\infty,
\tag{0.4}
\]
and hence \(\sum_\rho|\widehat g_N(z_\rho)|\to\infty\).

In particular:

* Setting \(\beta=0\) recovers exactly the two-parameter threshold \(\alpha\ge2\) (\(q=1\)), \(\alpha>4-2/q\) (\(1<q<\infty\)), \(\alpha>4\) (\(q=\infty\)) of `smy58ipnt/m6`.
* At the critical exponent \(\alpha=4-2/q\) (\(1<q<\infty\)): sampling holds iff \(\beta>2-2/q\), and fails at and below \(\beta=2-2/q\); the double-critical point \((\alpha,\beta)=(4-2/q,2-2/q)\) is excluded.
* At \(q=1,\alpha=2\): sampling holds iff \(\beta\ge0\); at \(q=\infty,\alpha=4\): iff \(\beta>2\).
* Equivalently, \((\mathcal T_{\alpha,\beta;q})\) is precisely the membership
  \[
    h_{\alpha/2-1,\ \beta/2}\in L^{2,q'} ,
    \qquad
    h_{a,b}(\xi):=(1+\xi^2)^{-1/4}\ell(\xi)^{-a}L(\xi)^{-b}
    =\frac{\ell(\xi)}{W_{\alpha,\beta}(\xi)} .
  \tag{0.5}
  \]

The proof combines three new inputs with the analytic mean-value sampling bound and the dyadic packets of prior accepted work: (a) the exact Lorentz-membership criterion for the iterated-log kernel \(h_{a,b}\) (Lemma 3.1); (b) the pointwise weight comparison for \(W_{\alpha,\beta}\) and the resulting Lorentz multiplier theorem (Lemmas 4.1–4.2); (c) the generalized dyadic-packet norm estimate (Lemma 5.1). Necessity uses the explicit coefficient table (5.6), including log-modified coefficients at the single boundary and a further iterated-log modification at the double-critical boundary.

---

## 1. Notation, classical inputs, and quoted prior facts

### 1.1 Fourier convention, zeros, and test spaces

We use
\[
  \widehat g(\xi)=\int_{\mathbb R}g(x)e^{-ix\xi}\,dx,
  \qquad
  g(x)=\frac1{2\pi}\int_{\mathbb R}\widehat g(\xi)e^{ix\xi}\,d\xi .
\]
Non-trivial zeros of \(\zeta\) are written \(\rho=\beta+i\gamma\), counted with multiplicity, and
\[
  z_\rho:=\frac{\rho-\frac12}{i}
  =\gamma+i\Bigl(\frac12-\beta\Bigr),
  \qquad |\operatorname{Im}z_\rho|<\frac12 .
\tag{1.1}
\]
For \(L>0\), \(C_{c,L}^\infty\) denotes the real even functions in \(C_c^\infty((-L,L))\).

### 1.2 Lorentz spaces

For a measurable function \(f\) on \(\mathbb R\), let
\[
  \mu_f(t):=|\{\xi:|f(\xi)|>t\}|,\qquad
  f^*(s):=\inf\{t\ge0:\mu_f(t)\le s\}\quad(s>0),
\]
and, for \(1\le q<\infty\),
\[
  \|f\|_{L^{2,q}}^*
  :=\left(\int_0^\infty \bigl[s^{1/2}f^*(s)\bigr]^q\,\frac{ds}{s}\right)^{1/q},
  \qquad
  \|f\|_{L^{2,\infty}}^*
  :=\sup_{s>0}s^{1/2}f^*(s).
\]
This is the convention of `smy578f5e/m5` and `smy58ipnt/m6`; at \(q=2\), \(\|f\|_{L^{2,2}}^*=\|f\|_{L^2}\). We use Lorentz–Hölder:
\[
  \int_{\mathbb R}|fg|\,d\xi
  \le \|f\|_{L^{2,q}}^*\,\|g\|_{L^{2,q'}}^* ,
\tag{1.2}
\]
and the Lorentz convolution bound
\[
  \|K*h\|_{L^{2,q}}^*\le C_q\,\|K\|_{L^1}\,\|h\|_{L^{2,q}}^*
  \qquad(1\le q\le\infty),
\tag{1.3}
\]
which follows by real interpolation of the \(L^1\to L^1\) and \(L^\infty\to L^\infty\) convolution bounds.

We write
\[
  \ell(\xi):=\log(e+|\xi|)\ge1,
  \qquad
  L(\xi):=\log(e+\ell(\xi))\ge1,
\tag{1.4}
\]
so that \(\ell(\xi)\asymp\log|\xi|\) and \(L(\xi)\asymp\log\log|\xi|\) as \(|\xi|\to\infty\). For \(\alpha,\beta\in\mathbb R\),
\[
  W_{\alpha,\beta}(\xi)
  :=(1+\xi^2)^{1/4}\ell(\xi)^{\alpha/2}L(\xi)^{\beta/2},
  \qquad
  \|g\|_{X_{\alpha,\beta;q}}
  :=\frac1{\sqrt{2\pi}}\|W_{\alpha,\beta}\widehat g\|_{L^{2,q}}^* .
\tag{1.5}
\]
At \(\beta=0\) this is the weight and norm of `smy58ipnt/m6`.

### 1.3 Classical Riemann–Weil identity and local zero count

For every real even \(g\in C_c^\infty(\mathbb R)\) the zero sum converges absolutely and
\[
  Z(g):=\sum_\rho\widehat g(z_\rho)=Q(g)
\tag{1.6}
\]
with
\[
  Q(g)
  =2\int_{\mathbb R}\cosh\Bigl(\frac{x}{2}\Bigr)g(x)\,dx
   -g(0)\log\pi
   +A(g)
   -2\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}g(\log n),
  \qquad
  A(g):=\frac1{2\pi}\int_{\mathbb R}\widehat g(t)\,\phi(t)\,dt,
\tag{1.7}
\]
where \(\phi(t)=\operatorname{Re}\psi(\frac14+\frac{it}{2})\). This is the classical compact-support explicit formula used in archived Part V and in `smy578f5e/m5`, `smy58ipnt/m6`.

We also use the classical Riemann–von Mangoldt local zero count: for the fixed radius \(r_0:=\frac1{10}\) there is an absolute constant \(C_0=C_0(r_0)<\infty\) such that
\[
  \sup_{u\in\mathbb R}\#\{\rho:|\gamma_\rho-u|\le r_0\}
  \le C_0\,\ell(u),
\tag{1.8}
\]
where the count is with multiplicity. (This is (1.5) of `smy58ipnt/m6`; it follows from \(N(T+1)-N(T)=O(\log T)\) and finiteness of zeros in bounded ordinate strips.)

### 1.4 Quoted prior packet facts

We quote, without reproving, the following facts from the dyadic packet lemma of `smy578f5e/m5` (Lemma 3.1; restated as Prior Lemma 1.2 of `smy58ipnt/m6`). Fix \(L>0\) and choose an even real \(\psi\in C_c^\infty((-L/2,L/2))\) with \(\psi(0)=1\). Put
\[
  e_j(x):=\psi(2^jx)\cos(2^jx),\qquad j\ge1,
  \qquad
  \Phi(s):=\frac12\bigl(\widehat\psi(s-1)+\widehat\psi(s+1)\bigr).
\tag{1.9}
\]
Then \(e_j\in C_c^\infty((-L,L))\) are real even, \(e_j(0)=1\), \(\operatorname{supp}e_j\subset[-L/2^{j+1},L/2^{j+1}]\subset[-L/4,L/4]\), and
\[
  \widehat e_j(\xi)=2^{-j}\Phi(\xi/2^j),
  \qquad
  \Phi\ \text{is even, real, Schwartz},\qquad
  \int_{\mathbb R}\Phi(s)\,ds=2\pi\,\psi(0)=2\pi .
\tag{1.10}
\]
Moreover there is \(J_0=J_0(\psi)\ge1\) such that for all \(j\ge J_0\),
\[
  \frac{\log2}{2}\,j\le A(e_j)\le 2\log2\,j,
  \qquad\text{in particular }A(e_j)>0.
\tag{1.11}
\]
Consequently, for every finite sequence \(c_j\ge0\) and \(N\ge J_0\),
\[
  A\Bigl(\sum_{j=J_0}^N c_je_j\Bigr)
  =\sum_{j=J_0}^N c_jA(e_j)
  \ge \frac{\log2}{2}\sum_{j=J_0}^N j\,c_j .
\tag{1.12}
\]

We also quote the analytic mean-value sampling bound proved in `smy58ipnt/m6`, Section 3.2: with \(G(z):=\widehat g(z)\) for a real even \(g\in C_c^\infty((-L,L))\) and \(r_0=\frac1{10}\),
\[
  \sum_\rho |G(z_\rho)|
  \le \frac1{\pi r_0^2}
     \int_{|v|\le 3/5}\int_{\mathbb R} N(u)\,|G(u+iv)|\,du\,dv,
  \qquad
  N(u):=\#\{\rho:|\gamma_\rho-u|\le r_0\}.
\tag{1.13}
\]
Indeed this is the disk mean-value identity applied to the entire function \(G\), summed over zeros and integrated by Tonelli; it is quoted here as prior accepted material.

---

## 2. Main theorem

### Theorem 2.1 (exact zero-sampling threshold in \(X_{\alpha,\beta;q}\))

Fix \(L>0\), \(\alpha,\beta\in\mathbb R\), \(1\le q\le\infty\). The following assertions are equivalent:

1. There exists \(C(\alpha,\beta,q,L)<\infty\) such that for every real even \(g\in C_c^\infty((-L,L))\),
   \[
     \sum_\rho|\widehat g(z_\rho)|\le C(\alpha,\beta,q,L)\,\|g\|_{X_{\alpha,\beta;q}} .
   \tag{2.1}
   \]
2. The zero-sum functional \(Z(g)=\sum_\rho\widehat g(z_\rho)\), defined on \(C_{c,L}^\infty\) by the absolutely convergent zero sum, is bounded:
   \[
     \sup_{g\in C_{c,L}^\infty\setminus\{0\}}
     \frac{|Z(g)|}{\|g\|_{X_{\alpha,\beta;q}}}<\infty .
   \tag{2.2}
   \]
3. Condition \((\mathcal T_{\alpha,\beta;q})\) of (0.2) holds.

Moreover, if \((\mathcal T_{\alpha,\beta;q})\) fails, then the explicit packet sequence \(g_N=\sum_{j=J_0}^N c_je_j\) of Section 5 satisfies
\[
  \sup_N\|g_N\|_{X_{\alpha,\beta;q}}<\infty,
  \qquad
  A(g_N)\longrightarrow+\infty,
  \qquad
  Z(g_N)=Q(g_N)\longrightarrow+\infty .
\tag{2.3}
\]

### Remark 2.2 (dual form of the threshold)

Put
\[
  a:=\frac{\alpha}{2}-1,\qquad b:=\frac{\beta}{2}.
\]
Then
\[
  h_{a,b}(\xi):=(1+\xi^2)^{-1/4}\ell(\xi)^{-a}L(\xi)^{-b}
  =\frac{\ell(\xi)}{W_{\alpha,\beta}(\xi)} .
\]
By Lemma 3.1 below, \(h_{a,b}\in L^{2,q'}\) is equivalent to:
\[
  \begin{array}{ll}
    q=1\ (q'=\infty): & a>0,\ \text{or}\ (a=0\ \text{and}\ b\ge0),\\[1mm]
    1<q<\infty\ \bigl(q'=\frac{q}{q-1}\bigr):
      & aq'>1,\ \text{or}\ \bigl(aq'=1\ \text{and}\ bq'>1\bigr),\\[1mm]
    q=\infty\ (q'=1): & a>1,\ \text{or}\ \bigl(a=1\ \text{and}\ b>1\bigr).
  \end{array}
\tag{2.4}
\]
Substituting \(a=\alpha/2-1\), \(b=\beta/2\) gives exactly \((\mathcal T_{\alpha,\beta;q})\) of (0.2).

---

## 3. Membership of the iterated-log kernel in Lorentz spaces

### Lemma 3.1 (iterated-log Lorentz membership)

Let \(a,b\in\mathbb R\), \(1\le r\le\infty\), and
\[
  h_{a,b}(\xi):=(1+\xi^2)^{-1/4}\ell(\xi)^{-a}L(\xi)^{-b},
  \qquad
  \ell(\xi)=\log(e+|\xi|),\quad L(\xi)=\log(e+\ell(\xi)).
\]
Then \(h_{a,b}\in L^{2,r}(\mathbb R)\) if and only if:

* if \(1\le r<\infty\): either \(ar>1\), or \(ar=1\) and \(br>1\);
* if \(r=\infty\): either \(a>0\), or \(a=0\) and \(b\ge0\).

#### Proof

The factor \((1+\xi^2)^{-1/4}\) is comparable to \(|\xi|^{-1/2}\) for \(|\xi|\ge1\), and the set \(|\xi|\le e^e\) is bounded and its contribution belongs to every \(L^{2,r}\). For \(s:=|\xi|\ge e^e\),
\[
  \ell(\xi)=\log s+O(1),\qquad
  L(\xi)=\log\log s+O(1),
\]
because \(\log s\le\ell(\xi)\le\log s+1\) and \(\log(e+\ell(\xi))=\log\log s+O(1)\). Hence, with
\[
  F(s):=s^{-1/2}(\log s)^{-a}(\log\log s)^{-b}\qquad(s\ge e^e),
\]
there are constants \(0<c_1\le c_2<\infty\), depending only on \(a,b\), such that
\[
  c_1F(|\xi|)\le |h_{a,b}(\xi)|\le c_2F(|\xi|)
  \qquad(|\xi|\ge e^e).
\]
By monotonicity of the decreasing rearrangement, it suffices to decide when \(F\in L^{2,r}([e^e,\infty))\).

Write \(s=e^\tau\), \(\tau=\log s\ge e\), and \(w=\log\tau=\log\log s\). Then
\[
  F(s)=e^{-\tau/2}\tau^{-a}(\log\tau)^{-b}.
\]
For \(\tau\ge\tau_0(a,b)\) large, the logarithmic derivative in \(\tau\),
\[
  \frac{d}{d\tau}\log F
  =-\frac12-\frac{a}{\tau}-\frac{b}{\tau\log\tau},
\]
is negative, so \(s\mapsto F(s)\) is strictly decreasing on \([e^{\tau_0},\infty)\). Increasing \(\tau_0\) if necessary and discarding a bounded initial interval, let \(s(t)\) be the unique solution of \(F(s(t))=t\) for \(0<t<F(e^{\tau_0})\). Put
\[
  T:=\log(1/t)\longrightarrow\infty\quad(t\downarrow0),\qquad
  \tau(t):=\log s(t).
\]
The equation \(F(s(t))=t\) reads
\[
  T=\frac{\tau}{2}+a\log\tau+b\log\log\tau.
\tag{3.1}
\]
Since \(\log\tau=o(\tau)\) and \(\log\log\tau=o(\tau)\) as \(\tau\to\infty\), (3.1) yields \(\tau(t)=2T(1+o(1))\), hence
\[
  \log\tau(t)=\log T+O(1),\qquad
  \log\log\tau(t)=\log\log T+O(1).
\tag{3.2}
\]
Differentiating (3.1) with respect to \(T\) gives
\[
  1=\frac{d\tau}{dT}\left(\frac12+\frac{a}{\tau}+\frac{b}{\tau\log\tau}\right),
  \qquad\text{so}\qquad
  \frac{d\tau}{dT}\longrightarrow 2 .
\tag{3.3}
\]
Moreover, since \(\mu_F(t)=|\{s\ge e^{\tau_0}:F(s)>t\}|=s(t)-e^{\tau_0}\) for \(0<t<F(e^{\tau_0})\), we have \(\mu_F(t)\sim s(t)=e^{\tau(t)}\) as \(t\downarrow0\). At \(s=s(t)\),
\[
  t\,s(t)^{1/2}
  =(\log s(t))^{-a}(\log\log s(t))^{-b}
  =\tau(t)^{-a}(\log\tau(t))^{-b}
  \asymp T^{-a}(\log T)^{-b}.
\tag{3.4}
\]
Because \(F^*\) is the inverse of \(F\), substituting \(u=\mu_F(t)=e^{\tau(t)}-e^{\tau_0}\) and using (3.3),
\[
  \int_{u_0}^\infty \bigl[u^{1/2}F^*(u)\bigr]^r\,\frac{du}{u}
  \asymp
  \int_{T_0}^\infty \bigl[t\,\mu_F(t)^{1/2}\bigr]^r\,dT
  \asymp
  \int_{T_0}^\infty T^{-ar}(\log T)^{-br}\,dT.
\tag{3.5}
\]
The last integral converges if and only if \(ar>1\), or \(ar=1\) and \(br>1\) (at \(ar=1\), it is \(\int^\infty dT/(T(\log T)^{br})\)). This proves the criterion for \(1\le r<\infty\). For \(r=\infty\),
\[
  \|F\|_{L^{2,\infty}}^*
  =\sup_{u>0}u^{1/2}F^*(u)
  \asymp \sup_{T\ge T_0} T^{-a}(\log T)^{-b},
\tag{3.6}
\]
which is finite exactly when \(a>0\), or \(a=0\) and \(b\ge0\). \(\square\)

---

## 4. Proof of sufficiency

### 4.1 Pointwise weight comparison and the Lorentz multiplier bound

**Lemma 4.1.** For all \(\alpha,\beta\in\mathbb R\) and all \(u,\eta\in\mathbb R\),
\[
  W_{\alpha,\beta}(u+\eta)\le R_{\alpha,\beta}(\eta)\,W_{\alpha,\beta}(u),
\tag{4.1}
\]
where
\[
  R_{\alpha,\beta}(\eta)
  :=2^{\,1/4+|\alpha|/2+|\beta|/2}
    (1+\eta^2)^{1/4}\ell(\eta)^{|\alpha|/2}L(\eta)^{|\beta|/2}.
\tag{4.2}
\]
Consequently, for every \(a\in C_c^\infty(\mathbb R)\) and \(1\le q\le\infty\), multiplication by \(a\) is bounded on \(X_{\alpha,\beta;q}\):
\[
  \|ag\|_{X_{\alpha,\beta;q}}
  \le M_{\alpha,\beta,q}(a)\,\|g\|_{X_{\alpha,\beta;q}},
\tag{4.3}
\]
where
\[
  M_{\alpha,\beta,q}(a)
  :=C_q\,\|K_a\|_{L^1},
  \qquad
  K_a(\eta):=\frac1{2\pi}|\widehat a(\eta)|\,R_{\alpha,\beta}(\eta)
  \in L^1(\mathbb R).
\tag{4.4}
\]

#### Proof

For \(x,y\ge0\) we have
\[
  1+(x+y)^2\le2(1+x^2)(1+y^2),
\]
and, since \(e+x+y\le(e+x)(e+y)\),
\[
  \ell(x+y)\le\ell(x)+\ell(y)\le2\ell(x)\ell(y),
  \qquad
  L(x+y)\le L(x)+L(y)\le2L(x)L(y),
\]
using \(\ell\ge1\), \(L\ge1\). Applying these inequalities twice, first to \((|u|,|\eta|)\) and also to \((|u+\eta|,|\eta|)\) using \(|u|\le|u+\eta|+|\eta|\), gives
\[
  \ell(u+\eta)\le2\ell(u)\ell(\eta),
  \qquad
  \ell(u)\le2\ell(u+\eta)\ell(\eta),
\]
hence \(\ell(u+\eta)\ge\ell(u)/(2\ell(\eta))\), and identically
\(L(u+\eta)\le2L(u)L(\eta)\), \(L(u+\eta)\ge L(u)/(2L(\eta))\). If \(\alpha\ge0\), the upper bound gives
\(\ell(u+\eta)^{\alpha/2}\le2^{\alpha/2}\ell(u)^{\alpha/2}\ell(\eta)^{\alpha/2}\); if \(\alpha<0\), the lower bound gives
\(\ell(u+\eta)^{\alpha/2}\le(2\ell(\eta))^{|\alpha|/2}\ell(u)^{\alpha/2}\). Thus in both cases
\[
  \ell(u+\eta)^{\alpha/2}
  \le 2^{|\alpha|/2}\ell(u)^{\alpha/2}\ell(\eta)^{|\alpha|/2},
\]
and identically
\[
  L(u+\eta)^{\beta/2}
  \le 2^{|\beta|/2}L(u)^{\beta/2}L(\eta)^{|\beta|/2}.
\]
Combining these with \(1+(u+\eta)^2\le2(1+u^2)(1+\eta^2)\) yields (4.1)–(4.2).

Now let \(f:=W_{\alpha,\beta}\widehat g\). Since \(\widehat{ag}=(2\pi)^{-1}\widehat a*\widehat g\),
\[
  W_{\alpha,\beta}(\xi)\,|\widehat{ag}(\xi)|
  \le\frac1{2\pi}\int_{\mathbb R}|\widehat a(\eta)|\,R_{\alpha,\beta}(\eta)\,
     W_{\alpha,\beta}(\xi-\eta)\,|\widehat g(\xi-\eta)|\,d\eta
  =\bigl(K_a*|f|\bigr)(\xi).
\]
The function \(K_a\) is integrable because \(\widehat a\) is Schwartz and \(R_{\alpha,\beta}(\eta)\) grows at most polynomially in \(\eta\) times logarithms. Applying (1.3) gives
\[
  \|W_{\alpha,\beta}\widehat{ag}\|_{L^{2,q}}^*
  \le C_q\|K_a\|_{L^1}\|f\|_{L^{2,q}}^*,
\]
which is (4.3). \(\square\)

### 4.2 The analytic mean-value sampling step

Assume \((\mathcal T_{\alpha,\beta;q})\) holds, i.e. by Lemma 3.1 and Remark 2.2,
\[
  h_{a,b}\in L^{2,q'}(\mathbb R),
  \qquad a=\frac{\alpha}{2}-1,\quad b=\frac{\beta}{2}.
\tag{4.5}
\]
Let \(g\in C_{c,L}^\infty\) and \(G(z)=\widehat g(z)\). Quote the prior mean-value sampling bound (1.13):
\[
  \sum_\rho |G(z_\rho)|
  \le \frac1{\pi r_0^2}
     \int_{|v|\le3/5}\int_{\mathbb R} N(u)\,|G(u+iv)|\,du\,dv.
\tag{4.6}
\]
Fix a real even \(\chi_L\in C_c^\infty((-L-1,L+1))\) equal to \(1\) on \([-L,L]\), and for \(|v|\le3/5\) put
\[
  a_v(x):=\chi_L(x)e^{vx}\in C_c^\infty(\mathbb R),
  \qquad
  g_v(x):=e^{vx}g(x)=a_v(x)g(x).
\]
By Lemma 4.1, \(M_{\alpha,\beta,L}:=\sup_{|v|\le3/5}M_{\alpha,\beta,q}(a_v)<\infty\) is finite (the family \(a_v\) is compact in \(C_c^\infty\)), so
\[
  \|g_v\|_{X_{\alpha,\beta;q}}\le M_{\alpha,\beta,L}\,\|g\|_{X_{\alpha,\beta;q}} .
\tag{4.7}
\]
Also \(\widehat{g_v}(u)=G(u+iv)\). Writing \(f_v:=W_{\alpha,\beta}\widehat{g_v}\), we have
\[
  |G(u+iv)|=\frac{|f_v(u)|}{W_{\alpha,\beta}(u)},
  \qquad
  \|f_v\|_{L^{2,q}}^*=\sqrt{2\pi}\,\|g_v\|_{X_{\alpha,\beta;q}}
  \le\sqrt{2\pi}\,M_{\alpha,\beta,L}\,\|g\|_{X_{\alpha,\beta;q}}.
\tag{4.8}
\]
Using \(N(u)\le C_0\ell(u)\) from (1.8) and
\(\ell(u)/W_{\alpha,\beta}(u)=h_{a,b}(u)\), Lorentz–Hölder (1.2) in the \(u\)-variable gives for each \(|v|\le3/5\):
\[
\begin{aligned}
  \int_{\mathbb R}N(u)\,|G(u+iv)|\,du
  &\le C_0\int_{\mathbb R}|f_v(u)|\,h_{a,b}(u)\,du\\
  &\le C_0\,\|f_v\|_{L^{2,q}}^*\,\|h_{a,b}\|_{L^{2,q'}}^*\\
  &\le C_0\sqrt{2\pi}\,M_{\alpha,\beta,L}\,
      \|h_{a,b}\|_{L^{2,q'}}^*\,\|g\|_{X_{\alpha,\beta;q}} .
\end{aligned}
\tag{4.9}
\]
Integrating over \(|v|\le3/5\) (length \(6/5\)) in (4.6) and using \(r_0=1/10\) yields
\[
  \sum_\rho|\widehat g(z_\rho)|
  \le C(\alpha,\beta,q,L)\,\|g\|_{X_{\alpha,\beta;q}},
\tag{4.10}
\]
with the explicit majorant
\[
  C(\alpha,\beta,q,L)
  :=\frac{1}{\pi r_0^2}\cdot\frac65\cdot C_0\sqrt{2\pi}\,
     M_{\alpha,\beta,L}\,\|h_{a,b}\|_{L^{2,q'}}^*
  =\frac{120}{\pi}\,C_0\sqrt{2\pi}\,
     M_{\alpha,\beta,L}\,\|h_{a,b}\|_{L^{2,q'}}^* .
\tag{4.11}
\]
By (4.5) and Lemma 3.1, the right side is finite precisely under \((\mathcal T_{\alpha,\beta;q})\). This proves that condition 3 implies condition 1 (absolute zero sampling), which trivially implies condition 2. \(\square\)

At the endpoint \(q=1,\alpha=2,\beta\ge0\), one has \(h_{0,\beta/2}\le h_{0,0}=(1+\xi^2)^{-1/4}\) because \(L\ge1\) and \(\beta\ge0\); the prior bound \(\|h_0\|_{L^{2,\infty}}^*\le\sqrt2\) of `smy578f5e/m5` therefore also gives an explicit end-point constant.

---

## 5. Proof of necessity and the explicit failure packets

### 5.1 Generalized dyadic packet norm estimate

**Lemma 5.1.** Fix \(L>0\), \(\alpha,\beta\in\mathbb R\), \(1\le q\le\infty\), and let \(e_j\) be the packets of (1.9). Let \(c_j\ge0\) and put
\[
  d_j:=c_j\,j^{\alpha/2}\bigl(\log(e+j)\bigr)^{\beta/2}.
\tag{5.1}
\]
Suppose that, after discarding an inessential finite initial segment,
\[
  d_{j+1}\le d_j\le4d_{j+1},
  \qquad
  d_j\ge a\,j^{-D},
  \qquad
  c_j\le\frac{C_0}{j}
\tag{5.2}
\]
for constants \(a>0,D\ge0,C_0<\infty\). Then there are finite constants \(C_{\mathrm L}=C_{\mathrm L}(L,\psi,\alpha,\beta,q,C_0,a,D)\) and \(J_0\) such that for every \(N\ge J_0\),
\[
  \Bigl\|\sum_{j=J_0}^N c_je_j\Bigr\|_{X_{\alpha,\beta;q}}
  \le C_{\mathrm L}
     \left(1+\Bigl(\sum_{j=J_0}^N d_j^q\Bigr)^{1/q}\right)
\tag{5.3}
\]
(with the supremum over \(j\le N\) in place of the sum when \(q=\infty\)). The estimate is independent of the zeta zeros.

#### Proof

Partition \(\xi\)-space into \(A_k:=\{2^{k-1}\le|\xi|<2^k\}\) for \(k\ge1\) and the central region \(|\xi|\le1\). On \(A_k\),
\[
  \ell(\xi)\asymp k,\qquad L(\xi)\asymp\log(e+k),
\]
so with \(D_k:=k^{\alpha/2}(\log(e+k))^{\beta/2}\) there is \(C_1=C_1(\alpha,\beta)<\infty\) such that
\[
  W_{\alpha,\beta}(\xi)\le C_1\,2^{k/2}D_k\qquad(\xi\in A_k,\ k\ge1).
\tag{5.4}
\]
Let \(f_N(\xi):=W_{\alpha,\beta}(\xi)\widehat{g_N}(\xi)\) with \(g_N=\sum_{j=J_0}^N c_je_j\). Using (1.10),
\[
  f_N(\xi)=W_{\alpha,\beta}(\xi)\sum_{j=J_0}^N c_j\,2^{-j}\Phi(\xi/2^j).
\tag{5.5}
\]
The central region contributes a uniform constant because \(W_{\alpha,\beta}\) is bounded on \(|\xi|\le1\) and
\(\sum_{j\ge J_0}c_j2^{-j}\le C_0\sum j^{-1}2^{-j}<\infty\). In the same way finitely many \(k<k_0\) (depending on \(J_0\) and the constants in the estimates below) are absorbed into a fixed compact piece.

Fix \(\xi\in A_k\), \(k\ge k_0\), and write \(s:=\xi/2^k\in[\frac12,1]\) in absolute value. Write \(j=k+l\in[J_0,N]\).

*For \(l\ge0\) (so \(j\ge k\ge k_0\)):* from \(c_j=d_jj^{-\alpha/2}(\log(e+j))^{-\beta/2}\) and (5.4),
\[
  \bigl|W_{\alpha,\beta}(\xi)c_j2^{-j}\Phi(\xi/2^j)\bigr|
  \le C_1\,d_j\,2^{-k/2}2^{-l}
    \Bigl(\frac{k}{j}\Bigr)^{\alpha/2}
    \Bigl(\frac{\log(e+k)}{\log(e+j)}\Bigr)^{\beta/2}
    |\Phi(s2^{-l})|.
\tag{5.6}
\]
For \(l\ge0\), \((k/j)^{\alpha/2}\le(1+l)^{|\alpha|/2}\),
\((\log(e+k)/\log(e+j))^{\beta/2}\le C_{\beta}(1+l)^{|\beta|/2}\), and \(d_j\le d_k\) for \(j\ge k\). Since \(|\Phi(s2^{-l})|\) is bounded on \(s2^{-l}\in(0,1]\),
\[
  \sum_{l\ge0,\ k+l\le N}\text{(term of (5.6))}
  \le C_2\,d_k\,2^{-k/2}.
\tag{5.7}
\]

*For \(l=-m<0\), \(1\le m\le k/2\):* then \(j=k-m\ge k/2\). Note that \(2^{-j}=2^{-k+m}=2^{-k}2^m\). The ratios \((k/j)^{\alpha/2}\) and \((\log(e+k)/\log(e+j))^{\beta/2}\) are bounded by a constant depending only on \(\alpha,\beta\); and \(d_j\le4^m d_k\). Using the Schwartz bound \(|\Phi(u)|\le C_M(1+|u|)^{-M}\) with \(|u|=|s|2^m\ge2^{m-1}\),
\[
  \sum_{1\le m\le k/2}\text{(term)}
  \le C_3\,d_k2^{-k/2}\sum_{m\ge1}2^{m}4^m2^{-M(m-1)}
  \le C_4\,d_k2^{-k/2}
\tag{5.8}
\]
after choosing \(M\) so large that \(8\cdot2^{-M}\le\frac12\).

*For \(m>k/2\) (so \(j<k/2\)):* keep the form before (5.6), use \(|\Phi(\xi/2^j)|\le C_M2^{-M(k-j-1)}\) and \(2^{-j}\le1\):
\[
  \bigl|W_{\alpha,\beta}(\xi)c_j2^{-j}\Phi(\xi/2^j)\bigr|
  \le C\,2^{k/2}D_k\,c_j\,2^{-M(k-j-1)}.
\]
Since \(\sum_{j\le N}c_j\le C_0\sum_{j\ge1}1/j\) is not enough here, use the actual range \(j<k/2\) and \(c_j\le C_0/j\le C_0\):
\[
  \sum_{j<k/2}\text{(term)}
  \le C_5\,D_k\,2^{k/2}2^{-M(k/2-1)}\log(e+k)
  \le C_6\,D_k\,2^{-(M-1)k/2}\log(e+k).
\tag{5.9}
\]
By (5.2), \(d_k\ge a k^{-D}\), while \(D_k=k^{\alpha/2}(\log(e+k))^{\beta/2}\) grows at most like a fixed power of \(k\). Choosing \(M>2\) larger if necessary (then the factor \(2^{-(M-2)k/2}\) beats every power of \(k\)), (5.9) is at most
\(\frac12d_k2^{-k/2}\) for all \(k\ge k_0\). Combining with (5.7)–(5.8) gives
\[
  |f_N(\xi)|\le C_7\,d_k\,2^{-k/2}
  \qquad(\xi\in A_k,\ k_0\le k\le N).
\tag{5.10}
\]

For \(k>N\) the same split applies with all \(j\le N\), but now \(j\le N\) implies \(m=k-j\ge k-N=:r\ge1\). In the range \(m\le k/2\), use \(d_j\le4^{N-j}d_N=4^{m-r}d_N\) (from the ratio assumption) to get
\[
  \sum_{r\le m\le k/2}\text{(term)}
  \le C_8\,d_N\,2^{-k/2}2^{-c_1r}
\tag{5.11}
\]
for some \(c_1>0\) depending on \(M\). In the range \(m>k/2\), (5.9) is for \(k\ge N\ge k_0\) bounded by
\(C_9\,D_k2^{-(M-1)k/2}\log(e+k)\), which for large \(N\) is at most
\(C_{10}d_N2^{-k/2}2^{-c_2r}\) (because \(d_N\ge aN^{-D}\) and the exponential decay beats the powers of \(N\) and \(k\)). Enlarging the constant to absorb the finitely many \(N<k_0\), we obtain for all \(k>N\)
\[
  |f_N(\xi)|\le C_{11}\,d_N\,2^{-k/2}2^{-c(k-N)}
  \qquad(\xi\in A_k,\ k>N)
\tag{5.12}
\]
with some \(c>0\) independent of \(N\).

Set
\[
  H_k:=\begin{cases}
    C_{12}\,d_k\,2^{-k/2}, & k_0\le k\le N,\\[1mm]
    C_{12}\,d_N\,2^{-k/2}2^{-c(k-N)}, & k>N,
  \end{cases}
  \qquad C_{12}:=\max(C_7,C_{11}).
\tag{5.13}
\]
Then \((H_k)_{k\ge k_0}\) is nonincreasing (for \(k\ge N\), \(H_{k+1}/H_k=2^{-1/2}2^{-c}\le1\)) and
\[
  \log\frac{H_k}{H_{k+1}}\le B<\infty
  \qquad(k\ge k_0)
\tag{5.14}
\]
for a constant \(B\) independent of \(N\): for \(k<N\) this follows from \(d_k\le4d_{k+1}\), and for \(k\ge N\) from \(H_k/H_{k+1}=2^{1/2+c}\). By (5.10), (5.12), and the bound on the fixed compact set \(E:=\{|\xi|\le 2^{k_0-1}\}\),
\[
  \mu_{f_N}(t)\le |E|+\sum_{\substack{k\ge k_0\\ H_k>t}}2^k
  \qquad(t>0).
\tag{5.15}
\]
For \(t\in[H_{K+1},H_K)\) with \(K\ge k_0\), the monotonicity of \(H_k\) gives
\[
  \mu_{f_N}(t)\le |E|+2^{K+1},
  \qquad
  t\,\mu_{f_N}(t)^{1/2}\le C_{13}\,t\,2^{K/2}
  \le C_{13}\,H_K\,2^{K/2}.
\tag{5.16}
\]
Since
\[
  H_K\,2^{K/2}=
  \begin{cases}
    C_{12}\,d_K, & k_0\le K\le N,\\
    C_{12}\,d_N\,2^{-c(K-N)}, & K>N,
  \end{cases}
\tag{5.17}
\]
and \(\int_{H_{K+1}}^{H_K}dt/t\le B\) by (5.14), summing over \(K\) yields
\[
  \|f_N\|_{L^{2,q}}^{*q}
  \le C_{14}\left(1+\sum_{k=k_0}^N d_k^q+d_N^q\sum_{r\ge1}2^{-crq}\right)
  \le C_{15}\left(1+\sum_{j=1}^N d_j^q\right)
\tag{5.18}
\]
for \(q<\infty\); for \(q=\infty\) the same computation with supremum gives \(\|f_N\|_{L^{2,\infty}}^*\le C(1+\sup_{j\le N}d_j)\). The region \(t\ge H_{k_0}\) is absorbed into the constant because \(f_N\) is bounded on the compact set \(E\) etc.; equivalently the finite initial intervals contribute at most a constant times \(1+\sum_{j\le N}d_j^q\). Dividing by \(\sqrt{2\pi}\) proves (5.3). \(\square\)

### 5.2 Coefficient choices in every failure region

Assume now that \((\mathcal T_{\alpha,\beta;q})\) fails. Write
\[
  \ell_j:=\log(e+j),\qquad \Lambda_j:=\log(e+\ell_j)\qquad(j\ge1),
\]
so that \(d_j=c_jj^{\alpha/2}\ell_j^{\beta/2}\). Choose \(c_j\) according to the following table.

\[
\begin{array}{c|c|c|c}
  \text{failure region} & \text{parameters} & c_j & d_j=c_jj^{\alpha/2}\ell_j^{\beta/2}\\ \hline
  q=1,\ \alpha<2
    & -
    & j^{-2}
    & j^{\alpha/2-2}\ell_j^{\beta/2}\\[1mm]
  q=1,\ \alpha=2,\ \beta<0
    & \gamma=\max(0,1+\beta/4)
    & j^{-2}\ell_j^{-\gamma}
    & j^{-1}\ell_j^{\beta/2-\gamma}\\[1mm]
  1<q<\infty,\ \alpha<4-\dfrac2q
    & -
    & j^{-2}
    & j^{\alpha/2-2}\ell_j^{\beta/2}\\[1mm]
  1<q<\infty,\ \alpha=4-\dfrac2q,\ \beta<2-\dfrac2q
    & \gamma=\dfrac12\bigl(1+\dfrac{\beta}{2}+\dfrac1q\bigr)
    & j^{-2}\ell_j^{-\gamma}
    & j^{-1/q}\ell_j^{\beta/2-\gamma}\\[2mm]
  1<q<\infty,\ \alpha=4-\dfrac2q,\ \beta=2-\dfrac2q
    & \delta=\dfrac12\bigl(1+\dfrac1q\bigr)
    & j^{-2}\ell_j^{-1}\Lambda_j^{-\delta}
    & j^{-1/q}\ell_j^{-1/q}\Lambda_j^{-\delta}\\[2mm]
  q=\infty,\ \alpha<4
    & -
    & j^{-2}
    & j^{\alpha/2-2}\ell_j^{\beta/2}\\[1mm]
  q=\infty,\ \alpha=4,\ \beta\le2
    & \gamma=\max(0,\beta/2)
    & j^{-2}\ell_j^{-\gamma}
    & \ell_j^{\beta/2-\gamma}
\end{array}
\tag{5.19}
\]

In every row \(c_j>0\), \(c_j\le C_0/j\) for all sufficiently large \(j\), and after increasing the initial index \(J_0\) the sequence \(d_j\) satisfies \(d_{j+1}\le d_j\le4d_{j+1}\) and \(d_j\ge a j^{-D}\) for suitable finite \(a>0,D\). (These are standard one-variable monotonicity and slow-variation facts for \(j^{-\rho}\) times powers of \(\log j\) and \(\log\log j\).) The summability/divergence properties are as follows.

* **Strict regions with \(q<\infty\):** \(\alpha<2\) (for \(q=1\)), \(\alpha<4-2/q\) (for \(1<q<\infty\)). With \(c_j=j^{-2}\),
  \[
    d_j^q=j^{q(\alpha/2-2)}\ell_j^{q\beta/2},
  \]
  and \(q(\alpha/2-2)<-1\) is exactly the corresponding strict failure inequality; hence \(\sum_jd_j^q<\infty\).
* **Strict region \(q=\infty,\alpha<4\):** \(d_j=j^{\alpha/2-2}\ell_j^{\beta/2}\to0\), so \(\sup_jd_j<\infty\).
* **Boundary \(q=1,\alpha=2,\beta<0\):** with \(\gamma=\max(0,1+\beta/4)\le1\), one has \(\gamma>1+\beta/2\), so the exponent of \(\ell_j\) in \(d_j=j^{-1}\ell_j^{\beta/2-\gamma}\) is \(<-1\), giving \(\sum_jd_j<\infty\); while
  \(\gamma\le1\) gives \(\sum_jjc_j=\sum_jj^{-1}\ell_j^{-\gamma}=\infty\).
* **Boundary \(1<q<\infty,\alpha=4-2/q,\beta<2-2/q\):** with \(\gamma=\frac12(1+\frac{\beta}{2}+\frac1q)\in(\frac{\beta}{2}+\frac1q,1)\), we have
  \[
    d_j^q=j^{-1}\ell_j^{q(\beta/2-\gamma)},\qquad q(\beta/2-\gamma)<-1,
  \]
  hence \(\sum d_j^q<\infty\), while \(\gamma<1\) gives
  \(\sum jc_j=\sum j^{-1}\ell_j^{-\gamma}=\infty\).
* **Double-critical boundary \(1<q<\infty,\alpha=4-2/q,\beta=2-2/q\):** with \(\delta=\frac12(1+\frac1q)\in(\frac1q,1)\),
  \[
    d_j^q=j^{-1}\ell_j^{-1}\Lambda_j^{-q\delta},
  \]
  which is summable because \(q\delta>1\); while
  \(\sum jc_j=\sum j^{-1}\ell_j^{-1}\Lambda_j^{-\delta}=\infty\) because \(\delta\le1\).
* **Boundary \(q=\infty,\alpha=4,\beta\le2\):** with \(\gamma=\max(0,\beta/2)\le1\),
  \(d_j=\ell_j^{\beta/2-\gamma}\) is bounded (equal to \(1\) if \(\beta\ge0\), tending to \(0\) if \(\beta<0\)); while
  \(\sum jc_j=\sum j^{-1}\ell_j^{-\gamma}=\infty\) because \(\gamma\le1\).

In all seven rows we also have
\[
  \sum_{j\ge1}c_j<\infty,\qquad
  \sum_{j\ge1}j\,c_j=\infty .
\tag{5.20}
\]
(The first holds because \(c_j\le j^{-2}\) times at most \((\log\log j)^{|\delta|}\), and the second is checked row by row above.)

Let \(J_0\) be so large that the hypotheses of Lemma 5.1 hold and \(A(e_j)>0\) for \(j\ge J_0\), and define
\[
  g_N(x):=\sum_{j=J_0}^N c_j e_j(x),\qquad N\ge J_0.
\tag{5.21}
\]
Then \(g_N\in C_c^\infty((-L,L))\) is real even. By Lemma 5.1 and the
\(\ell^q\)-summability (or \(\ell^\infty\)-boundedness) just checked,
\[
  \sup_{N\ge J_0}\|g_N\|_{X_{\alpha,\beta;q}}<\infty .
\tag{5.22}
\]
By (1.12),
\[
  A(g_N)\ge\frac{\log2}{2}\sum_{j=J_0}^N j\,c_j\longrightarrow+\infty
  \qquad(N\to\infty).
\tag{5.23}
\]

### 5.3 Uniform boundedness of the non-archimedean terms

We check the remaining terms in \(Q(g_N)\) exactly as in the canonical packet construction, using (5.20) and \(e_j\in C_c^\infty((-L/4,L/4))\).

1. **Boundary integral.** For \(j\ge1\),
   \[
     \int_{\mathbb R}\cosh\Bigl(\frac{x}{2}\Bigr)|e_j(x)|\,dx
     \le \frac{\cosh(L/4)}{2^j}\int_{\mathbb R}|\psi(y)|\,dy
     =2^{-j}\cosh(L/4)\|\psi\|_{L^1}.
   \]
   Hence, using \(c_j\le C_0/j\),
   \[
     \Bigl|2\int_{\mathbb R}\cosh\Bigl(\frac{x}{2}\Bigr)g_N(x)\,dx\Bigr|
     \le2\cosh(L/4)\|\psi\|_{L^1}\sum_{j=J_0}^N c_j2^{-j}
     \le C_B<\infty .
   \]
2. **Boundary value.** Since \(e_j(0)=1\), \(g_N(0)=\sum_{j=J_0}^N c_j\), uniformly bounded by \(\sum_jc_j<\infty\) from (5.20).
3. **Prime sum.** Since \(\operatorname{supp}g_N\subset[-L/4,L/4]\), only finitely many integers \(n\ge2\) have \(\log n\le L/4\). For each fixed such \(n\), \(e_j(\log n)=\psi(2^j\log n)\cos(2^j\log n)=0\) whenever \(2^j\log n\ge L/2\), so only finitely many \(j\)'s contribute. Hence \(|g_N(\log n)|\) is uniformly bounded in \(N\) for each such \(n\), and the finite sum \(2\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}g_N(\log n)\) is uniformly bounded in \(N\).

Combining these estimates with the classical identity (1.6)–(1.7) and (5.23),
\[
  Z(g_N)=Q(g_N)=A(g_N)+O_{\alpha,\beta,q,L}(1)\longrightarrow+\infty .
\tag{5.24}
\]
Since \(\sum_\rho|\widehat g_N(z_\rho)|\ge Z(g_N)\), the absolute zero-sampling inequality (2.1) and boundedness (2.2) both fail whenever \((\mathcal T_{\alpha,\beta;q})\) fails. Together with Section 4 this proves Theorem 2.1. \(\square\)

---

## 6. Endpoint discussion and corollaries

### Corollary 6.1 (recovery of the two-parameter threshold)

Setting \(\beta=0\) in (0.2) gives
\[
  q=1:\ \alpha\ge2;\qquad
  1<q<\infty:\ \alpha>4-\frac2q;\qquad
  q=\infty:\ \alpha>4,
\]
which is precisely the threshold (0.3) of `smy58ipnt/m6`. In particular, the boundary condition \(\beta>2-2/q\) becomes empty at \(\beta=0\) because \(2-2/q>0\) for \(q>1\).

### Corollary 6.2 (shape of the three-parameter frontier)

Let \(q\in[1,\infty]\) and let \(q'=q/(q-1)\) (with the usual endpoint conventions). Define
\[
  \alpha_c(q):=4-\frac2q,\qquad
  \beta_c(q):=\frac{2}{q'}
  =\begin{cases}
    0,&q=1,\\[1mm]
    2-\dfrac2q,&1<q<\infty,\\[1mm]
    2,&q=\infty.
  \end{cases}
\]
Then, for fixed \(q\):

* if \(\alpha>\alpha_c(q)\), condition \((\mathcal T_{\alpha,\beta;q})\) holds for every \(\beta\in\mathbb R\);
* if \(\alpha<\alpha_c(q)\), it holds for no \(\beta\in\mathbb R\);
* if \(\alpha=\alpha_c(q)\), then it holds iff \(\beta\ge\beta_c(q)\) for \(q=1\), and iff \(\beta>\beta_c(q)\) for \(1<q\le\infty\).

Thus the frontier is the lexicographic surface \(\alpha>\alpha_c(q)\), or \(\alpha=\alpha_c(q)\) with the indicated strict/non-strict condition on \(\beta\). In particular:

* at \(q=2\): the threshold is \(\alpha>3\), or \(\alpha=3\) with \(\beta>1\); for \(\beta=0\) one recovers the sharp Hilbert endpoint \(\alpha>3\);
* for \(1<q<\infty\), at \(\alpha=4-2/q\) the exact threshold is \(\beta>2-2/q\); the double-critical point \(\alpha=4-2/q,\ \beta=2-2/q\) is excluded and requires the third-level logarithmic packet coefficients \(j^{-2}\ell_j^{-1}\Lambda_j^{-\delta}\);
* at \(q=1,\alpha=2\) the endpoint is included precisely for \(\beta\ge0\); at \(q=\infty,\alpha=4\) it is included precisely for \(\beta>2\).

---

## 7. Deterministic verification

The script `verify.py` (saved output `verify_output.txt`) performs deterministic checks, none of which is used as a proof in Sections 1–5:

1. symbolic/numerical verification of the equivalence between \((\mathcal T_{\alpha,\beta;q})\) and the exponent conditions of Lemma 3.1 for a grid of \((q,\alpha,\beta)\), including all endpoint regimes and the reduction \(\beta=0\) to `smy58ipnt/m6`;
2. numerical evaluation of the iterated-log tail integral \(\int_{T_0}^{T} T^{-ar}(\log T)^{-br}\,dT\) (via the substitution \(v=\log T\)) on both sides of the criteria \(ar\gtrless1\), \(ar=1, br\gtrless1\), including the double-critical logarithmic divergence;
3. direct rearrangement checks for \(h_{a,b}\) on sample parameter sets, comparing the numerically solved quantile function with the claimed asymptotic \(\tau^{-a}(\log\tau)^{-b}\);
4. summability/divergence checks of the coefficient table (5.19) in every row, including the log and iterated-log boundary rows, and the auxiliary conditions \(\sum c_j<\infty\), \(\sum jc_j=\infty\);
5. checks of the elementary weight inequalities \(\ell(x+y)\le2\ell(x)\ell(y)\), \(L(x+y)\le2L(x)L(y)\) and of (4.1)–(4.2) on a grid;
6. explicit dyadic packet checks: \(\psi(0)=1\), \(\int\Phi=2\pi\), \(e_j(0)=1\), and \(A(e_j)/(j\log2)\to1\) with \(A(e_j)>0\) for small \(j\);
7. arithmetic checks of the constants in the mean-value sampling bound (4.11): \(r_0=1/10\), strip radius \(3/5\), and geometric factor \(1/(\pi r_0^2)\cdot6/5=120/\pi\).

All numerical checks are corroborative only; the theorem is proved analytically in Sections 3–5.

---

## 8. Scope, limitations, and relation to archived work

1. **Riemann Hypothesis.** Nothing here proves or assumes RH. The classical Riemann–Weil identity is used only in its unconditional compact-support form (1.6)–(1.7), exactly as in archived Part V and the accepted reports `smy55x32g/m2`, `smy578f5e/m5`, `smy58ipnt/m6`.
2. **What is settled.** The open point of `smy58ipnt/m6` (Limitations item 3: weights other than \(W_\alpha\)) is settled for the concrete three-parameter iterated-logarithmic family \(W_{\alpha,\beta}=(1+\xi^2)^{1/4}\ell^{\alpha/2}L^{\beta/2}\): condition \((\mathcal T_{\alpha,\beta;q})\) is necessary and sufficient for both absolute zero sampling and boundedness of the zero-sum functional on \(C_{c,L}^\infty\), including all endpoint cases.
3. **What is not claimed.** We do not classify arbitrary weights \(w(\xi)(1+\xi^2)^{1/4}\), general slowly varying weights, Lorentz–Besov mixed spaces, or non-compactly supported tests. We do not optimize the constants \(C_0\) in the local zero count, \(M_{\alpha,\beta,L}\), or \(\|h_{a,b}\|_{L^{2,q'}}^*\). In the failure region we exhibit a bounded sequence of smooth compactly supported packets with divergent zero sum, independent of the zeta zeros; we do not produce a single element of the completed space \(X_{\alpha,\beta;q}\) with divergent zero sum and do not assert a distributional renormalization of the atomic prime measure.
4. **Relation to archived work.** Prior accepted material is used only through the classical explicit formula, the classical Riemann–von Mangoldt local zero count, the Lorentz-space definitions and convolution/Hölder facts, Prior packet facts (1.9)–(1.12) from `smy578f5e/m5` Lemma 3.1 / `smy58ipnt/m6` Prior Lemma 1.2, and the analytic mean-value sampling bound (1.13) proved in `smy58ipnt/m6` Section 3.2. The new contributions are: the iterated-log Lorentz membership Lemma 3.1; the pointwise weight comparison and Lorentz multiplier bound Lemmas 4.1–4.2; the generalized dyadic-packet norm estimate Lemma 5.1 for \(W_{\alpha,\beta}\); the exact three-parameter threshold Theorem 2.1 and all its endpoint cases; and the explicit coefficient construction of (5.19), including the double-critical log-log row.
5. **Literature priority.** No claim of priority is made.

---

## 9. Verification files

The complete deterministic verification script is `verify.py`; its saved output is `verify_output.txt`, ending with `ALL CHECKS PASSED`. The separation of external/classical tools, prior accepted project material, and new results is recorded in `sources.md`.
