# Exact zero-sampling threshold in the two-parameter Lorentz–logarithmic scale for the Riemann–Weil explicit formula

**Status and scope.** This report settles one open endpoint question left in the accepted report `smy578f5e/m5` (and adjacent to `smy55x32g/m2` and Part V of Volume I): the exact threshold for bounded zero sampling of the Riemann–Weil zero sum on compactly supported real even test functions in the two-parameter Lorentz–logarithmic spaces \(X_{\alpha,q}\), for every \(1\le q\le \infty\). The Riemann Hypothesis is neither proved nor assumed. The classical Riemann–Weil explicit formula is used in its unconditional compact-support form. No literature-priority claim is made; prior accepted results used as inputs and the new results proved here are separated in `sources.md`.

---

## 0. Summary

Let
\[
  W_\alpha(\xi):=(1+\xi^2)^{1/4}\ell(\xi)^{\alpha/2},
  \qquad \ell(\xi):=\log(e+|\xi|),
  \qquad
  \|g\|_{X_{\alpha,q}}:=\frac1{\sqrt{2\pi}}\|W_\alpha\widehat g\|_{L^{2,q}}^* ,
\tag{0.1}
\]
with the standard Lorentz \(L^{2,q}\)-quasi-norm of `smy578f5e/m5`. For \(q=2\), \(X_{\alpha,2}=X_\alpha\) is the logarithmic Hilbert scale of `smy55x32g/m2`.

The archived Hilbert-space result (`smy55x32g/m2`, sharpened at the endpoint in `smy578f5e/m5`) is that absolute zero sampling
\[
  \sum_\rho |\widehat g(z_\rho)|\le C_{\alpha,L}\|g\|_{X_\alpha}
\tag{0.2}
\]
holds on real even \(g\in C_c^\infty((-L,L))\) exactly for \(\alpha>3\). Report `smy578f5e/m5` classified the point evaluation and the archimedean term in \(X_{\alpha,q}\) for all \(q\), but explicitly left open the exact zero-sampling threshold for \(q\ne2\); for \(q=1\) it only observed sufficiency for \(\alpha>3\) via \(X_{\alpha,1}\subset X_{\alpha,2}\).

Here we determine that threshold completely. For \(\alpha\in\mathbb R\), \(1\le q\le \infty\), put
\[
  q':=\frac{q}{q-1}\quad(1<q<\infty),\qquad q'=\infty\ (q=1),\qquad q'=1\ (q=\infty).
\]
Define condition \((\mathcal T_{\alpha,q})\) by
\[
  \begin{cases}
    q=1:\quad \alpha\ge 2,\\[1mm]
    1<q<\infty:\quad \alpha>4-\dfrac2q,\\[2mm]
    q=\infty:\quad \alpha>4.
  \end{cases}
\tag{0.3}
\]

**Main theorem (Theorem 2.1).** Fix \(L>0\). For real even \(g\in C_c^\infty((-L,L))\), the following are equivalent:

1. the absolute zero-sampling inequality
   \[
     \sum_\rho |\widehat g(z_\rho)|\le C(\alpha,q,L)\,\|g\|_{X_{\alpha,q}}
   \tag{0.4}
   \]
   holds with a finite constant;
2. the zero-sum functional \(Z(g):=\sum_\rho\widehat g(z_\rho)\) is bounded in the \(X_{\alpha,q}\)-norm on \(C_{c,L}^\infty\);
3. condition \((\mathcal T_{\alpha,q})\) holds.

Moreover, whenever \((\mathcal T_{\alpha,q})\) fails, there is an explicit sequence of real even \(g_N\in C_c^\infty((-L,L))\), independent of the zeta zeros, with
\[
  \sup_N\|g_N\|_{X_{\alpha,q}}<\infty,
  \qquad
  A(g_N)\longrightarrow+\infty,
  \qquad
  Z(g_N)=A(g_N)+O_{\alpha,q,L}(1)\longrightarrow+\infty,
\]
and hence \(\sum_\rho|\widehat g_N(z_\rho)|\to\infty\).

In particular:

* \(q=1\): the sharp region is \(\alpha\ge2\), improving the inclusion argument \(\alpha>3\) of `smy578f5e/m5`; the endpoint \(\alpha=2\) is included.
* \(q=2\): one recovers the known sharp threshold \(\alpha>3\) of `smy55x32g/m2` and `smy578f5e/m5`.
* \(q=\infty\): the sharp threshold is \(\alpha>4\), with explicit failure at \(\alpha=4\).
* For \(1<q<\infty\): the sharp threshold is the open curve \(\alpha>4-2/q\), strict at the boundary.

The proof has two new ingredients: (a) a Lorentz-space multiplier bound for compactly supported smooth physical-space cutoffs, valid for every \(1\le q\le\infty\); (b) an analytic mean-value sampling estimate linear in \(|\widehat g|\) (rather than quadratic/subharmonic), which combined with Lorentz–Hölder reduces sufficiency to the membership of the kernel
\[
  h_{\alpha-2}(\xi):=(1+\xi^2)^{-1/4}\ell(\xi)^{1-\alpha/2}
  =\ell(\xi)/W_\alpha(\xi)
\]
in \(L^{2,q'}\). Necessity reuses the dyadic packets of `smy578f5e/m5`, but now the non-archimedean terms of the explicit formula are shown to be uniformly bounded even in the range where point evaluations themselves are unbounded.

---

## 1. Definitions, classical inputs, and quoted prior results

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
For \(L>0\), \(C_{c,L}^\infty\) denotes the real even functions in \(C_c^\infty((-L,L))\). The Lorentz spaces \(L^{2,q}(\mathbb R)\) and their quasi-norms are exactly those of `smy578f5e/m5` Section 1.2; we use Lorentz Hölder:
\[
  \int_{\mathbb R}|fg|\,d\xi
  \le \|f\|_{L^{2,q}}^*\,\|g\|_{L^{2,q'}}^* .
\tag{1.2}
\]

### 1.2 Classical Riemann–Weil identity

For every real even \(g\in C_c^\infty(\mathbb R)\) the zero sum converges absolutely and
\[
  Z(g):=\sum_\rho\widehat g(z_\rho)=Q(g),
\tag{1.3}
\]
where
\[
\begin{aligned}
  Q(g)&=
  2\int_{\mathbb R}\cosh\!\Bigl(\frac{x}{2}\Bigr)g(x)\,dx
  -g(0)\log\pi
  +A(g)
  -2\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}g(\log n),\\
  A(g)&=\frac1{2\pi}\int_{\mathbb R}\widehat g(t)\,\phi(t)\,dt,
  \qquad
  \phi(t):=\operatorname{Re}\psi\!\Bigl(\frac14+\frac{it}{2}\Bigr).
\end{aligned}
\tag{1.4}
\]
This is (1.1) of `smy578f5e/m5` and the classical compact-support form of the explicit formula used in archived Part V. We also use the classical Riemann–von Mangoldt zero count: for a fixed radius \(r_0>0\) there is an absolute constant \(C_0=C_0(r_0)<\infty\) such that
\[
  \sup_{u\in\mathbb R}\#\{\rho:|\gamma_\rho-u|\le r_0\}
  \le C_0\,\ell(u).
\tag{1.5}
\]
(We use \(r_0=\frac1{10}\); (1.5) is a standard consequence of \(N(T+1)-N(T)=O(\log T)\) together with the finiteness of zeros in bounded ordinate intervals.)

### 1.3 Quoted prior lemmas

We quote exactly two lemmas from the accepted report `smy578f5e/m5`.

**Prior Lemma 1.1 (power–logarithmic Lorentz membership; `smy578f5e/m5`, Lemma 2.1).**
Let \(\beta\in\mathbb R\), \(1\le r\le\infty\), and
\[
  h_\beta(\xi):=(1+\xi^2)^{-1/4}\ell(\xi)^{-\beta/2}.
\tag{1.6}
\]
Then \(h_\beta\in L^{2,r}(\mathbb R)\) if and only if
\[
  \begin{cases}
    \beta\ge0,& r=\infty,\\
    \beta r/2>1,& 1\le r<\infty.
  \end{cases}
\tag{1.7}
\]
At \(\beta r/2=1\) the norm diverges logarithmically. For \(r=\infty\) and \(\beta=0\),
\[
  \|h_0\|_{L^{2,\infty}}^*\le\sqrt2 .
\tag{1.8}
\]
This was proved there by computing the decreasing rearrangement of \(h_\beta\). Note that \(h_{\alpha-2}=\ell/W_\alpha\).

**Prior Lemma 1.2 (dyadic packet lemma; `smy578f5e/m5`, Lemma 3.1, partial statement).**
Fix \(L>0\) and choose an even real \(\psi\in C_c^\infty((-L/2,L/2))\) with \(\psi(0)=1\). Put
\[
  e_j(x):=\psi(2^jx)\cos(2^jx),
  \qquad j\ge1,
\tag{1.9}
\]
so that \(e_j\in C_c^\infty((-L,L))\) are real even and \(e_j(0)=1\). Let \(\alpha\in\mathbb R\), \(1\le q\le\infty\), and let \(c_j\ge0\), \(d_j:=c_jj^{\alpha/2}\). Suppose that, after an inessential finite initial segment, \(d_{j+1}\le d_j\le4d_{j+1}\), \(d_j\ge a j^{-D}\), and \(c_j\le C_0/j\). Then there are \(C_{\mathrm{L}}<\infty\) and \(J_0\ge1\) (depending only on the fixed data) such that for every \(N\ge1\),
\[
  \Bigl\|\sum_{j=1}^N c_je_j\Bigr\|_{X_{\alpha,q}}
  \le C_{\mathrm{L}}\Bigl(1+\Bigl(\sum_{j=1}^N d_j^q\Bigr)^{1/q}\Bigr)
\tag{1.10}
\]
(with the supremum over \(j\le N\) in place of the sum when \(q=\infty\)), and, for all \(j\ge J_0\),
\[
  \frac{\log2}{2}\,j\le A(e_j)\le 2\log2\,j,
  \qquad
  \sum_{j=1}^N c_je_j(0)=\sum_{j=1}^N c_j ,
\tag{1.11}
\]
hence
\[
  A\Bigl(\sum_{j=J_0}^N c_je_j\Bigr)
  \ge \frac{\log2}{2}\sum_{j=J_0}^N j\,c_j .
\tag{1.12}
\]

We do not re-prove Prior Lemmas 1.1–1.2; both are prior accepted material. All other estimates below are proved directly.

---

## 2. Main theorem

### Theorem 2.1 (exact zero-sampling threshold in \(X_{\alpha,q}\))

Fix \(L>0\), \(\alpha\in\mathbb R\), \(1\le q\le\infty\). The following assertions are equivalent:

1. There exists \(C(\alpha,q,L)<\infty\) such that for every real even \(g\in C_c^\infty((-L,L))\),
   \[
     \sum_\rho|\widehat g(z_\rho)|\le C(\alpha,q,L)\|g\|_{X_{\alpha,q}} .
   \tag{2.1}
   \]
2. The zero-sum functional \(Z(g)=\sum_\rho\widehat g(z_\rho)\), defined on \(C_{c,L}^\infty\) by the classical absolutely convergent zero sum, is bounded:
   \[
     \sup_{g\in C_{c,L}^\infty\setminus\{0\}}
     \frac{|Z(g)|}{\|g\|_{X_{\alpha,q}}}<\infty .
   \tag{2.2}
   \]
3. Condition \((\mathcal T_{\alpha,q})\) of (0.3) holds.

Moreover, if \((\mathcal T_{\alpha,q})\) fails, then for the explicit packet sequence of Section 4,
\[
  g_N=\sum_{j=J_0}^N c_j e_j\in C_{c,L}^\infty,
  \qquad
  \sup_N\|g_N\|_{X_{\alpha,q}}<\infty,
\]
one has \(A(g_N)\to+\infty\), all other terms of \(Q(g_N)\) except \(A(g_N)\) are uniformly bounded, and therefore
\[
  Z(g_N)=Q(g_N)\longrightarrow+\infty,
  \qquad
  \sum_\rho|\widehat g_N(z_\rho)|\ge Z(g_N)\longrightarrow+\infty .
\tag{2.3}
\]

### Remark 2.2 (dual form of the threshold)

By Prior Lemma 1.1 applied with \(\beta=\alpha-2\) and \(r=q'\), the membership \(h_{\alpha-2}\in L^{2,q'}\) is equivalent to:
\[
  \begin{array}{ll}
    q=1\ (q'=\infty): & \alpha-2\ge0,\\[1mm]
    1<q<\infty\ \bigl(q'=\frac{q}{q-1}\bigr): & (\alpha-2)\dfrac{q}{2(q-1)}>1
      \ \Longleftrightarrow\ \alpha>4-\dfrac2q,\\[2mm]
    q=\infty\ (q'=1): & \dfrac{\alpha-2}{2}>1
      \ \Longleftrightarrow\ \alpha>4.
  \end{array}
\tag{2.4}
\]
Thus (0.3) is exactly the condition \(h_{\alpha-2}\in L^{2,q'}\). This is also precisely the archimedean-term threshold (4.3) of `smy578f5e/m5`, and is strictly higher than its point-evaluation threshold \(q=1:\alpha\ge0\), \(1<q<\infty:\alpha>2-2/q\), \(q=\infty:\alpha>2\).

---

## 3. Proof of sufficiency

### 3.1 A Lorentz multiplier lemma

**Lemma 3.1.** Let \(\alpha\in\mathbb R\), \(1\le q\le\infty\), and \(a\in C_c^\infty(\mathbb R)\). There is a finite constant \(M_{\alpha,q}(a)<\infty\) such that
\[
  \|a g\|_{X_{\alpha,q}}\le M_{\alpha,q}(a)\|g\|_{X_{\alpha,q}}
  \qquad(g\in X_{\alpha,q}).
\tag{3.1}
\]
In fact one may take \(M_{\alpha,q}(a)=C_q\,M_\alpha(a)\), where \(C_q<\infty\) depends only on \(q\) and
\[
  M_\alpha(a):=\frac1{2\pi}\int_{\mathbb R}|\widehat a(\eta)|R_\alpha(\eta)\,d\eta ,
  \qquad
  R_\alpha(\eta):=2^{\,1/4+|\alpha|/2}(1+\eta^2)^{1/4}\ell(\eta)^{|\alpha|/2}.
\tag{3.2}
\]

#### Proof

From `smy578f5e/m5` Lemma 2.5 there is the pointwise weight inequality
\[
  W_\alpha(u+\eta)\le R_\alpha(\eta)W_\alpha(u)
  \qquad(u,\eta\in\mathbb R).
\tag{3.3}
\]
(Indeed this follows from \(1+(u+\eta)^2\le2(1+u^2)(1+\eta^2)\) and \(\ell(a+b)\le2\ell(a)\ell(b)\) for \(a,b\ge0\).) Since \(\widehat{ag}=(2\pi)^{-1}\widehat a*\widehat g\), putting \(f:=W_\alpha\widehat g\) gives
\[
  W_\alpha(\xi)|\widehat{ag}(\xi)|
  \le \frac1{2\pi}\int_{\mathbb R}|\widehat a(\eta)|R_\alpha(\eta)\,W_\alpha(\xi-\eta)|\widehat g(\xi-\eta)|\,d\eta
  =\bigl(K*|f|\bigr)(\xi),
\tag{3.4}
\]
where \(K(\eta):=(2\pi)^{-1}|\widehat a(\eta)|R_\alpha(\eta)\in L^1(\mathbb R)\) because \(\widehat a\) is Schwartz and \(R_\alpha\) grows at most polynomially-logarithmically. The standard Lorentz convolution inequality for \(1\le q\le\infty\),
\[
  \|K*h\|_{L^{2,q}}^*\le C_q\|K\|_{L^1}\|h\|_{L^{2,q}}^*,
\tag{3.5}
\]
follows by real interpolation of the endpoint bounds \(\|K*h\|_1\le\|K\|_1\|h\|_1\) and \(\|K*h\|_\infty\le\|K\|_1\|h\|_\infty\) (or by the elementary convolution inequality in Lorentz spaces). Applying it to \(h=|f|\) in (3.4) yields
\[
  \|W_\alpha\widehat{ag}\|_{L^{2,q}}\le C_q\|K\|_1\|W_\alpha\widehat g\|_{L^{2,q}}
  =C_q M_\alpha(a)\sqrt{2\pi}\,\|g\|_{X_{\alpha,q}},
\]
and (3.1) follows after dividing by \(\sqrt{2\pi}\). \(\square\)

### 3.2 Analytic mean-value sampling

Let \(g\in C_c^\infty((-L,L))\) be real even, and let
\[
  G(z):=\widehat g(z)=\int_{-L}^L g(x)e^{-izx}\,dx,
\]
which is entire. Set \(r_0:=\frac1{10}\). Since \(|\operatorname{Im}z_\rho|<\frac12\), every closed disc
\[
  D_\rho:=\{w\in\mathbb C:|w-z_\rho|\le r_0\}
\]
is contained in the strip \(S:=\{w:|\operatorname{Im}w|\le\frac35\}\). By the mean-value property of the holomorphic function \(G\) on a disc,
\[
  G(z_\rho)=\frac1{\pi r_0^2}\int_{D_\rho}G(w)\,dA(w),
\]
so
\[
  |G(z_\rho)|\le \frac1{\pi r_0^2}\int_{D_\rho}|G(w)|\,dA(w).
\tag{3.6}
\]
Summing over all zeros counted with multiplicity and applying Tonelli's theorem to the nonnegative integrand (the final bound will show finiteness) gives
\[
  \sum_\rho|\widehat g(z_\rho)|
  \le \frac1{\pi r_0^2}\int_{|v|\le3/5}\int_{\mathbb R}
     N(u)\,|G(u+iv)|\,du\,dv,
\tag{3.7}
\]
where
\[
  N(u):=\#\{\rho:|\gamma_\rho-u|\le r_0\}.
\]
By (1.5), \(N(u)\le C_0\ell(u)\) with an absolute constant \(C_0=C_0(r_0)\).

For \(v\in[-3/5,3/5]\), define \(g_v(x):=e^{vx}g(x)\). Because \(\operatorname{supp}g\subset[-L,L]\), choose a fixed even real \(\chi_L\in C_c^\infty((-L-1,L+1))\) equal to \(1\) on \([-L,L]\); then
\[
  g_v=\chi_L(x)e^{vx}\,g=:a_v g,
  \qquad a_v\in C_c^\infty(\mathbb R).
\]
Since \(v\) runs over a compact interval, \(a_v\) lies in a fixed compact family of \(C_c^\infty(\mathbb R)\); by Lemma 3.1 the finite quantity
\[
  M_{\alpha,L}:=\sup_{|v|\le3/5}\sup_{\|h\|_{X_{\alpha,q}}=1}\|a_v h\|_{X_{\alpha,q}}
  \le \sup_{|v|\le3/5}M_{\alpha,q}(a_v)<\infty
\tag{3.8}
\]
is finite (it depends only on \(\alpha,L,q\), not on \(g\)). Thus
\[
  \|g_v\|_{X_{\alpha,q}}\le M_{\alpha,L}\|g\|_{X_{\alpha,q}}.
\tag{3.9}
\]
Moreover,
\[
  \widehat{g_v}(u)=\int_{\mathbb R}g(x)e^{vx}e^{-iux}\,dx=G(u+iv),
\tag{3.10}
\]
so, writing \(f_v:=W_\alpha\widehat{g_v}\),
\[
  |G(u+iv)|=\frac{|f_v(u)|}{W_\alpha(u)},
  \qquad
  \|f_v\|_{L^{2,q}}^*=\sqrt{2\pi}\,\|g_v\|_{X_{\alpha,q}}
  \le \sqrt{2\pi}\,M_{\alpha,L}\|g\|_{X_{\alpha,q}}.
\tag{3.11}
\]
Inserting (3.11) into (3.7), using \(N(u)\le C_0\ell(u)\), and applying Lorentz Hölder (1.2) in the \(u\)-variable gives, for each fixed \(|v|\le3/5\),
\[
\begin{aligned}
  \int_{\mathbb R}N(u)|G(u+iv)|\,du
  &\le C_0\int_{\mathbb R}|f_v(u)|\,\frac{\ell(u)}{W_\alpha(u)}\,du\\
  &\le C_0\,\|f_v\|_{L^{2,q}}^*\,\|h_{\alpha-2}\|_{L^{2,q'}}^*\\
  &\le C_0\sqrt{2\pi}\,M_{\alpha,L}\,\|h_{\alpha-2}\|_{L^{2,q'}}^*\,\|g\|_{X_{\alpha,q}}.
\end{aligned}
\tag{3.12}
\]
Integrating over \(v\in[-3/5,3/5]\) (length \(6/5\)) and using \(r_0=1/10\), we obtain
\[
  \sum_\rho|\widehat g(z_\rho)|
  \le C(\alpha,q,L)\,\|g\|_{X_{\alpha,q}},
\tag{3.13}
\]
with
\[
  C(\alpha,q,L)
  :=\frac{1}{\pi r_0^2}\cdot \frac65\cdot C_0\sqrt{2\pi}\,M_{\alpha,L}\,\|h_{\alpha-2}\|_{L^{2,q'}}^*
  =\frac{120}{\pi}\,C_0\sqrt{2\pi}\,M_{\alpha,L}\,\|h_{\alpha-2}\|_{L^{2,q'}}^* .
\tag{3.14}
\]
Here \(C_0=C_0(1/10)\), \(M_{\alpha,L}\) is defined in (3.8), and \(\|h_{\alpha-2}\|_{L^{2,q'}}^*\) is finite exactly under condition \((\mathcal T_{\alpha,q})\), by Prior Lemma 1.1 and (2.4). At the endpoint \(q=1,\alpha=2\) one has \(h_0\in L^{2,\infty}\), with \(\|h_0\|_{L^{2,\infty}}^*\le\sqrt2\) by (1.8), so (3.13)–(3.14) remain finite.

This proves \((\mathcal T_{\alpha,q})\Rightarrow(2.1)\). Since (2.1) trivially implies the boundedness (2.2), sufficiency of condition 3 for conditions 1 and 2 is proved. \(\square\)

**Remark 3.2 (why the mean-value estimate is linear).** The use of the holomorphic mean-value identity (3.6) rather than the subharmonic inequality for \(|G|^2\) is what makes the argument work in every Lorentz \(L^{2,q}\): it pairs \(|G|\) directly against the zero-counting weight and needs only the Lorentz dual membership of \(h_{\alpha-2}=\ell/W_\alpha\). The archived Hilbert proof (`smy55x32g/m2`, Lemma 2.6) used \(|G|^2\), which is natural only in \(L^2\) and gives the same frontier in the \(q=2\) slice.

---

## 4. Proof of necessity and the explicit failure packets

Assume now that \((\mathcal T_{\alpha,q})\) fails. We use the dyadic packets \(e_j(x)=\psi(2^jx)\cos(2^jx)\) of Prior Lemma 1.2 with a fixed even real \(\psi\in C_c^\infty((-L/2,L/2))\), \(\psi(0)=1\). Put \(\ell_j:=\log(e+j)\) and choose positive coefficients \(c_j\) according to the following table:
\[
\begin{array}{c|c|c}
  \text{failure region} & c_j & d_j=c_j\,j^{\alpha/2}\\ \hline
  q=1,\ \alpha<2 & j^{-2} & j^{\alpha/2-2}\\[1mm]
  1<q<\infty,\ \alpha<4-\dfrac2q & j^{-2} & j^{\alpha/2-2}\\[2mm]
  1<q<\infty,\ \alpha=4-\dfrac2q
    & j^{-2}\ell_j^{-\gamma},\ \gamma:=\dfrac12\bigl(1+\dfrac1q\bigr)
    & j^{-1/q}\ell_j^{-\gamma}\\[2mm]
  q=\infty,\ \alpha\le4 & j^{-2} & j^{\alpha/2-2}.
\end{array}
\tag{4.1}
\]
In the last row \(d_j=1\) when \(\alpha=4\), and \(d_j=j^{\alpha/2-2}\) with nonpositive exponent when \(\alpha<4\), so \(\sup_{j\ge1}d_j<\infty\). In the boundary row of \(1<q<\infty\), \(\gamma\in(\frac12,1)\) because \(q>1\); hence \(q\gamma=(q+1)/2>1\), and
\[
  \sum_{j\ge1} d_j^q=\sum_{j\ge1}\frac{1}{j\,\ell_j^{q\gamma}}<\infty,
  \qquad
  \sum_{j\ge1}j\,c_j=\sum_{j\ge1}\frac{1}{j\,\ell_j^{\gamma}}=\infty .
\tag{4.2}
\]
In the other three rows,
\[
  \sum_{j\ge1}d_j^q<\infty
  \quad\text{(or }\sup_jd_j<\infty\text{ for }q=\infty\text{),}
  \qquad
  \sum_{j\ge1}j\,c_j=\sum_{j\ge1}\frac1j=\infty,
  \qquad
  \sum_{j\ge1}c_j<\infty .
\tag{4.3}
\]
Indeed, for \(q<\infty\) in the first two rows, \(d_j^q=j^{q(\alpha/2-2)}\) is summable because \(\alpha/2-2<-1/q\) is exactly the corresponding strict failure inequality (for \(q=1\) this is \(\alpha<2\)); the boundary row is covered by (4.2); and the last row is immediate. In every row, after increasing the initial index if necessary, \(d_j>0\) is eventually nonincreasing with \(d_j\le4d_{j+1}\), \(d_j\ge a j^{-D}\) for suitable finite \(D\), and \(c_j\le C_0/j\). Therefore Prior Lemma 1.2 applies after discarding finitely many initial indices.

Let \(J_0\ge1\) be the index from Prior Lemma 1.2 (increased if necessary so that all the above eventual conditions hold), and define
\[
  g_N(x):=\sum_{j=J_0}^N c_j e_j(x),\qquad N\ge J_0.
\tag{4.4}
\]
Then \(g_N\in C_c^\infty((-L,L))\) is real even, and by (1.10) together with (4.2)–(4.3),
\[
  \sup_{N\ge J_0}\|g_N\|_{X_{\alpha,q}}<\infty.
\tag{4.5}
\]
Also, by (1.12),
\[
  A(g_N)\ge\frac{\log2}{2}\sum_{j=J_0}^N j\,c_j\longrightarrow+\infty
  \qquad(N\to\infty).
\tag{4.6}
\]

It remains to show that all the remaining terms of \(Q(g_N)\) in (1.4) stay uniformly bounded. This is where the specific canonical packets matter.

**(i) Boundary integral \(B(g_N):=2\int_{\mathbb R}\cosh(x/2)g_N(x)\,dx\).**
For \(j\ge1\), \(e_j\) is supported in \(|x|\le L/2^{j+1}\le L/4\). Changing variables \(y=2^jx\),
\[
  \int_{\mathbb R}\cosh(x/2)|e_j(x)|\,dx
  \le \frac{\cosh(L/4)}{2^j}\int_{\mathbb R}|\psi(y)|\,dy
  =2^{-j}\cosh(L/4)\|\psi\|_{L^1}.
\]
Hence, using \(c_j\le C_0/j\),
\[
  |B(g_N)|
  \le 2\cosh(L/4)\|\psi\|_{L^1}\sum_{j=J_0}^{N}c_j2^{-j}
  \le C_B<\infty .
\tag{4.7}
\]

**(ii) Boundary point value \(g_N(0)\).**
Since \(\psi(0)=1\) and \(\cos0=1\), we have \(e_j(0)=1\), so
\[
  g_N(0)=\sum_{j=J_0}^N c_j,
  \qquad
  |g_N(0)\log\pi|\le\log\pi\sum_{j=J_0}^\infty c_j\le C_0'<\infty,
\tag{4.8}
\]
because \(\sum c_j<\infty\) in every row of (4.1).

**(iii) Prime sum.**
Let
\[
  P(g_N):=2\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}g_N(\log n).
\]
Since \(\operatorname{supp}g_N\subset[-L/4,L/4]\), only finitely many \(n\) satisfy \(\log n\le L/4\). Fix such an \(n\ge2\), and put \(x_n:=\log n>0\). Because \(\operatorname{supp}\psi\subset(-L/2,L/2)\), we have
\[
  e_j(x_n)=\psi(2^jx_n)\cos(2^jx_n)=0
  \quad\text{whenever}\quad 2^jx_n\ge L/2.
\]
Thus for each fixed \(n\) only finitely many \(j\)'s contribute, and
\[
  |g_N(x_n)|\le \|\psi\|_\infty\sum_{j=J_0}^{\lfloor\log_2(L/(2x_n))\rfloor}c_j
  \le C_n<\infty
\]
uniformly in \(N\). Consequently, summing over the finitely many \(n\) with \(\log n\le L/4\),
\[
  |P(g_N)|\le C_P<\infty
\tag{4.9}
\]
uniformly in \(N\).

Combining (4.6)–(4.9) with the classical explicit identity (1.3)–(1.4),
\[
  Z(g_N)=Q(g_N)
  =B(g_N)-g_N(0)\log\pi+A(g_N)-P(g_N)
  \ge A(g_N)-C_{B,\pi,P}
  \longrightarrow+\infty .
\tag{4.10}
\]
In particular,
\[
  \sum_\rho|\widehat g_N(z_\rho)|\ge Z(g_N)\longrightarrow+\infty,
\tag{4.11}
\]
while \(\sup_N\|g_N\|_{X_{\alpha,q}}<\infty\) by (4.5). Thus neither the absolute zero-sampling inequality (2.1) nor boundedness (2.2) of \(Z\) can hold when \((\mathcal T_{\alpha,q})\) fails.

This completes the proof of Theorem 2.1. \(\square\)

---

## 5. Endpoint discussion and corollaries

### Corollary 5.1 (the five regimes)

For fixed \(L>0\):

1. **\(q=1\).** Absolute zero sampling and boundedness of \(Z\) hold on \(C_{c,L}^\infty\) exactly for \(\alpha\ge2\). At the endpoint \(\alpha=2\) the bound is finite and uses only \(h_0=(1+\xi^2)^{-1/4}\in L^{2,\infty}\); the explicit packet sequence diverges for every \(\alpha<2\). This improves the inclusion-based sufficient region \(\alpha>3\) recorded in `smy578f5e/m5`.
2. **\(1<q<\infty\).** The exact region is \(\alpha>4-2/q\). At the boundary \(\alpha=4-2/q\) the log-modified coefficients \(c_j=j^{-2}\log(e+j)^{-\gamma}\) with \(\gamma=\frac12(1+1/q)\in(\frac12,1)\) give bounded \(X_{\alpha,q}\)-norm and \(A(g_N)\to\infty\), so the boundary is excluded.
3. **\(q=2\).** The exact region is \(\alpha>3\), recovering the sharp Hilbert-scale threshold of `smy55x32g/m2` and `smy578f5e/m5`.
4. **\(q=\infty\).** The exact region is \(\alpha>4\). At \(\alpha=4\) the coefficients \(c_j=j^{-2}\) give \(d_j=1\), hence bounded weak-\(L^2\) norm, while \(\sum j c_j=\sum j^{-1}\) diverges and \(A(g_N)\to\infty\).
5. **Monotonicity/epilogue.** For \(1<q<\infty\) the boundary curve \(\alpha=4-2/q\) increases from \(2\) to \(4\) as \(q\) increases; the endpoint \(\alpha=2\) is included only at \(q=1\). Equivalently, the frontier is \(h_{\alpha-2}\in L^{2,q'}\), identical to the archimedean frontier (4.3) of `smy578f5e/m5`, and strictly above the point-evaluation frontier.

### Corollary 5.2 (failure of the zero-sum functional on the archived Hilbert endpoint spaces)

In particular, on \(H^{1/2,1}=X_{0,1}\) and \(B_{2,1}^{1/2}\) the zero-sum functional is unbounded (already proved for these two spaces in `smy578f5e/m5` Theorem 5.1(c)); for \(X_{\alpha,q}\) with \(q\ne2\), Theorem 2.1 gives the complete two-parameter extension, including the weak-\(L^2\) range \(q=\infty\) where \(\alpha\le4\) fails.

---

## 6. Deterministic verification

The script `verify.py` (saved output `verify_output.txt`) checks, without using any numerical value as a proof:

1. the threshold formula \(\alpha_{\mathrm{crit}}(q)=4-2/q\) for \(1<q<\infty\), and its endpoint values \(\alpha_{\mathrm{crit}}(1)=2\), \(\alpha_{\mathrm{crit}}(\infty)=4\);
2. the Lorentz membership criterion (Prior Lemma 1.1) for \(h_{\alpha-2}\) at sample points on both sides of \((\mathcal T_{\alpha,q})\), including the logarithmic boundary divergence, the \(q=1\) weak-\(L^2\) endpoint, and the \(q=\infty\) endpoint \(\alpha=4\);
3. the coefficient summability/divergence table (4.1)–(4.3) for every failure row and boundary row, including \(\sum d_j^q<\infty\) versus \(\sum j c_j=\infty\) and \(\sum c_j<\infty\);
4. the explicit dyadic bump packet: \(\psi(0)=1\), \(\int\Phi=2\pi\), \(A(e_j)>0\) and \(A(e_j)/(j\log2)\to1\), and the uniform bounds for the boundary integral \(B(g_N)\), the value \(g_N(0)\), and the vanishing of the prime terms for \(L=1\);
5. the geometric constants of the mean-value step: \(r_0=1/10\), disk radius containment \(1/2+r_0=3/5\), and the explicit Lorentz-tail integrals.

All numerical checks are corroborative only; every assertion of Theorem 2.1 is proved analytically in Sections 3–4.

---

## 7. Scope, limitations, and relation to archived work

1. **RH.** Nothing here proves or assumes RH. The classical Riemann–Weil identity is used only as an unconditional identity for compactly supported smooth even tests, exactly as in archived Part V and in `smy55x32g/m2`, `smy578f5e/m5`.
2. **What is settled.** The open point of `smy578f5e/m5` (Limitations item 3: "We do not determine the exact threshold for zero sampling in the two-parameter Lorentz family \(X_{\alpha,q}\) when \(q\ne2\)") is settled completely: condition (0.3) is necessary and sufficient for both the absolute zero-sampling inequality and boundedness of the zero-sum functional on \(C_{c,L}^\infty\).
3. **What is not claimed.** We do not classify Lorentz–Besov mixed spaces, weights other than \(W_\alpha=(1+\xi^2)^{1/4}\ell^{\alpha/2}\), or non-compactly supported tests. We do not optimize the constants \(C_0\) in the Riemann–von Mangoldt count or \(M_{\alpha,L}\) in the multiplier bound. In the failure region we exhibit a bounded sequence of smooth compactly supported packets with divergent zero sum; we do not produce a single element of the completed space \(X_{\alpha,q}\) with a divergent zero sum (at \(q=2,\alpha=3\), `smy578f5e/m5` obtained such a single element by the uniform boundedness principle from the packet divergence; that argument is not needed here).
4. **Relation to archived work.** Prior accepted material is used only through the classical explicit formula, the Riemann–von Mangoldt zero count, Prior Lemma 1.1 (Lorentz membership) and Prior Lemma 1.2 (dyadic packets) of `smy578f5e/m5`, and the known \(q=2\) threshold of `smy55x32g/m2`/`smy578f5e/m5` for comparison. The new contributions are: the general-\(q\) Lorentz multiplier lemma, the linear analytic mean-value sampling estimate, the exact all-\(q\) threshold and its necessity including the uniform control of all non-archimedean explicit-formula terms, and the endpoint statements \(q=1,\alpha=2\) and \(q=\infty,\alpha=4\).
5. **Literature priority.** No claim of priority is made.

---

## 8. References

See `sources.md` for the explicit separation of classical external tools, prior accepted project material, and new results proved in this report.
