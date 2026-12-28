# Critical Lorentz–Besov endpoint classification and the sharp zero-sum functional at the logarithmic order \(\alpha=3\) in the Riemann–Weil explicit formula

**Status and scope.** This report proves one narrow, self-contained endpoint theorem for the separated Riemann–Weil explicit formula at Sobolev order \(s=1/2\), together with its consequence for the zero-sum functional at the critical logarithmic Hilbert exponent \(\alpha=3\). The Riemann Hypothesis is neither proved nor assumed; the classical Riemann–Weil identity is used as an unconditional identity for compactly supported smooth even test functions. No literature-priority claim is made. Classical inputs, prior accepted results of the follow-up swarm `smy55x32g` (report `m2`), and new results are separated explicitly in `sources.md`.

---

## 0. Summary

The archived Part V and the accepted follow-up report `smy55x32g/m2` established the exact logarithmic Hilbert-scale threshold \(\alpha>3\) for the Riemann–Weil identity on compactly supported real even tests in
\[
  \|g\|_{X_\alpha}^2=\frac1{2\pi}\int_{\mathbb R}
  (1+\xi^2)^{1/2}\bigl(\log(e+|\xi|)\bigr)^\alpha |\widehat g(\xi)|^2\,d\xi .
\]
Report `m2` left open the Lorentz–Sobolev and Besov refinements and the sharp status of the zero-sum functional at \(\alpha=3\).

We settle three adjacent questions in one theorem package.

1. **Full Lorentz–logarithmic endpoint classification.** For \(\alpha\in\mathbb R\), \(1\le q\le\infty\), let
   \[
     W_\alpha(\xi):=(1+\xi^2)^{1/4}\bigl(\log(e+|\xi|)\bigr)^{\alpha/2},
     \qquad
     X_{\alpha,q}:=\{g: W_\alpha\widehat g\in L^{2,q}(\mathbb R)\}.
   \]
   We determine exactly when point evaluations and the archimedean functional of the explicit formula are bounded on \(X_{\alpha,q}\) (Theorem 4.1).
   For the pure critical order \(\alpha=0\) this reads:
   \[
     \begin{array}{ll}
       \text{point evaluation }g\mapsto g(x_0)
         &\text{bounded on }H^{1/2,1},\ \text{unbounded on }H^{1/2,q}\ (q>1),\\[1mm]
       \text{archimedean functional }A
         &\text{unbounded on }H^{1/2,q}\ \text{for every }q\in[1,\infty].
     \end{array}
   \]
   Thus the exact atomic endpoint \(H^{1/2,1}\) repairs all point evaluations but still fails to control the archimedean term. The smallest logarithmic Lorentz space controlling both is \(X_{2,1}=H^{1/2,1}(\log H)\), with explicit thresholds \(q=1,\alpha\ge2\); \(1<q<\infty,\alpha>4-2/q\); \(q=\infty,\alpha>4\).

2. **Besov endpoint classification.** With a standard inhomogeneous dyadic Besov norm,
   \[
     \begin{array}{ll}
       g\mapsto g(x_0)&\text{bounded on }B^{1/2}_{2,1},\ \text{unbounded on }B^{1/2}_{2,q}\ (q>1),\\[1mm]
       A&\text{unbounded on }B^{1/2}_{2,q}\ \text{for every }q\in[1,\infty].
     \end{array}
   \]
   Consequently the separated Riemann–Weil identity has no continuous extension to any pure Lorentz–Sobolev \(H^{1/2,q}\) or pure Besov \(B^{1/2}_{2,q}\) endpoint; in particular not to \(H^{1/2,1}\) or \(B^{1/2}_{2,1}\). A logarithmic weight is indispensable.

3. **Sharp zero-sum functional at \(\alpha=3\).** On the Hilbert scale \(X_\alpha=X_{\alpha,2}\), the zero-sum functional
   \(Z(g)=\sum_\rho\widehat g(z_\rho)\), initially defined on real even \(C_c^\infty\) test functions, is bounded on compactly supported \(X_\alpha\) for \(\alpha>3\) (prior `m2`) and is unbounded for \(1<\alpha\le3\); in particular the threshold \(3\) is exact. At \(\alpha=3\) there exists a single real even \(g\in X_3\) supported in \([-L,L]\) whose symmetric zero partial sums are unbounded, hence \(\sum_\rho|\widehat g(z_\rho)|=\infty\). The zero-sum functional is also unbounded already on \(H^{1/2,1}\) and \(B^{1/2}_{2,1}\).

The proofs are elementary Fourier and Lorentz-space estimates plus a new dyadic packet lemma (Lemma 3.1) that gives explicit compactly supported smooth counterexample packets simultaneously for all Lorentz–log and Besov families. No unproved weighted Sobolev theorem is used.

---

## 1. Notation and classical inputs

### 1.1 Fourier conventions and zeta zeros

Let
\[
 \widehat g(\xi)=\int_{\mathbb R}g(x)e^{-ix\xi}\,dx,
 \qquad
 g(x)=\frac1{2\pi}\int_{\mathbb R}\widehat g(\xi)e^{ix\xi}\,d\xi .
\]
Put
\[
 \ell(\xi):=\log(e+|\xi|)\quad(\ge1),\qquad
 W_\alpha(\xi):=(1+\xi^2)^{1/4}\ell(\xi)^{\alpha/2}.
\]
Nontrivial zeros of \(\zeta\) are written \(\rho=\beta+i\gamma\) and
\[
 z_\rho:=\frac{\rho-\frac12}{i}=\gamma+i\Bigl(\frac12-\beta\Bigr),
 \qquad |\operatorname{Im}z_\rho|<\frac12 .
\]
They are counted with multiplicity and the multiset is invariant under conjugation and sign.

### 1.2 Lorentz spaces

For a measurable function \(f\) on \(\mathbb R\), let
\[
 \mu_f(t):=|\{\xi:|f(\xi)|>t\}|,\qquad
 f^*(s):=\inf\{t\ge0:\mu_f(t)\le s\}\quad(s>0),
\]
and, for \(1\le q<\infty\),
\[
 \|f\|_{L^{2,q}}^*:=
 \left(\int_0^\infty \bigl[s^{1/2}f^*(s)\bigr]^q\,\frac{ds}{s}\right)^{1/q},
 \qquad
 \|f\|_{L^{2,\infty}}^*:=\sup_{s>0}s^{1/2}f^*(s).
\]
This is the standard Lorentz quasi-norm (a norm for \(1<q<\infty\) and for \(q=1\)); at \(q=2\),
\(\|f\|_{L^{2,2}}^*=\|f\|_{L^2}\). We use the same symbol \(L^{2,q}\) for the space. We use the classical rearrangement inequality
\[
 \int_{\mathbb R}|f(\xi)g(\xi)|\,d\xi\le\int_0^\infty f^*(s)g^*(s)\,ds
\]
and Hölder's inequality in the measure \(ds/s\):
\[
 \int_{\mathbb R}|fg|\,d\xi
 \le \|f\|_{L^{2,q}}^*\,\|g\|_{L^{2,q'}}^* ,
 \qquad \frac1q+\frac1{q'}=1,
\]
with \(q'=\infty\) for \(q=1\) and \(q'=1\) for \(q=\infty\). Also \(L^{2,1}\subset L^{2,q}\subset L^{2,\infty}\) for \(q\ge1\).

For \(\alpha\in\mathbb R\), \(1\le q\le\infty\), define
\[
 \|g\|_{X_{\alpha,q}}:=\frac1{\sqrt{2\pi}}\|W_\alpha\widehat g\|_{L^{2,q}}^* .
\]
At \(q=2\), this is exactly the Hilbert norm \(X_\alpha\) of report `m2`. For \(q=1\) and \(\alpha=0\) we write \(H^{1/2,1}=X_{0,1}\); for general \(q\), \(H^{1/2,q}=X_{0,q}\).

### 1.3 Besov spaces

Fix once and for all an even function \(\chi\in C_c^\infty((-2,2))\) with \(0\le\chi\le1\) and \(\chi=1\) on \([-1,1]\). Put
\[
 \chi_0:=\chi,\qquad
 \chi_j(\xi):=\chi(2^{-j}\xi)-\chi(2^{-(j-1)}\xi)\quad(j\ge1).
\]
Then \(\sum_{j\ge0}\chi_j(\xi)=1\) for \(\xi\ne0\), \(\operatorname{supp}\chi_0\subset[-2,2]\), and \(\operatorname{supp}\chi_j\subset\{2^{j-1}\le|\xi|\le2^{j+1}\}\) for \(j\ge1\). Define, for \(1\le q\le\infty\),
\[
 \|g\|_{B^{1/2}_{2,q}}
 :=
 \left(\|\chi_0\widehat g\|_2^q+\sum_{j\ge1}
 \bigl(2^{j/2}\|\chi_j\widehat g\|_2\bigr)^q\right)^{1/q}
 \quad(q<\infty),
\]
and by the supremum over \(j\ge0\) (with weight \(1\) at \(j=0\)) for \(q=\infty\). This is a standard inhomogeneous Besov norm; all constants below depend only on the fixed \(\chi\).

### 1.4 The classical Riemann–Weil identity

For every real even \(g\in C_c^\infty(\mathbb R)\), the zero sum over nontrivial zeros is absolutely convergent and
\[
 \sum_\rho\widehat g(z_\rho)
 = 2\int_{\mathbb R}\cosh\!\Bigl(\frac{x}{2}\Bigr)g(x)\,dx
 -g(0)\log\pi
 +\frac1{2\pi}\int_{\mathbb R}\widehat g(t)\,\phi(t)\,dt
 -2\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}g(\log n),
 \tag{1.1}
\]
where
\[
 \phi(t):=\operatorname{Re}\psi\!\Bigl(\frac14+\frac{it}{2}\Bigr),
\]
\(\psi=\Gamma'/\Gamma\), and \(\Lambda\) is the von Mangoldt function. This is (1.3) of `m2` and the \(g\)-variable classical explicit formula of Part V. We write
\[
 A(g):=\frac1{2\pi}\int_{\mathbb R}\widehat g(t)\phi(t)\,dt,
 \qquad
 Z(g):=\sum_\rho\widehat g(z_\rho).
\]
Prior report `m2` also uses the classical bound (its Lemma 2.1)
\[
 \frac12\ell(t)\le\phi(t)\le2\ell(t)\qquad(|t|\ge8),
 \tag{1.2}
\]
proved there from Binet's formula; we only use it in the already established form (and quote it as prior material).

### 1.5 Prior results from `smy55x32g/m2` that are quoted, not reproved

We use exactly the following accepted conclusions of `m2`:

* **(P1)** For \(\alpha>3\) and every \(L>0\), there is \(C_{\mathrm{zs}}(\alpha,L)<\infty\) such that
  \(\sum_\rho|\widehat g(z_\rho)|\le C_{\mathrm{zs}}(\alpha,L)\|g\|_{X_\alpha}\)
  for every real even \(g\in X_\alpha\) with \(\operatorname{supp}g\subset[-L,L]\), and the identity (1.1) extends continuously and absolutely to this space.
* **(P2)** For every \(\alpha\le3\) and every \(L>0\), there exists a sequence of real even \(g_N\in C_c^\infty((-L,L))\) with
  \(\sup_N\|g_N\|_{X_\alpha}<\infty\) and \(A(g_N)\to+\infty\).
* **(P3)** For \(\alpha>1\) and every \(x_0\in\mathbb R\), \(|g(x_0)|\le C_{\mathrm{pt}}(\alpha)\|g\|_{X_\alpha}\) with
  \(C_{\mathrm{pt}}(\alpha)^2=(2\pi)^{-1}\int_{\mathbb R}(1+\xi^2)^{-1/2}\ell(\xi)^{-\alpha}\,d\xi<\infty\).

No other result from `m2` or from the archive is used as an input.

---

## 2. Membership of the representing kernels in Lorentz spaces

### Lemma 2.1 (power–logarithmic Lorentz membership)

Let \(\beta\in\mathbb R\), \(1\le r\le\infty\), and
\[
 h_\beta(\xi):=(1+\xi^2)^{-1/4}\ell(\xi)^{-\beta/2}.
\]
Then \(h_\beta\in L^{2,r}(\mathbb R)\) if and only if
\[
 \begin{cases}
 \beta\ge0,& r=\infty,\\[1mm]
 \beta r/2>1,& 1\le r<\infty.
 \end{cases}
 \tag{2.1}
\]
In particular:
* \(r=\infty\): \(h_\beta\in L^{2,\infty}\iff \beta\ge0\);
* \(r=1\): \(h_\beta\in L^{2,1}\iff \beta>2\);
* \(r\) finite: at \(\beta=2/r\) the norm diverges logarithmically.

#### Proof

For \(|\xi|\) large, \(h_\beta(\xi)\) is positive, even and comparable to
\( |\xi|^{-1/2}(\log|\xi|)^{-\beta/2}\). It is decreasing for large \(|\xi|\). Let \(s\mapsto H(s):=s^{-1/2}(\log s)^{-\beta/2}\) for \(s\ge e\). Solving \(H(s)=t\) for small \(t>0\) gives
\[
 s=2^{-\beta}t^{-2}\bigl(\log(1/t)\bigr)^{-\beta}(1+o(1))
\]
(this follows by taking logarithms: \(\log s=2\log(1/t)+O(\log\log(1/t))\)).
Since \(\mu_{h_\beta}(t)\) is comparable to \(2s\) for small \(t\), we get
\[
 h_\beta^*(u)=C_\beta(1+o(1))\,u^{-1/2}\bigl(\log(1/u)\bigr)^{-\beta/2}
 \qquad(u\downarrow0),
\]
with a constant \(C_\beta\in(0,\infty)\) (depending only on the fixed normalization and \(\beta\)). Therefore
\[
 \|h_\beta\|_{L^{2,r}}^{*\,r}
 =\int_0^{u_0}\bigl(u^{1/2}h_\beta^*(u)\bigr)^r\frac{du}{u}
 \asymp\int_{U_0}^{\infty}w^{-\beta r/2}\,dw
 \qquad(w=\log(1/u)).
\]
For \(1\le r<\infty\) this integral converges iff \(\beta r/2>1\); at \(\beta r/2=1\) it diverges like \(\log U\). For \(r=\infty\),
\[
 \|h_\beta\|_{L^{2,\infty}}^*=\sup_{0<u\le u_0}u^{1/2}h_\beta^*(u)
 \asymp\sup_{w\ge U_0}w^{-\beta/2},
\]
which is finite iff \(\beta\ge0\). The region \(|\xi|\le e\) is bounded and irrelevant. \(\square\)

### Corollary 2.2 (representers of point evaluations and of the archimedean term)

Let \(x_0\in\mathbb R\), \(q\in[1,\infty]\), \(q'=q/(q-1)\).

(a) The modulus of the Fourier-side representer of formal point evaluation at \(x_0\) is
\[
 h_{x_0,\alpha}:= \frac{e^{ix_0\xi}}{W_\alpha(\xi)}=e^{ix_0\xi}h_\alpha(\xi),
 \qquad |h_{x_0,\alpha}|=h_\alpha(\xi).
\]
Hence \(h_{x_0,\alpha}\in L^{2,q'}\) iff the condition (2.1) holds with \(\beta=\alpha,r=q'\), i.e. iff
\[
 \begin{array}{ll}
 q=1\ (\text{so }q'=\infty):&\alpha\ge0,\\
 1<q<\infty:&\alpha>2-2/q,\\
 q=\infty\ (\text{so }q'=1):&\alpha>2.
 \end{array}
 \tag{2.2}
\]
When it holds,
\[
 |g(x_0)|\le \frac{\|h_{x_0,\alpha}\|_{L^{2,q'}}^*}{\sqrt{2\pi}}\,\|g\|_{X_{\alpha,q}}
 \qquad(g\in X_{\alpha,q}\cap C_c).
 \tag{2.3}
\]
For \(\alpha=0,q=1\), \(h_0(\xi)=(1+\xi^2)^{-1/4}\), and direct computation gives
\[
 \mu_{h_0}(t)\le 2t^{-2}\quad(0<t<1),\qquad
 \|h_0\|_{L^{2,\infty}}^*\le\sqrt2 .
 \tag{2.4}
\]
Consequently
\[
 |g(x_0)|\le \frac1{\sqrt\pi}\,\|g\|_{H^{1/2,1}}.
 \tag{2.5}
\]

(b) The modulus of the Fourier-side representer of the archimedean functional is
\[
 h_\alpha^{\mathrm{arch}}(\xi):=\frac{\phi(\xi)}{W_\alpha(\xi)}.
\]
By (1.2), for \(|\xi|\ge8\), \(c_1|\xi|^{-1/2}\ell(\xi)^{1-\alpha/2}\le |h_\alpha^{\mathrm{arch}}(\xi)|\le c_2|\xi|^{-1/2}\ell(\xi)^{1-\alpha/2}\); near \(0\) it is bounded. Thus \(|h_\alpha^{\mathrm{arch}}|\) is comparable to \(h_{\alpha-2}(\xi)\) on all of \(\mathbb R\). Hence \(h_\alpha^{\mathrm{arch}}\in L^{2,q'}\) iff (2.1) holds with \(\beta=\alpha-2,r=q'\), i.e. iff
\[
 \begin{array}{ll}
 q=1: &\alpha\ge2,\\
 1<q<\infty: &\alpha>4-2/q,\\
 q=\infty: &\alpha>4.
 \end{array}
 \tag{2.6}
\]
When it holds,
\[
 |A(g)|\le \frac{\|h_\alpha^{\mathrm{arch}}\|_{L^{2,q'}}^*}{\sqrt{2\pi}}\,\|g\|_{X_{\alpha,q}}
 \qquad(g\in X_{\alpha,q}\cap C_c).
 \tag{2.7}
\]

#### Proof

The definitions of \(h_{x_0,\alpha}\) and \(h_\alpha^{\mathrm{arch}}\) are immediate. For (2.3), write
\[
 g(x_0)=\frac1{2\pi}\int_{\mathbb R}\widehat g(\xi)e^{ix_0\xi}\,d\xi
 =\frac1{2\pi}\int_{\mathbb R}\bigl(W_\alpha\widehat g\bigr)(\xi)\,
 \frac{e^{ix_0\xi}}{W_\alpha(\xi)}\,d\xi
\]
and apply Lorentz Hölder. Since \(\widehat g\) has the required decay for \(g\in C_c^\infty\) (and the case \(g\in X_{\alpha,q}\) is obtained by density when the functional is bounded, or directly by the same pairing when \(h\in L^{2,q'}\)), we get (2.3). For (2.4), if \(0<t<1\),
\[
 (1+\xi^2)^{-1/4}>t\iff 1+\xi^2<t^{-4}\iff|\xi|<\sqrt{t^{-4}-1}\le t^{-2}.
\]
Thus \(\mu_{h_0}(t)\le2t^{-2}\), so \(t\mu_{h_0}(t)^{1/2}\le\sqrt2\); since \(\|g\|_{X_{0,1}}=(2\pi)^{-1/2}\|W_0\widehat g\|_{L^{2,1}}\), (2.5) follows from (2.3) with \(\|h_0\|_{L^{2,\infty}}^*\le\sqrt2\): \(\sqrt2/\sqrt{2\pi}=1/\sqrt\pi\). The archimedean comparability follows from (1.2) and boundedness of \(\phi\) near \(0\); the Lorentz criterion is Lemma 2.1 with \(\beta=\alpha-2\). \(\square\)

**Remark 2.3.** The conditions (2.2) and (2.6) are only used below for sufficiency (boundedness). Their necessity, including all endpoint equalities, is proved below directly by explicit compactly supported smooth packet counterexamples. Thus no duality-form converse for Lorentz spaces is required.

---

## 3. A dyadic packet lemma

Fix \(L>0\) and choose an even real \(\psi\in C_c^\infty((-L/2,L/2))\) with \(\psi(0)=1\). Put
\[
 e_j(x):=\psi(2^jx)\cos(2^jx),\qquad j\ge1,
 \tag{3.1}
\]
and
\[
 \Phi(s):=\frac12\bigl(\widehat\psi(s-1)+\widehat\psi(s+1)\bigr).
 \tag{3.2}
\]
Then \(\Phi\) is even, real and Schwartz, \(\int_{\mathbb R}\Phi(s)\,ds=2\pi\,\psi(0)=2\pi\), and
\[
 \widehat e_j(\xi)=2^{-j}\Phi(\xi/2^j),\qquad e_j(0)=1,
 \qquad \operatorname{supp}e_j\subset[-L/2,L/2]\subset[-L,L].
 \tag{3.3}
\]

### Lemma 3.1 (dyadic packet estimates)

Let \(\alpha\in\mathbb R\), \(1\le q\le\infty\). Let \(c_j\ge0\) for \(1\le j\le N\), put \(d_j:=c_j j^{\alpha/2}\), and suppose for \(j\) in the considered range (after an inessential finite initial segment if needed) that
\[
 d_{j+1}\le d_j\le 4d_{j+1},\qquad d_j\ge a\,j^{-D},
 \qquad c_j\le C_0/j
 \tag{3.4}
\]
for some constants \(a>0,D\ge0,C_0<\infty\). Then there exist finite constants \(C_{\mathrm L}=C_{\mathrm L}(\psi,\alpha,q,C_0,a,D)\) and \(C_{\mathrm B}=C_{\mathrm B}(\psi,\chi,q)\) such that, for every \(N\),
\[
 \Bigl\|\sum_{j=1}^N c_j e_j\Bigr\|_{X_{\alpha,q}}
 \le C_{\mathrm L}\Bigl(1+\Bigl(\sum_{j=1}^N d_j^q\Bigr)^{1/q}\Bigr)
 \tag{3.5}
\]
(with the \(\ell^\infty\) supremum in place of the sum when \(q=\infty\)), and
\[
 \Bigl\|\sum_{j=1}^N c_j e_j\Bigr\|_{B^{1/2}_{2,q}}
 \le C_{\mathrm B}\Bigl(1+\Bigl(\sum_{j=1}^N c_j^q\Bigr)^{1/q}\Bigr)
 \tag{3.6}
\]
(again with the supremum for \(q=\infty\)). Moreover,
\[
 \sum_{j=1}^N c_j e_j(0)=\sum_{j=1}^N c_j,
 \tag{3.7}
\]
and there is \(J_0=J_0(\psi)\ge1\) such that, for all \(j\ge J_0\),
\[
 \frac{\log2}{2}\,j\le A(e_j)\le 2\log2\,j,
 \qquad\text{in particular }A(e_j)>0.
 \tag{3.8}
\]
Consequently, for \(N\ge J_0\),
\[
 A\Bigl(\sum_{j=J_0}^N c_j e_j\Bigr)
 =\sum_{j=J_0}^N c_jA(e_j)
 \ge \frac{\log2}{2}\sum_{j=J_0}^N j\,c_j.
 \tag{3.9}
\]

#### Proof

**(i) Fourier formula and the archimedean asymptotics.** Formula (3.3) follows from the substitution \(y=2^jx\) and \(\cos y=(e^{iy}+e^{-iy})/2\). For (3.8), using (3.3),
\[
 A(e_j)=\frac1{2\pi}\int_{\mathbb R}2^{-j}\Phi(t/2^j)\phi(t)\,dt
 =\frac1{2\pi}\int_{\mathbb R}\Phi(s)\phi(2^js)\,ds.
 \tag{3.10}
\]
For fixed \(s\ne0\), Binet's formula gives
\[
 \phi(2^js)=\log|2^js|-\log2+O(2^{-j}|s|^{-1}),
\]
hence \(\phi(2^js)/(j\log2)\to1\). By (1.2), for all \(j\ge1\) and \(s\ne0\),
\[
 \frac{|\phi(2^js)|}{j\log2}\le
 C\bigl(1+\log(e+|s|)\bigr),
\]
while the right side times \(|\Phi(s)|\) is integrable. Dominated convergence in (3.10) gives
\[
 \lim_{j\to\infty}\frac{A(e_j)}{j\log2}
 =\frac1{2\pi}\int_{\mathbb R}\Phi(s)\,ds=1.
\]
Since \(A(e_j)/(j\log2)>0\) for large \(j\), (3.8) follows for some \(J_0\), and (3.9) is immediate from (3.7).

**(ii) Besov estimate (3.6).** Put \(b_r:=(\int_{\mathbb R}\chi_r(s)^2\Phi(s)^2\,ds)^{1/2}\) for \(r\in\mathbb Z\), where \(\chi_r(s)=\chi(2^{-r}s)-\chi(2^{-(r-1)}s)\). Because \(\Phi\) is Schwartz and \(\chi_r\) is supported in \(\{2^{r-1}\le|s|\le2^{r+1}\}\), the sequence \(\beta_r:=2^{r/2}b_r\) satisfies \(\sum_{r\in\mathbb Z}\beta_r<\infty\) (for \(r\to+\infty\) it is bounded by Schwartz decay of \(\Phi\); for \(r\to-\infty\), \(b_r\lesssim2^{r/2}\), so \(\beta_r\lesssim2^r\)). From
\(\widehat e_j(\xi)=2^{-j}\Phi(\xi/2^j)\) and the scaling \(\xi=2^js\), for every \(j\ge1\) and \(k\ge1\),
\[
 \|\chi_k\widehat e_j\|_2
 =2^{-j/2}\Bigl(\int_{\mathbb R}\chi_k(2^js)^2\Phi(s)^2\,ds\Bigr)^{1/2}
 =2^{-j/2}b_{k-j}.
\]
Therefore
\[
 2^{k/2}\|\chi_k\widehat e_j\|_2=2^{(k-j)/2}b_{k-j}=\beta_{k-j}.
\]
This gives, with \(\widehat g_N=\sum_{j\le N}c_j\widehat e_j\),
\[
 \sum_{k\ge1}2^{k/2}\|\chi_k\widehat g_N\|_2
 \le\sum_{j=1}^N c_j\sum_{k\ge1}\beta_{k-j}
 \le\Bigl(\sum_{r\in\mathbb Z}\beta_r\Bigr)\sum_{j=1}^N c_j,
\]
which is too weak for general \(q\) if summed in \(\ell^1\); instead apply Minkowski's inequality in \(\ell^q\):
\[
 \Bigl(\sum_{k\ge1}\bigl(2^{k/2}\|\chi_k\widehat g_N\|_2\bigr)^q\Bigr)^{1/q}
 \le\Bigl(\sum_{k\ge1}\Bigl(\sum_{j=1}^N c_j\beta_{k-j}\Bigr)^q\Bigr)^{1/q}
 \le\Bigl(\sum_{r\in\mathbb Z}\beta_r\Bigr)\Bigl(\sum_{j=1}^N c_j^q\Bigr)^{1/q},
 \]
by Young's convolution inequality for \(\ell^q\) (\(\ell^1*\ell^q\subset\ell^q\)). The \(k=0\) term satisfies
\[
 \|\chi_0\widehat g_N\|_2
 \le\sum_{j=1}^N c_j2^{-j/2}b_{-j}
 \le C\sum_{j=1}^N c_j2^{-j}\le C C_0,
\]
which is absorbed by the \(1+\) term in (3.6). This proves (3.6) for \(q<\infty\); the \(q=\infty\) case is identical with the obvious \(\ell^\infty\) inequality. Notice that no monotonicity of \(c_j\) was needed in this part.

**(iii) Lorentz estimate (3.5).** Let
\[
 f_N(\xi):=W_\alpha(\xi)\widehat g_N(\xi)
 =W_\alpha(\xi)\sum_{j=1}^N c_j2^{-j}\Phi(\xi/2^j).
\]
We begin on a dyadic annulus \(A_k:=\{2^{k-1}\le|\xi|<2^k\}\), \(k\ge1\), and write \(s=\xi/2^k\in[\frac12,1]\) in absolute value. Since \(\ell(\xi)\le C_\alpha k\) and \(\ell(\xi)\ge1\), for every real \(\alpha\) there is \(C_{1,\alpha}\) with
\[
 W_\alpha(\xi)\le C_{1,\alpha}\,2^{k/2}k^{\alpha/2}\qquad(\xi\in A_k).
\]
For \(j=k+l\le N\) we use \(c_j=d_jj^{-\alpha/2}\):
\[
 \bigl|c_j2^{-j}\Phi(\xi/2^j)\bigr|
 \le C_{1,\alpha}\,d_j\,
 2^{-k/2}2^{-l}\Bigl(\frac{k}{j}\Bigr)^{\alpha/2}
 |\Phi(s2^{-l})|.
 \tag{3.11}
\]
For \(l\ge0\), \(d_j\le d_k\) and \((k/j)^{\alpha/2}\le(1+l)^{|\alpha|/2}\) (for \(\alpha>0\) the factor is \(\le1\)); since \(|\Phi(s2^{-l})|\) is bounded on \(s2^{-l}\in(0,1]\), the sum over \(l\ge0\) is bounded by
\(C_2 d_k2^{-k/2}\).

For \(l=-m<0\), \(j=k-m\ge1\). Using \(d_j\le4^{m}d_k\) (from (3.4)) and the Schwartz bound \(|\Phi(u)|\le C_M(1+|u|)^{-M}\) with \(u=s2^m\ge2^{m-1}\), we get for \(1\le m\le k/2\)
\[
 \text{LHS of (3.11)}\le
 C_{1,\alpha}C_M\,d_k\,2^{-k/2}\,2^{-m}\cdot
 2^{\alpha_+/2}\,4^m\,2^{-M(m-1)}
\]
where \(\alpha_+=\max(\alpha,0)\); choosing \(M\) so large that \(4\cdot2^{-M}<1/2\), the sum over \(1\le m\le k/2\) is again bounded by a constant times \(d_k2^{-k/2}\). For \(m>k/2\) (so \(j<k/2\)), we keep (3.11) in the form
\[
 \bigl|W_\alpha(\xi)c_j2^{-j}\Phi(\xi/2^j)\bigr|
 \le C_{3,\alpha}\,2^{k/2}k^{\alpha/2}c_j2^{-j}\,
 (1+2^{k-j})^{-M}.
\]
Since \(k-j>k/2\), the factor is bounded by
\(C\,2^{-Mk/2}k^{\alpha/2}c_j\), and summing \(j<k/2\) using \(c_j\le C_0/j\) gives
\(\le C_4\,2^{-Mk/2}k^{\alpha/2}\log k\). By (3.4), \(d_k\ge a k^{-D}\); choosing \(M>2D+8\) makes this tail \(\le \frac12d_k2^{-k/2}\) for all sufficiently large \(k\); finitely many \(k\)'s are absorbed into the constant in (3.5). The region \(k>N\) (where the finite sum ends) is estimated identically by Schwartz decay and contributes a geometrically decaying sequence.

The same estimates apply to the central region \(|\xi|\le1\): there \(W_\alpha(\xi)\le C_\alpha'\), and
\(|\sum_{j\le N}c_j2^{-j}\Phi(\xi/2^j)|\le C\sum_{j\le N}c_j2^{-j}\le CC_0\), since \(c_j\le C_0/j\). Hence, after enlarging constants,
\[
 |f_N(\xi)|\le C_5+C_6\,d_k\,2^{-k/2}
 \qquad(\xi\in A_k,\ k\ge1),
 \tag{3.12}
\]
with a geometrically decaying (hence Lorentz-bounded for every \(q\ge1\)) remainder on \(k>N\) absorbed into \(C_5\).

We now estimate \(\|f_N\|_{L^{2,q}}^*\) from (3.12). Put \(H_k:=C_6d_k2^{-k/2}\) and notice that \(H_k\) is nonincreasing because \(d_k\) is, and
\[
 H_k2^{k/2}=C_6d_k,\qquad
 \log\frac{H_k}{H_{k+1}}
 =\log\frac{d_k}{d_{k+1}}+\frac{\log2}{2}\le 3\log2
 \tag{3.13}
\]
by \(d_k\le4d_{k+1}\). For \(t>0\), let \(K(t):=\max\{k\ge1:H_k>t\}\) (if nonempty). Since \(M_k:=|A_k|=2^{k-1}\le2^k\) and \(\sum_{k\le K}2^k\le2^{K+1}\), (3.12) gives
\[
 \mu_{f_N}(t)\le C_7+
 \sum_{k\ge1:\,H_k>t}2^k
 \le C_7+C_8\,2^{K(t)}.
\]
For \(t\in[H_{K+1},H_K)\),
\[
 t\,\mu_{f_N}(t)^{1/2}\le C_9\,t2^{K(t)/2}
 \le C_9\,H_K2^{K/2}=C_9C_6\,d_K,
\]
and \(\int_{H_{K+1}}^{H_K}dt/t=\log(H_K/H_{K+1})\le3\log2\) by (3.13). On the range \(t\ge H_1\) and on the region \(t\le H_{N+1}\) (where the Schwartz tail and central constant dominate), the estimates are even smaller and contribute at most \(C_{10}(1+\sum_{k\le N}d_k^q)\) (for \(q<\infty\)) or \(C_{10}(1+\sup_{k\le N}d_k)\) (for \(q=\infty\)). Therefore
\[
 \|f_N\|_{L^{2,q}}^*\le C_{11}\Bigl(1+\Bigl(\sum_{j=1}^N d_j^q\Bigr)^{1/q}\Bigr)
\]
and (3.5) follows from the definition of \(\|g\|_{X_{\alpha,q}}\). \(\square\)

### Remark 3.2 (about the hypotheses on \(d_j\))

All coefficient sequences used below have the form \(c_j=j^{-\beta}\) or \(c_j=j^{-2}(\log(e+j))^{-\gamma}\) with \(1\le\beta\le2\), \(\gamma\in(0,1]\); then \(d_j=j^{\alpha/2-\beta}(\log(e+j))^{-\gamma}\). For fixed \(\alpha\) and after a finite initial index \(J_0\), \(d_j\) is positive, nonincreasing and satisfies \(d_j\le4d_{j+1}\), \(d_j\ge j^{-D}\) for a suitable finite \(D\), and \(c_j\le1/j\). Thus Lemma 3.1 applies. The finite initial segment is simply omitted (it changes the corresponding functional value only by a bounded constant, irrelevant to unboundedness).

---

## 4. Main endpoint classification theorem

Let \(C_{c,L}^\infty\) denote the real even functions in \(C_c^\infty((-L,L))\), and let \(H^{1/2,q}:=X_{0,q}\), \(B^{1/2}_{2,q}\) be as in Section 1.

### Theorem 4.1 (Lorentz–logarithmic and Besov endpoint classification)

Fix \(L>0\). Let \(x_0\in\mathbb R\) and \(q\in[1,\infty]\).

**(A) Lorentz–logarithmic point evaluations.** The following are equivalent:
1. the point evaluation \(g\mapsto g(x_0)\) is bounded on \(C_{c,L}^\infty\) in the \(X_{\alpha,q}\)-norm;
2. \(h_{x_0,\alpha}\in L^{2,q'}\), i.e. condition (2.2) holds;
3. one of the following holds:
   \[
    \begin{cases}
     q=1\ \text{and}\ \alpha\ge0,\\
     1<q<\infty\ \text{and}\ \alpha>2-2/q,\\
     q=\infty\ \text{and}\ \alpha>2.
    \end{cases}
    \tag{4.1}
   \]
When (4.1) holds, estimate (2.3) holds for all \(g\in X_{\alpha,q}\); in particular, on \(H^{1/2,1}=X_{0,1}\),
\[
 |g(x_0)|\le \frac1{\sqrt\pi}\,\|g\|_{H^{1/2,1}}.
 \tag{4.2}
\]

**(B) Lorentz–logarithmic archimedean term.** The following are equivalent:
1. \(A\) is bounded on \(C_{c,L}^\infty\) in the \(X_{\alpha,q}\)-norm;
2. \(h_\alpha^{\mathrm{arch}}\in L^{2,q'}\), i.e. condition (2.6) holds;
3. one of the following holds:
   \[
    \begin{cases}
     q=1\ \text{and}\ \alpha\ge2,\\
     1<q<\infty\ \text{and}\ \alpha>4-2/q,\\
     q=\infty\ \text{and}\ \alpha>4.
    \end{cases}
    \tag{4.3}
   \]
When (4.3) holds, estimate (2.7) holds for all \(g\in X_{\alpha,q}\).

**(C) Besov endpoints.** Point evaluations are bounded on \(B^{1/2}_{2,1}\) with the explicit constant
\[
 |g(x_0)|\le \frac1\pi\,\|g\|_{B^{1/2}_{2,1}},
 \tag{4.4}
\]
and are unbounded on \(B^{1/2}_{2,q}\) for every \(q\in(1,\infty]\). The archimedean functional \(A\) is unbounded on \(B^{1/2}_{2,q}\) for every \(q\in[1,\infty]\).

**(D) Pure Sobolev order and consequences.** At \(\alpha=0\):
* point evaluations are bounded on \(H^{1/2,1}\) and unbounded on \(H^{1/2,q}\) for every \(q\in(1,\infty]\);
* \(A\) is unbounded on \(H^{1/2,q}\) for every \(q\in[1,\infty]\);
* the separated Riemann–Weil identity (1.1) has no continuous extension with separately continuous terms to \(C_{c,L}^\infty\) in any \(H^{1/2,q}\) (\(1\le q\le\infty\)) or any \(B^{1/2}_{2,q}\) (\(1\le q\le\infty\)); in particular not to the atomic endpoint spaces \(H^{1/2,1}\) and \(B^{1/2}_{2,1}\).

Moreover, both the point evaluations (at every \(x_0\)) and \(A\) are bounded simultaneously on \(X_{\alpha,q}\) exactly when
\[
 \begin{cases}
 q=1:\ &\alpha\ge2,\\
 1<q<\infty:\ &\alpha>4-2/q,\\
 q=\infty:\ &\alpha>4.
 \end{cases}
 \tag{4.5}
\]
The smallest logarithmic Lorentz–Sobolev space of this two-parameter family controlling both is therefore \(X_{2,1}=H^{1/2,1}(\log H)\).

#### Proof

**Sufficiency.** If \(h_{x_0,\alpha}\in L^{2,q'}\) (respectively \(h_\alpha^{\mathrm{arch}}\in L^{2,q'}\)), Lorentz Hölder and Corollary 2.2 give the boundedness of point evaluation (respectively of \(A\)) with the stated constants. This proves the implications (2)\(\Rightarrow\)(1) in (A) and (B), and (4.2); Lemma 2.1 gives (2)\(\Leftrightarrow\)(3). For Besov \(q=1\), using the partition from Section 1.3,
\[
 g(x_0)=\frac1{2\pi}\sum_{j\ge0}\int_{\mathbb R}\chi_j(\xi)\widehat g(\xi)e^{ix_0\xi}\,d\xi .
\]
Since \(|\operatorname{supp}\chi_0|\le4\) and \(|\operatorname{supp}\chi_j|\le2^{j+2}\) for \(j\ge1\),
\[
 \Bigl|\int\chi_j\widehat g(\xi)e^{ix_0\xi}\,d\xi\Bigr|
 \le \|\chi_j\widehat g\|_2\,\bigl|\operatorname{supp}\chi_j\bigr|^{1/2}
 \le
 \begin{cases}
 2\|\chi_0\widehat g\|_2,&j=0,\\
 2\cdot2^{j/2}\|\chi_j\widehat g\|_2,&j\ge1.
 \end{cases}
\]
Summing gives (4.4):
\[
 |g(x_0)|\le \frac1{2\pi}\Bigl(2\|\chi_0\widehat g\|_2+
 2\sum_{j\ge1}2^{j/2}\|\chi_j\widehat g\|_2\Bigr)
 \le\frac1\pi\|g\|_{B^{1/2}_{2,1}}.
\]

**Necessity.** We show that whenever the relevant condition fails, there is an explicit packet sequence \(g_N\in C_{c,L}^\infty\) whose norm is bounded and whose functional diverges. Recall \(e_j\) and \(J_0\) from Lemma 3.1; put
\(g_N:=\sum_{j=J_0}^N c_j e_j\), where for point evaluation at arbitrary \(x_0\) we replace \(e_j(x)\) by \(e_j(x-x_0)\) (this does not change the \(X_{\alpha,q}\)- or Besov norm because it only multiplies \(\widehat g\) by \(e^{-ix_0\xi}\), and it makes \(g_N(x_0)=\sum c_j\)).

The following table gives coefficient choices and the resulting norm parameter \(d_j=c_jj^{\alpha/2}\):

\[
 \begin{array}{c|c|c|c}
 \text{functional}&\text{failure region}&c_j&d_j=c_jj^{\alpha/2}\\ \hline
 g(x_0)&q=1,\ \alpha<0;\quad
        1<q<\infty,\ \alpha<2-2/q;\quad
        q=\infty,\ \alpha\le2
        &j^{-1}& j^{\alpha/2-1}\\[1mm]
 g(x_0)&1<q<\infty,\ \alpha=2-2/q
        &j^{-1}(\log(e+j))^{-\gamma}
        &j^{-1/q}(\log(e+j))^{-\gamma}\\[1mm]
 A&q=1,\ \alpha<2;\quad
   1<q<\infty,\ \alpha<4-2/q;\quad
   q=\infty,\ \alpha\le4
        &j^{-2}& j^{\alpha/2-2}\\[1mm]
 A&1<q<\infty,\ \alpha=4-2/q
        &j^{-2}(\log(e+j))^{-\gamma}
        &j^{-1/q}(\log(e+j))^{-\gamma}
 \end{array}
 \tag{4.6}
\]
where \(\gamma:=\frac12(1+\frac1q)\in(1/q,1]\) in the boundary rows with \(1<q<\infty\).

In every row, after increasing \(J_0\) if necessary, the hypotheses (3.4) hold and
\[
 \Bigl(\sum_{j=J_0}^\infty d_j^q\Bigr)^{1/q}<\infty
\quad\text{(or }\sup_jd_j<\infty\text{ when }q=\infty\text{).}
\tag{4.7}
\]
Indeed:
* in the first row \(d_j=j^{\alpha/2-1}\) with \(\alpha/2-1<0\); for \(q<\infty\), \(\sum d_j^q<\infty\iff q(1-\alpha/2)>1\iff\alpha<2-2/q\), and for \(q=\infty\), \(\sup d_j<\infty\iff\alpha\le2\);
* in the first \(A\)-row \(d_j=j^{\alpha/2-2}\); \(\sum d_j^q<\infty\iff q(2-\alpha/2)>1\iff\alpha<4-2/q\), and for \(q=\infty\) \(\sup d_j<\infty\iff\alpha\le4\);
* in the two boundary rows \(d_j=j^{-1/q}\log(e+j)^{-\gamma}\), \(\sum d_j^q=\sum j^{-1}\log^{-q\gamma}(e+j)\) converges because \(q\gamma=(q+1)/2>1\), and \(\sup d_j<\infty\) for \(q=\infty\) (the second boundary row is only needed for finite \(q>1\)).

On the other hand, Lemma 3.1 gives
\[
 \sup_N\|g_N\|_{X_{\alpha,q}}<\infty,\qquad
 \sup_N\|g_N\|_{B^{1/2}_{2,q}}<\infty
\]
for the corresponding \(q\) in both the Lorentz and Besov cases (for Besov use \(c_j\le j^{-1}\) and \(\sum c_j^q<\infty\); in the first row \(\sum j^{-q}<\infty\) for \(q>1\), in the \(A\)-rows \(\sum j^{-2q}<\infty\) including \(q=1\), and in the boundary rows the stated \(\gamma\)). The functional diverges because:
* point evaluation: \(\sum_{j=J_0}^N c_j=\sum j^{-1}\to\infty\) in the first row, and \(\sum j^{-1}(\log j)^{-\gamma}\to\infty\) since \(\gamma\le1\), in the boundary row;
* archimedean term: by (3.9), \(A(g_N)\ge\frac{\log2}{2}\sum j c_j\), which is \(\asymp\sum j^{-1}\to\infty\) in the \(A\)-row \(c_j=j^{-2}\), and \(\sum j^{-1}(\log j)^{-\gamma}\to\infty\) in the boundary row.

Since \(g_N\in C_{c,L}^\infty\) (supported in the support of \(\psi\), of diameter \(<L\)), this proves unboundedness in every failure region, and with it all the equivalences in (A), (B), and the assertions of (C) and (D). The simultaneous condition (4.5) is simply the intersection of (4.1) and (4.3): for \(q=1\) it is \(\alpha\ge\max(0,2)=2\); for \(1<q<\infty\), \(4-2/q>2-2/q\) so it is \(\alpha>4-2/q\); for \(q=\infty\) it is \(\alpha>4\). \(\square\)

### Corollary 4.2 (pure endpoints)

In particular:
\[
 \begin{array}{lll}
 H^{1/2,1}:&\text{point evaluations bounded,}& A\ \text{unbounded},\\
 H^{1/2,q}\ (q>1):&\text{point evaluations unbounded},& A\ \text{unbounded},\\
 B^{1/2}_{2,1}:&\text{point evaluations bounded},& A\ \text{unbounded},\\
 B^{1/2}_{2,q}\ (q>1):&\text{point evaluations unbounded},& A\ \text{unbounded}.
 \end{array}
\]
Therefore, although the atomic/prime term of the explicit formula is controlled already at the Lorentz–Sobolev endpoint \(H^{1/2,1}\) or the Besov endpoint \(B^{1/2}_{2,1}\), the archimedean logarithm \(\phi(t)\sim\log|t|\) survives every pure endpoint refinement at \(s=1/2\). A logarithmic weight is required; the sharp logarithmic Lorentz threshold controlling both point and archimedean terms is \(X_{2,1}\).

### Corollary 4.3 (one explicit element of \(X_3\) with divergent packet archimedean sums)

Let \(L>0\), and keep the packets \(e_j\in C_c^\infty((-L,L))\) of (3.1) (after possibly increasing \(L\), or using \(\psi\in C_c^\infty((-L/2,L/2))\)). Put
\[
 c_j:=\frac{1}{j^2\log(e+j)},\qquad j\ge J_0,
 \qquad
 g(x):=\sum_{j=J_0}^\infty c_j e_j(x).
 \tag{4.8}
\]
Then \(\sum c_j<\infty\), so the series converges uniformly to a real even continuous function \(g\) supported in \([-L,L]\); and \(g\in X_3=X_{3,2}\). More precisely, the canonical dyadic partial sums \(g_N=\sum_{j=J_0}^Nc_j e_j\) satisfy
\[
 \sup_N\|g_N\|_{X_3}<\infty,\qquad
 A(g_N)\longrightarrow+\infty .
 \tag{4.9}
\]
Since \(X_3\subset X_\alpha\) for every \(\alpha\le3\), the same single \(g\) belongs to every \(X_\alpha\), \(\alpha\le3\).

#### Proof

Here \(d_j=c_jj^{3/2}=j^{-1/2}/\log(e+j)\), and
\(\sum_{j\ge2}d_j^2=\sum j^{-1}\log^{-2}(e+j)<\infty\); Lemma 3.1 (with \(\alpha=3,q=2\)) gives the first assertion of (4.9). Also \(c_j\le j^{-2}\) and \(e_j(0)=1\), so (3.9) gives
\[
 A(g_N)\ge\frac{\log2}{2}\sum_{j=J_0}^N\frac{1}{j\log(e+j)}\longrightarrow+\infty.
\]
Finally \(\log(e+|\xi|)\ge1\) implies \(W_\alpha\le W_3\) for \(\alpha\le3\), hence \(\|g\|_{X_\alpha}\le\|g\|_{X_3}\) for \(\alpha\le3\). \(\square\)

**Remark 4.4.** Corollary 4.3 gives a single non-smooth compactly supported element of \(X_3\) (and of every \(X_\alpha\), \(\alpha\le3\)) whose dyadic packet partial sums have bounded \(X_3\)-norm and divergent archimedean values. It is not asserted here that the improper real-axis integral \(\int\widehat g(t)\phi(t)\,dt\) exists as a Lebesgue integral; the statement concerns the canonical dyadic packet decomposition, which is the same finite-packet approximation used in the sharpness proof of `m2`.

---

## 5. Sharp status of the zero-sum functional at \(\alpha=3\)

Let \(X_\alpha=X_{\alpha,2}\) be the logarithmic Hilbert space of `m2`, and for \(L>0\) let
\[
 V_{\alpha,L}:=\{g\in X_\alpha:\ g\ \text{real even and}\ \operatorname{supp}g\subset[-L,L]\}.
\]
Since \(\alpha>1\) implies point evaluation is bounded on \(X_\alpha\) (`m2` (P3)), \(V_{\alpha,L}\) is a closed subspace of \(X_\alpha\). For \(\alpha>3\), (P1) says that
\(g\mapsto Z(g)=\sum_\rho\widehat g(z_\rho)\) is a bounded linear functional on \(V_{\alpha,L}\).

### Theorem 5.1 (sharp zero-sum threshold and a single divergent element at \(\alpha=3\))

**(a)** For every \(\alpha\in(1,3]\) and every \(L>0\), the zero-sum functional \(Z\) is unbounded on \(C_{c,L}^\infty\) in the \(X_\alpha\)-norm. More precisely, if \((g_N)\) is the compactly supported smooth packet sequence of (P2) at order \(\alpha\), then
\[
 \sup_N\|g_N\|_{X_\alpha}<\infty,
 \qquad |Z(g_N)|\longrightarrow\infty\qquad(N\to\infty).
 \tag{5.1}
\]
In particular the threshold \(\alpha>3\) for boundedness of \(Z\) on compactly supported \(X_\alpha\) is exact on the range \(\alpha>1\).

**(b)** At \(\alpha=3\) there exists a real even \(g\in X_3\) with \(\operatorname{supp}g\subset[-L,L]\) such that the symmetric zero partial sums
\[
 Z_T(g):=\sum_{\substack{\rho\\|\gamma_\rho|\le T}}\widehat g(z_\rho)
 \tag{5.2}
\]
are unbounded as \(T\to\infty\). Consequently
\[
 \sum_\rho|\widehat g(z_\rho)|=\infty.
 \tag{5.3}
\]

**(c)** The zero-sum functional is also unbounded on \(C_{c,L}^\infty\) in the endpoint norms \(H^{1/2,1}=X_{0,1}\) and \(B^{1/2}_{2,1}\). In particular, the atomic endpoint spaces do not repair the zero-sum term either.

#### Proof

**(a)** Let \(\alpha\in(1,3]\), and take \(g_N\in C_{c,L}^\infty\) from (P2). By the classical identity (1.1),
\[
 Z(g_N)=Q(g_N)
 :=2\int_{-L}^{L}\cosh(x/2)g_N(x)\,dx
 -g_N(0)\log\pi +A(g_N)
 -2\sum_{2\le n\le e^{L}}\frac{\Lambda(n)}{\sqrt n}g_N(\log n).
 \tag{5.4}
\]
Here only finitely many \(n\) occur. Since \(X_\alpha\subset L^2(\mathbb R)\) with \(\|g\|_2\le\|g\|_{X_\alpha}\) (as \(W_\alpha\ge1\)), Cauchy–Schwarz gives
\[
 \Bigl|2\int_{-L}^{L}\cosh(x/2)g_N(x)\,dx\Bigr|
 \le C_L\|g_N\|_{X_\alpha}.
\]
By (P3) at \(\alpha>1\), there is \(C_{\mathrm{pt}}(\alpha)<\infty\) such that
\(|g_N(x)|\le C_{\mathrm{pt}}(\alpha)\|g_N\|_{X_\alpha}\) for every real \(x\); hence
\[
 \Bigl|g_N(0)\log\pi
 +2\sum_{2\le n\le e^{L}}\frac{\Lambda(n)}{\sqrt n}g_N(\log n)\Bigr|
 \le C_L'\|g_N\|_{X_\alpha},
 \]
with \(C_L'<\infty\). Therefore the non-archimedean terms in (5.4) are bounded uniformly in \(N\), while \(A(g_N)\to+\infty\) by (P2). Thus \(Q(g_N)\to+\infty\), and (5.1) follows. (For \(\alpha\in(1,3]\), the case \(\alpha=3\) is included.)

**(b)** Let \(V:=V_{3,L}\) with the \(X_3\)-norm; it is a real Banach space. For each \(T>0\), define \(Z_T\) on \(V\) by (5.2). Each evaluation \(g\mapsto\widehat g(z_\rho)\) is bounded on \(V\): indeed \(g\) is supported in \([-L,L]\), so with \(|\operatorname{Im}z_\rho|<\tfrac12\),
\[
 |\widehat g(z_\rho)|
 =\Bigl|\int_{-L}^{L}g(x)e^{-iz_\rho x}\,dx\Bigr|
 \le \sqrt{2L}\,e^{L|\operatorname{Im}z_\rho|}\|g\|_{L^2([-L,L])}
 \le \sqrt{2L}\,e^{L/2}\|g\|_{X_3},
 \tag{5.5}
\]
using \(\|g\|_2\le\|g\|_{X_3}\). There are only finitely many zeros with \(|\gamma_\rho|\le T\) by the classical Riemann–von Mangoldt formula, so each \(Z_T\) is a bounded linear functional on \(V\).

Suppose for contradiction that \(\sup_T|Z_T(g)|<\infty\) for every \(g\in V\). By the uniform boundedness principle (Banach–Steinhaus),
\[
 \sup_T\|Z_T\|_{V^*}<\infty.
 \tag{5.6}
\]
For every \(g_N\in C_{c,L}^\infty\subset V\) from (a) at \(\alpha=3\), the classical identity says that the symmetric zero sums converge:
\(Z_T(g_N)\to Z(g_N)\) as \(T\to\infty\). By (5.1), \(|Z(g_N)|\to\infty\) while \(\sup_N\|g_N\|_{X_3}<\infty\), contradicting (5.6). Hence there exists \(g\in V\) with \(\sup_T|Z_T(g)|=\infty\). If \(\sum_\rho|\widehat g(z_\rho)|<\infty\), then \(\sup_T|Z_T(g)|\le\sum_\rho|\widehat g(z_\rho)|<\infty\), contradiction; thus (5.3) holds.

**(c)** Take the explicit dyadic packets \(g_N=\sum_{j=J_0}^N c_j e_j\) with \(c_j=j^{-2}\) from Lemma 3.1. By (3.5), their \(H^{1/2,1}=X_{0,1}\) norm is bounded (here \(\alpha=0,d_j=c_j\), and \(\sum c_j<\infty\)); by (3.6) their \(B^{1/2}_{2,1}\)-norm is bounded. By (3.9), \(A(g_N)\to+\infty\). Point evaluations are bounded in both spaces by Theorem 4.1, so the boundary and prime terms in (5.4) are uniformly bounded exactly as in part (a). Thus \(Z(g_N)=Q(g_N)\to+\infty\), proving unboundedness in both endpoint spaces. \(\square\)

**Remark 5.2.** Theorem 5.1(b) is a genuine statement about a single element of the Banach space \(X_3\), not merely a sequence of smooth tests; it is proved by the uniform boundedness principle from the explicit packet divergence (5.1). No RH assumption enters. At \(\alpha>3\) the boundedness of \(Z\) is prior `m2` (P1); thus Theorem 5.1 identifies the exact endpoint in the logarithmic Hilbert scale.

---

## 6. Numerical corroboration

The deterministic script `verify.py` (saved output `verify_output.txt`) checks, without using any numerical result as a proof:

1. The Lorentz membership criterion of Lemma 2.1 for \(h_\beta\) at several \((\beta,r)\), including the logarithmic divergence at \(\beta r/2=1\).
2. The weak-\(L^2\) bound \(\|(1+\xi^2)^{-1/4}\|_{L^{2,\infty}}^*\le\sqrt2\) and hence the constant \(1/\sqrt\pi\) in (2.5).
3. The coefficient summability/divergence table (4.6) for representative failure rows and boundary rows; in particular that the norm parameter \(d_j=c_jj^{\alpha/2}\) is summable exactly on the stated side of each threshold.
4. The dyadic packet construction with an explicit smooth bump \(\psi\): \(\psi(0)=1\), \(\int\Phi=2\pi\), \(e_j(0)=1\), and numerical evaluation of \(A(e_j)/(j\log2)\to1\) with \(A(e_j)>0\) for small \(j\).
5. The Besov partition measure bounds and the convergence of the convolution kernel \(\sum_r\beta_r<\infty\) used in (3.6) (evaluated from the explicit bump).
6. The critical series \(S_\alpha=\sum_k\ell(k)^{2-\alpha}/\sqrt{1+k^2}\) of the prior zero-sampling bound, showing divergence at \(\alpha=3\) and convergence at \(\alpha>3\), and the coefficient construction of `m2` at \(\alpha=3\).
7. The single-element \(X_3\) coefficient sequence of Corollary 4.3: \(\sum j^{-1}\log^{-2}(e+j)<\infty\) while \(\sum j^{-1}\log^{-1}(e+j)\) diverges.

These checks corroborate signs, normalizations and endpoints; they are not used as hypotheses in any proof.

---

## 7. Limitations and what is not claimed

1. **Riemann Hypothesis.** Nothing here proves or assumes RH. The classical Riemann–Weil identity is used as an unconditional identity for compactly supported smooth even tests; all endpoint statements are unconditional analysis of its separated terms.
2. **Setting of the classification.** The Lorentz–logarithmic theorem covers exactly the family \(X_{\alpha,q}\) with weight \(W_\alpha=(1+\xi^2)^{1/4}\ell^{\alpha/2}\) and pure Besov spaces \(B^{1/2}_{2,q}\). It does not classify Lorentz spaces with non-power-log weights, Lorentz–Besov mixed spaces, or arbitrary weights \(w(\xi)(1+\xi^2)^{1/4}\).
3. **Zero-sum term.** For \(\alpha>3\) boundedness of the zero-sum functional is prior `m2`; we prove sharpness at \(\alpha=3\) and existence of a single divergent element there. We do not determine the exact threshold for zero sampling in the two-parameter Lorentz family \(X_{\alpha,q}\) when \(q\ne2\). Our sufficient zero-sampling bound at \(\alpha>3\) for \(q=1\) follows from the Hilbert inclusion \(X_{\alpha,1}\subset X_{\alpha,2}\); the exact onset in \((\alpha,q)\) is left open.
4. **Distributional renormalization and localization.** We do not treat distributional renormalization of the atomic prime measure, nor localization of Weil positivity on a fixed support interval. No RH positivity criterion is proved or required.
5. **Single divergent element of \(X_3\).** Corollary 4.3 gives a single \(g\in X_3\) with divergent dyadic packet archimedean values; it does not assert a meaning for the improper real-axis integral \(\int\widehat g\,\phi\) beyond the canonical dyadic decomposition. Theorem 5.1(b) gives a single \(g\in X_3\) with unbounded symmetric zero partial sums, but it is produced by Banach–Steinhaus and is not an explicit series.
6. **Numerical checks.** All numerical evaluations in Section 6 are corroborative only; every assertion in Theorems 4.1 and 5.1 is proved analytically.
7. **Literature priority.** No claim of priority is made; the classical explicit formula, Lorentz rearrangement/Hölder facts, dyadic Besov calculus, Binet's formula and the quoted results of `m2` are classical or prior accepted project material.

---

## 8. References

See `sources.md` for the separation into classical external tools, prior accepted project material, and new results proved in this report.
