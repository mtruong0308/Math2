# Fractional Sobolev and Riesz–Laplacian singularity thresholds for \(\log|\zeta|\) and zero abscissae

**Status.** This report proves exact equivalences and sharp no-go results. It does **not** prove the Riemann Hypothesis (RH); RH appears explicitly as an open hypothesis wherever used.

## 1. Conventions and definitions

### 1.1 The zeta function and its zeros

Write \(s=\sigma+it\) with \(\sigma,t\in\mathbb R\). We use only the following classical, unconditional facts about \(\zeta\):

1. \(\zeta\) is meromorphic on \(\mathbb C\) with a single simple pole at \(s=1\), and is analytic on \(\mathbb C\setminus\{1\}\).
2. All nontrivial zeros lie in the open strip \(0<\operatorname{Re}s<1\). They are isolated, and if \(\rho\) is a zero of multiplicity \(m\ge 1\), then in a small disc about \(\rho\),
   \[
   \zeta(s)=(s-\rho)^m h_\rho(s),\qquad h_\rho(\rho)\ne 0,
   \]
   with \(h_\rho\) holomorphic. Hence, for real \(t\) near \(\gamma=\operatorname{Im}\rho\),
   \[
   \log|\zeta(\beta+it)|=m\log|t-\gamma|+\text{a smooth function},\qquad \beta=\operatorname{Re}\rho.
   \]
3. Functional equation symmetry: \(\rho\) is a nontrivial zero if and only if \(1-\rho\) and \(\bar\rho\) are nontrivial zeros, with the same multiplicity.
4. There are infinitely many nontrivial zeros.

These facts are standard ([A1]); no form of RH is assumed.

We set
\[
u_\sigma(t):=\log|\zeta(\sigma+it)|,\qquad t\in\mathbb R,\quad \sigma\ne 1,
\]
with the value at a zero of \(\zeta(\sigma+i\cdot)\) defined arbitrarily (say \(-\infty\)); a single point does not affect any local Sobolev or \(L^p\) membership.

### 1.2 Fractional Sobolev spaces

Let \(n\ge 1\), \(0<\alpha<1\), \(1\le p<\infty\), and let \(V\subset\mathbb R^n\) be open. Define the Gagliardo energy
\[
\mathcal E_{\alpha,p}(v;V)
 :=\int_V\int_V
   \frac{|v(x)-v(y)|^p}{|x-y|^{\,n+\alpha p}}\,dx\,dy .
\]
Then
\[
W^{\alpha,p}(V):=\left\{v\in L^p(V):\mathcal E_{\alpha,p}(v;V)<\infty\right\},
\]
with the usual localisation
\[
W^{\alpha,p}_{\rm loc}(U):=\{v: v|_V\in W^{\alpha,p}(V)
  \text{ for every bounded open }V\Subset U\}.
\]
For \(U=\mathbb R\) or \(U=\mathbb R^2\), this is the standard Slobodeckij space ([A2]); for \(p=2\) it agrees locally with the Bessel potential space \(H^\alpha=W^{\alpha,2}\). The exponent in the denominator is \(n+\alpha p\); this is why the critical threshold below is \(\alpha p=n\).

A useful elementary fact, used repeatedly, is that a \(C^1\) function on a bounded convex set \(V\) belongs to \(W^{\alpha,p}(V)\) for every \(0<\alpha<1\) and \(1\le p<\infty\): with Lipschitz constant \(L\),
\[
|v(x)-v(y)|^p\le L^p|x-y|^p,
\]
and the diagonal integral in the \(n\) variables \(h=x-y\) is majorised by
\[
L^p\int_{|h|<\delta}|h|^{p-n-\alpha p}\,dh
 =C\int_0^\delta r^{p-1-\alpha p}\,dr<\infty,
\]
because \(p-\alpha p=p(1-\alpha)>0\).

### 1.3 The whole-line Riesz fractional derivative

For \(0<\beta<1\), let \(D_R^\beta\) be the Fourier multiplier of symbol \(|\xi|^\beta\):
\[
\widehat{D_R^\beta f}(\xi)=|\xi|^\beta \widehat f(\xi),
\qquad \widehat f(\xi)=\int_{\mathbb R}e^{-it\xi}f(t)\,dt,
\]
initially on Schwartz functions. Equivalently \(D_R^\beta=(-\Delta)^{\beta/2}\) in the notation where the fractional Laplacian \((-\Delta)^s\) has symbol \(|\xi|^{2s}\); thus the parameter corresponding to the survey's \((-\Delta)^s\) is \(s=\beta/2\), while the *differential order* is \(\beta\). No ambiguity remains once the symbol \(|\xi|^\beta\) is fixed.

For \(0<\beta<1\),
\[
D_R^\beta f(t)
 =C_{1,\beta/2}\operatorname{p.v.}\!\int_{\mathbb R}
   \frac{f(t)-f(y)}{|t-y|^{1+\beta}}\,dy,
\tag{1.1}
\]
where, with \(n=1\) in the survey normalisation,
\[
C_{1,\beta/2}
 =\frac{\beta\,2^{\beta-1}\Gamma\!\left(\frac{1+\beta}{2}\right)}
        {\sqrt\pi\,\Gamma\!\left(1-\frac{\beta}{2}\right)}.
\tag{1.2}
\]
This is the Marchaud/Riesz hypersingular representation ([A2], [B1]).

### 1.4 Branch conventions

The quantities \(u_\sigma(t)=\log|\zeta(\sigma+it)|\) and \(\log|\zeta(s)|\) are real-valued (extended by \(-\infty\) at zeros), so no complex branch of the logarithm is needed. Whenever a holomorphic logarithm is convenient, it is taken on a simply connected zero-free neighbourhood of the point in question. In particular, near a zero \(\rho\) of multiplicity \(m\) one has the branch-free identity
\[
\log|\zeta(s)|=m\log|s-\rho|+\log|h_\rho(s)|
\]
with \(\log|s-\rho|=\log\sqrt{(\sigma-\beta)^2+(t-\gamma)^2}\), and \(\log|h_\rho(s)|\) real analytic because \(h_\rho\ne0\).

## 2. Sharp local threshold for logarithmic singularities

### Lemma 1 (logarithmic singularities in \(\mathbb R^n\))

Let \(n\ge1\), \(0<\alpha<1\), \(1\le p<\infty\). On any ball \(B(0,r)\subset\mathbb R^n\), the function \(f(x)=\log|x|\) satisfies
\[
f\in W^{\alpha,p}(B(0,r))
\quad\Longleftrightarrow\quad
\alpha p<n.
\tag{2.1}
\]
Thus \(f\) belongs to \(W^{\alpha,p}_{\rm loc}\) near \(0\) in the subcritical range \(\alpha p<n\), and fails at the critical and supercritical range \(\alpha p\ge n\); at \(\alpha p=n\) the failure is logarithmic.

#### Proof

Integrability of \(\log|x|\) near \(0\) is standard. We estimate the double integral over a smaller ball \(B(0,R)\), \(R<r\).

**Case \(\alpha p<n\): membership.** Split pairs \(x,y\in B(0,R)\) into two regions.

(i) *Near the diagonal relative to \(x\)*: \(|x-y|\le |x|/2\). Then \(|y|\in[|x|/2,\,3|x|/2]\) and the segment joining \(x\) and \(y\) stays away from \(0\), where \(|z|\ge |x|/2\). Along that segment,
\[
\lvert\log\lvert x\rvert-\log\lvert y\rvert\rvert\le C\,\frac{|x-y|}{|x|}.
\]
Hence the contribution of this region is at most
\[
C^p\int_{|x|<R}\int_{|h|\le |x|/2}
 \frac{|h|^p}{|x|^p\,|h|^{n+\alpha p}}\,dh\,dx
 =C^p\int_{|x|<R}|x|^{-p}
   \Big(\int_0^{|x|/2}\rho^{p-1-\alpha p}\,d\rho\Big)\,dx .
\]
Since \(p-\alpha p=p(1-\alpha)>0\), the inner integral is
\(C'|x|^{-\alpha p}\), so we get
\[
C''\int_{B(0,R)}|x|^{-\alpha p}\,dx
 =C''\omega_{n-1}\int_0^R \rho^{n-1-\alpha p}\,d\rho<\infty
\]
exactly when \(\alpha p<n\).

(ii) *Complement \(|x-y|>|x|/2\)*. Fix \(x\ne0\), put \(r=|x|\), and write \(\rho=|y|\). We further split according to the size of \(\rho\):

- If \(\rho\le r/2\), then \(|x-y|\asymp r\). Putting \(\rho=rt\) \((0<t\le1/2)\) and integrating the angle gives
  \[
  \int_{\rho\le r/2}\frac{|\log r-\log\rho|^p}{|x-y|^{n+\alpha p}}\,dy
   \le C r^{-n-\alpha p}\int_{|y|\le r/2}|\log(r/|y|)|^p\,dy
   =C'\,r^{-\alpha p}\int_0^{1/2}t^{n-1}|\log t|^p\,dt .
  \]
  The last \(t\)-integral is finite.

- If \(r/2\le \rho\le 3r/2\), then \(|\log r-\log\rho|\le C\), and the measure of the annulus is \(O(r^n)\), while \(|x-y|>r/2\). Hence the contribution is \(O(r^{-\alpha p})\).

- If \(\rho\ge 3r/2\), then \(|x-y|\ge \rho-r\ge \rho/3\) (for \(r>0\)), so the contribution is bounded by
  \[
  C\int_{|y|\ge 3r/2,\ |y|\le R}
   \frac{|\log(\rho/r)|^p}{\rho^{n+\alpha p}}\,dy
   =C'\int_{3r/2}^{R}\frac{|\log(\rho/r)|^p}{\rho^{1+\alpha p}}\,d\rho
   =C'r^{-\alpha p}\int_{3/2}^{R/r}\frac{|\log t|^p}{t^{1+\alpha p}}\,dt
   \le C''r^{-\alpha p},
  \]
  because \(\int_{3/2}^{\infty}t^{-1-\alpha p}|\log t|^p\,dt<\infty\) for \(\alpha p>0\).

In all three subcases the \(y\)-integral is bounded by \(C r^{-\alpha p}\). Integrating \(x\) over \(B(0,R)\) gives
\[
C\omega_{n-1}\int_0^R r^{n-1-\alpha p}\,dr<\infty,
\]
because \(\alpha p<n\). This proves membership.

**Case \(\alpha p\ge n\): non-membership.** Fix a small \(R>0\) and, for \(x\ne0\), put \(e=x/|x|\). Consider the set of increments
\[
H_x:=\left\{h=\rho v:\ \frac{|x|}{4}\le \rho\le \frac{|x|}{2},
\ \ v\in S^{n-1},\ |v-e|\le \frac14\right\}.
\]
For \(h\in H_x\), set \(y=x+h\). One has
\[
|h|\asymp |x|,\qquad |x+h|\in[c_1|x|,\,C_1|x|]
\]
with absolute constants \(0<c_1<1<C_1\). More precisely, choosing \(|v-e|\le1/4\) gives \(|v|=1\) and
\(e\cdot v\ge 1-\frac1{32}=\frac{31}{32}\), while \(h=\rho v\) with
\(|x|/4\le\rho\le |x|/2\). Therefore
\[
\begin{aligned}
|x+h|^2
 &=|x|^2+2|x|\rho\,(e\cdot v)+\rho^2 \\
 &\ge |x|^2+2|x|\cdot\frac{|x|}{4}\cdot\frac{31}{32}
       +\left(\frac{|x|}{4}\right)^2 \\
 &=\left(1+\frac{31}{64}+\frac1{16}\right)|x|^2
  =\frac{99}{64}|x|^2
  >\frac32|x|^2 .
\end{aligned}
\]
Hence \(|x+h|\ge \sqrt{3/2}\,|x|>1.2|x|\). Also \(|x+h|\le1.5|x|\). Consequently
\[
|\log|x|-\log|x+h||\ge c_0:=\log\sqrt{3/2}>0 .
\]
For fixed \(x\), the measure of \(H_x\) is \(\ge c_2|x|^n\), and on \(H_x\) one has \(|h|^{-(n+\alpha p)}\ge C|x|^{-(n+\alpha p)}\). Therefore
\[
\int_{B(0,R/2)}\int_{\{h\in H_x\}}
 \frac{|\log|x|-\log|x+h||^p}{|h|^{n+\alpha p}}\,dh\,dx
 \ge c_0^p c_2 C\int_{B(0,R/2)}|x|^{-\alpha p}\,dx,
\]
which is
\[
C'\int_0^{R/2}r^{n-1-\alpha p}\,dr.
\]
This integral is infinite for \(\alpha p\ge n\) (logarithmically when \(\alpha p=n\)). ∎

### Corollary 2 (local model at a zero)

Let \(u(t)=m\log|t-t_0|+v(t)\) on a neighbourhood of \(t_0\), where \(m\ge1\) and \(v\in C^1\). Then for \(0<\alpha<1\), \(1\le p<\infty\),
\[
u\in W^{\alpha,p}_{\rm loc}\text{ near }t_0
\quad\Longleftrightarrow\quad \alpha p<1.
\tag{2.2}
\]
Indeed, \(v\in W^{\alpha,p}\) on a bounded convex neighbourhood by §1.2, and \(W^{\alpha,p}\) is linear.

### Proposition 3 (exact fractional Laplacian of \(\log|t|\))

Let \(0<\beta<1\). As distributions on \(\mathbb R\), with \(D_R^\beta\) normalised by (1.1)–(1.2),
\[
D_R^\beta\log|t|
 =-\Gamma(\beta)\cos\!\left(\frac{\pi\beta}{2}\right)|t|^{-\beta}.
\tag{2.3}
\]
In particular, the right-hand side is locally integrable, the coefficient is strictly negative on \(t\ne0\), and the singularity is homogeneous of degree \(-\beta\).

#### Proof

For \(t\ne0\), the pointwise integral in (1.1) converges: near \(t\) the difference is \(O(|t-y|)\), producing \(|t-y|^{-\beta}\), integrable since \(\beta<1\); near \(0\), \(\log|y|\) is integrable; at infinity it behaves like \(\log|y|\,|y|^{-1-\beta}\), integrable since \(\beta>0\).

By homogeneity, write \(y=t\,s\). Then
\[
\operatorname{p.v.}\!\int_{\mathbb R}
 \frac{\log|t|-\log|y|}{|t-y|^{1+\beta}}\,dy
 =|t|^{-\beta}J(\beta),
\tag{2.4}
\]
where
\[
J(\beta):=-\int_{\mathbb R}\frac{\log|s|}{|1-s|^{1+\beta}}\,ds.
\]
We evaluate \(J(\beta)\) by splitting the real line into \((-\infty,0)\), \((0,1)\), \((1,\infty)\).

For \(s=-u<0\), with \(\psi=\Gamma'/\Gamma\) the digamma function,
\[
J_1(\beta)=-\int_0^\infty\frac{\log u}{(1+u)^{1+\beta}}\,du
 =\frac{\psi(\beta)-\psi(1)}{\beta}.
\tag{2.5}
\]
Indeed, differentiating \(\int_0^\infty u^{a-1}(1+u)^{-1-\beta}\,du
=B(a,1+\beta-a)\) at \(a=1\) gives
\(\int_0^\infty\log u\,(1+u)^{-1-\beta}\,du
=\frac{\psi(1)-\psi(\beta)}{\beta}\).

For \(0<s<1\), putting \(s=1-r\),
\[
\begin{aligned}
J_2(\beta)
 &=-\int_0^1\frac{\log s}{(1-s)^{1+\beta}}\,ds
  =\int_0^1\frac{-\log(1-r)}{r^{1+\beta}}\,dr \\
 &=\sum_{n=1}^\infty\frac{1}{n(n-\beta)}
  =\frac{\psi(1)-\psi(1-\beta)}{\beta}.
\end{aligned}
\tag{2.6}
\]
For \(s=1+r>1\), integration by parts gives
\[
\begin{aligned}
J_3(\beta)
 &=-\int_0^\infty\frac{\log(1+r)}{r^{1+\beta}}\,dr \\
 &=-\frac{1}{\beta}\int_0^\infty\frac{r^{-\beta}}{1+r}\,dr
  =-\frac1\beta B(1-\beta,\beta)
  =-\frac{\pi}{\beta\sin(\pi\beta)}.
\end{aligned}
\tag{2.7}
\]
Using the reflection formula
\(\psi(1-\beta)-\psi(\beta)=\pi\cot(\pi\beta)\), we obtain
\[
J_1+J_2=-\frac{\pi}{\beta}\cot(\pi\beta),
\]
and hence
\[
J(\beta)
 =-\frac{\pi}{\beta}\big(\cot(\pi\beta)+\csc(\pi\beta)\big)
 =-\frac{\pi}{\beta}\cot\!\left(\frac{\pi\beta}{2}\right).
\tag{2.8}
\]
Multiplying by the constant (1.2) and using
\(\Gamma(\beta/2)\Gamma(1-\beta/2)=\pi/\sin(\pi\beta/2)\) together with the duplication formula
\(\Gamma(\beta/2)\Gamma((1+\beta)/2)=2^{1-\beta}\sqrt\pi\,\Gamma(\beta)\), we get
\[
C_{1,\beta/2}J(\beta)
 =-\Gamma(\beta)\cos\!\left(\frac{\pi\beta}{2}\right).
\tag{2.9}
\]
This proves (2.3) away from \(0\). Both sides have the same homogeneity degree \(-\beta\). The left side has no distribution supported at \(0\) (the pointwise integral defines a locally integrable function on a neighbourhood of each point except \(0\), and under dilation the difference, being supported at \(0\) and homogeneous of degree \(-\beta\in(-1,0)\), must vanish (distributions supported at \(0\) are finite combinations of \(\delta^{(k)}\), of degrees \(-(k+1)\))); hence the identity holds in \(\mathcal D'(\mathbb R)\). ∎

### Corollary 4 (local \(L^p\) threshold for the Riesz derivative)

Let \(0<\beta<1\), \(1\le p<\infty\), and \(u(t)=m\log|t-t_0|+v(t)\) near \(t_0\), with \(m\ne0\) and \(v\in C^1\). Then, near \(t_0\),
\[
D_R^\beta u(t)
 =-m\Gamma(\beta)\cos\!\left(\frac{\pi\beta}{2}\right)|t-t_0|^{-\beta}
   +\text{a locally bounded remainder}.
\tag{2.10}
\]
If in addition \(v\in C^\infty\), the remainder is \(C^\infty\) near \(t_0\). Consequently, in either case,
\[
D_R^\beta u\in L^p_{\rm loc}\text{ near }t_0
\quad\Longleftrightarrow\quad \beta p<1.
\tag{2.11}
\]
In particular, at \(\beta p\ge1\) the singular term cannot cancel, because
\(\Gamma(\beta)\cos(\pi\beta/2)\ne0\) for \(0<\beta<1\).

To verify the remainder statement, multiply \(u\) by a cutoff
\(\chi\in C_c^\infty\) equal to \(1\) near \(t_0\). Write
\[
\chi u-m\log|t-t_0|
 =m(\chi-1)\log|t-t_0|+\chi v .
\]
The first term is supported away from \(t_0\) and is \(C^\infty\) there, so its
\(D_R^\beta\)-image is \(C^\infty\) near \(t_0\). The second term, \(g:=\chi v\), is compactly supported and \(C^1\) (respectively \(C^\infty\) if \(v\in C^\infty\)). For \(g\in C_c^1\),
\[
D_R^\beta g(t)
 =C_{1,\beta/2}\operatorname{p.v.}\!\int_{\mathbb R}
   \frac{g(t)-g(y)}{|t-y|^{1+\beta}}\,dy
\]
is locally bounded: near \(y=t\), writing \(h=y-t\), the Lipschitz bound
\(|g(t)-g(t+h)|\le L|h|\) gives an integrand bounded by
\(L|h|^{-\beta}\), integrable for \(\beta<1\); off the diagonal and at
infinity the compact support of \(g\) gives a uniform bound. If \(v\in C^\infty\), then
\(g\in C_c^\infty\) and \(D_R^\beta g\in C^\infty\) by the usual Fourier-multiplier/local pseudodifferential regularity (or by differentiating the hypersingular integral after Taylor subtraction). Thus (2.10) holds with a locally bounded remainder, and with a smooth remainder whenever \(v\in C^\infty\). The same applies to any cutoff equal to \(1\) near \(t_0\).

## 3. Exact criteria for the Riemann Hypothesis

### Theorem 5 (vertical-line fractional Sobolev criterion)

Let \(0<\alpha<1\), \(1<p<\infty\) with \(\alpha p\ge1\). For \(\sigma\in(1/2,1)\), let \(u_\sigma(t)=\log|\zeta(\sigma+it)|\), and define
\[
\mathcal B_{\alpha,p}
 :=\left\{\sigma\in\left(\frac12,1\right):
   u_\sigma\notin W^{\alpha,p}_{\rm loc}(\mathbb R)\right\}.
\tag{3.1}
\]
Then
\[
\boxed{\ \mathcal B_{\alpha,p}
 =\left\{\operatorname{Re}\rho\in\left(\frac12,1\right):
   \zeta(\rho)=0,\ \rho\text{ nontrivial}\right\}\ }
\tag{3.2}
\]
(as sets, disregarding multiplicity). In particular,
\[
\boxed{\ \text{RH}\quad\Longleftrightarrow\quad
 \mathcal B_{\alpha,p}=\varnothing\ }
\tag{3.3}
\]
for every such pair \((\alpha,p)\).

#### Proof

Let \(\sigma\in(1/2,1)\).

If \(\zeta\) has no zero on the vertical line \(\Re s=\sigma\), then for every compact \(I\subset\mathbb R\) the function \(t\mapsto\zeta(\sigma+it)\) is holomorphic and nonvanishing on a neighbourhood of \(I\) (the line does not meet the pole \(s=1\), since \(\sigma<1\)). Hence \(u_\sigma\) is real analytic on \(I\), and in particular \(u_\sigma\in W^{\alpha,p}(I)\).

Conversely, suppose \(\rho=\sigma+i\gamma\) is a zero of multiplicity \(m\ge1\) on that line. Then near \(t=\gamma\),
\[
u_\sigma(t)=m\log|t-\gamma|+v(t)
\]
with \(v\in C^1\) (indeed \(C^\infty\) near \(\gamma\)). Since \(\alpha p\ge1\), Corollary 2 shows \(u_\sigma\notin W^{\alpha,p}_{\rm loc}\) near \(\gamma\). Thus (3.2) follows.

Finally, RH states that every nontrivial zero has real part \(1/2\), so \(\mathcal B_{\alpha,p}=\varnothing\). Conversely, if \(\mathcal B_{\alpha,p}=\varnothing\), there is no zero with \(1/2<\Re\rho<1\). By the functional equation symmetry
\(\rho\mapsto1-\rho\), there is no zero with \(0<\Re\rho<1/2\) either; all nontrivial zeros lie on \(\Re s=1/2\), which is RH. ∎

### Theorem 6 (two-dimensional strip criterion)

Let
\[
\Omega:=\left\{s\in\mathbb C:\frac12<\Re s<1\right\}\simeq
 \left(\frac12,1\right)\times\mathbb R .
\]
Let \(0<\alpha<1\), \(2<p<\infty\) with \(\alpha p\ge2\). Then
\[
\boxed{\ \text{RH}\quad\Longleftrightarrow\quad
 \log|\zeta(\cdot)|\in W^{\alpha,p}_{\rm loc}(\Omega)\ }
\tag{3.4}
\]
where the Sobolev space is taken in the \(2\)-dimensional variable
\((\sigma,t)\).

The same equivalence holds for \((\alpha,p)=(1,2)\) with \(W^{1,2}\) the usual first-order Sobolev space.

#### Proof

Under RH, \(\zeta\) has no zeros in \(\Omega\): the only pole is on the boundary \(\sigma=1\), and all zeros have \(\sigma\le1/2\) or are trivial (at \(\sigma<0\)). Hence on every compact subset of \(\Omega\), \(\zeta\) is holomorphic and nonvanishing, so \(\log|\zeta|\) is real analytic and belongs to every local Sobolev space.

Suppose RH fails. Then some nontrivial zero has \(\operatorname{Re}\rho\ne1/2\). By the functional equation, either \(\rho\) or \(1-\rho\) has real part in \((1/2,1)\); call this zero \(\rho_0=\beta+i\gamma\). Since \(0<\beta<1\), we have \(\rho_0\in\Omega\). In a small disc about \(\rho_0\),
\[
\log|\zeta(s)|=m\log|s-\rho_0|+w(s),
\]
where \(m\ge1\) and \(w\) is \(C^\infty\). Applying Lemma 1 with \(n=2\) and \(\alpha p\ge2\) shows that \(\log|s-\rho_0|\notin W^{\alpha,p}\) near \(\rho_0\); adding the smooth function \(w\) cannot repair this because \(w\in W^{\alpha,p}_{\rm loc}\). Thus \(\log|\zeta|\notin W^{\alpha,p}_{\rm loc}(\Omega)\). This proves (3.4).

For \((\alpha,p)=(1,2)\), the direct argument is simpler: near \(\rho_0\),
\(\nabla\log|s-\rho_0|=1/\overline{(s-\rho_0)}\) has modulus \(1/|s-\rho_0|\), and
\[
\int_{|s-\rho_0|<\varepsilon}\frac{d\sigma\,dt}{(\sigma-\beta)^2+(t-\gamma)^2}
 =2\pi\int_0^\varepsilon\frac{dr}{r}=\infty,
\]
so \(\log|s-\rho_0|\notin W^{1,2}\). Under RH it is smooth. ∎

### Corollary 7 (Riesz fractional derivative detects exactly the zero lines)

Let \(0<\beta<1\), \(1<p<\infty\) with \(\beta p\ge1\). Fix \(\sigma\in(1/2,1)\). For a point \(\gamma\in\mathbb R\) and a cutoff \(\chi\in C_c^\infty(\mathbb R)\) equal to \(1\) near \(\gamma\), the distribution \(D_R^\beta(\chi u_\sigma)\) has a local \(L^p\)-singularity at \(\gamma\) if and only if \(\zeta(\sigma+i\gamma)=0\). More precisely:

- if \(\zeta(\sigma+i\gamma)\ne0\), then \(D_R^\beta(\chi u_\sigma)\) is \(C^\infty\) near \(\gamma\);
- if \(\zeta(\sigma+i\gamma)=0\) of multiplicity \(m\ge1\), then
  \[
  D_R^\beta(\chi u_\sigma)(t)
   =-m\Gamma(\beta)\cos\!\left(\frac{\pi\beta}{2}\right)|t-\gamma|^{-\beta}
     +O(1)_{\rm smooth}
  \tag{3.5}
  \]
  near \(\gamma\), and this is in \(L^p_{\rm loc}\) near \(\gamma\) exactly when
  \(\beta p<1\).

Consequently, for \(\beta p\ge1\), RH is equivalent to the absence of such local singularities for all \(\sigma\in(1/2,1)\).

#### Proof

For a cutoff \(\chi\) as in the statement, split \(\chi=\chi_1+\chi_2\) with \(\chi_1\in C_c^\infty\) equal to \(1\) near \(\gamma\) and supported in a small interval containing no other zero of \(\zeta(\sigma+i\cdot)\) and lying in the analyticity domain of \(\zeta\), and \(\chi_2=\chi-\chi_1\). The term \(\chi_2 u_\sigma\) has no singularity near \(\gamma\), and \(D_R^\beta\) is pseudolocal, so \(D_R^\beta(\chi_2u_\sigma)\) is \(C^\infty\) near \(\gamma\); it therefore suffices to treat \(\chi_1\), for which the argument below applies. If there is no zero, \(\chi_1 u_\sigma\in C_c^\infty\), and \(D_R^\beta(\chi_1 u_\sigma)\) is \(C^\infty\) near \(\gamma\). If there is a zero of multiplicity \(m\), write
\[
\chi_1 u_\sigma=m\chi_1\log|t-\gamma|+\chi_1 v(t),
\]
with \(v\) smooth near \(\gamma\). The first term differs from \(\log|t-\gamma|\) by a smooth term supported away from \(\gamma\); by Proposition 3 and pseudolocality of \(D_R^\beta\), its singular part is (3.5). The second term gives a smooth contribution. The \(L^p\)-alternatives follow since \(\Gamma(\beta)\cos(\pi\beta/2)\ne0\). ∎

### Proposition 8 (critical-line obstruction under RH)

Assume RH. Let \(0<\alpha<1\), \(1<p<\infty\), \(\alpha p\ge1\). Then the function
\[
u_{1/2}(t)=\log|\zeta(\tfrac12+it)|
\]
does **not** belong to \(W^{\alpha,p}_{\rm loc}(\mathbb R)\). Indeed, under RH every nontrivial zero \(\rho=\frac12+i\gamma\) lies on the critical line; near \(t=\gamma\),
\[
u_{1/2}(t)=m\log|t-\gamma|+\text{smooth},
\]
and Lemma 1 gives non-membership since \(\alpha p\ge1\). Nontrivial zeros exist, so \(u_{1/2}\) fails at every one of them.

The same obstruction occurs at the pole \(s=1\), where
\(\zeta(s)\sim(s-1)^{-1}\), so \(\log|\zeta(s)|\sim-\log|s-1|\); this is why \(\sigma=1\) is excluded from Theorems 5 and 6.

**Interpretation.** The correct criterion concerns the open region \(\Re s>1/2\) (or the open strip \(1/2<\Re s<1\)). Requiring fractional smoothness on the *closed* line \(\Re s\ge1/2\), including \(\Re s=1/2\), is incompatible with RH itself. This rules out a common overstrong formulation.

### Proposition 9 (quantitative blow-up near a zero)

Let \(0<\alpha<1\), \(1<p<\infty\) with \(\alpha p>1\). Define
\[
g(x):=\frac12\log(x^2+1),\qquad
C_{\alpha,p}:=\int_{\mathbb R}\int_{\mathbb R}
 \frac{|g(x)-g(y)|^p}{|x-y|^{1+\alpha p}}\,dx\,dy .
\tag{3.6}
\]
Then \(0<C_{\alpha,p}<\infty\). For \(a>0\), put
\[
f_a(t):=\log|t-ia|=\frac12\log(t^2+a^2),
\]
and let \(I\subset\mathbb R\) be any bounded open interval containing \(0\). Then
\[
\boxed{\ \lim_{a\downarrow0}a^{\alpha p-1}\,
 \mathcal E_{\alpha,p}(f_a;I)=C_{\alpha,p}\ }
\tag{3.7}
\]
and hence
\[
|f_a|_{W^{\alpha,p}(I)}
 =C_{\alpha,p}^{1/p}\,a^{-(\alpha p-1)/p}(1+o(1)),
 \qquad a\downarrow0.
\tag{3.8}
\]
At the endpoint \(\alpha p=1\), one has
\(\mathcal E_{\alpha,p}(f_a;I)\asymp \log(1/a)\) as \(a\downarrow0\), so the blow-up is logarithmic.

#### Proof

By scaling, if \(I=(-r,r)\), then with \(t=ax\), \(y=ay\),
\[
\begin{aligned}
\mathcal E_{\alpha,p}(f_a;I)
 &=\int_{-r/a}^{r/a}\int_{-r/a}^{r/a}
 \frac{|g(x)-g(y)|^p}{|x-y|^{1+\alpha p}}\,dx\,dy\; a^{1-\alpha p}.
\end{aligned}
\tag{3.9}
\]
The enlarged square domains increase to \(\mathbb R^2\). Since the integrand is non-negative, monotone convergence gives (3.7) as soon as the integral defining \(C_{\alpha,p}\) is finite.

To see finiteness for \(\alpha p>1\), split the \((x,y)\)-plane into the bounded part, the region where one variable is large and the other bounded, and the region where both variables are large. On the bounded part, \(g\) is smooth with bounded derivative, so the integral is finite by the \(C^1\) argument of §1.2. If \(|x|\) is large and \(|y|\le R\), then
\[
|g(x)-g(y)|\le C_R\log(|x|+2),\qquad |x-y|\asymp |x|,
\]
and
\[
\int_{|x|>R}\frac{\log(|x|+2)^p}{|x|^{1+\alpha p}}\,dx<\infty
\]
because \(\alpha p>1\). Finally, if both variables are large, use \(y=tx\) (or symmetry \(t\in(0,1)\) plus both signs). The radial integral contains
\(\int_{R}^{\infty}x^{-\alpha p}\,dx\), which converges exactly when \(\alpha p>1\), while the angular/slope integral is finite for \(0<\alpha<1\) since near \(t=1\) the numerator is \(O(|1-t|)^p\) and the denominator behaves like \(|1-t|^{1+\alpha p}\), with \(p-1-\alpha p>-1\).

At \(\alpha p=1\), the same radial factor becomes \(\int_R^{1/a} x^{-1} dx=\log(1/a)+O(1)\), while the slope integral is positive and finite; this gives the logarithmic divergence. ∎

### Corollary 10 (blow-up at an off-critical zero)

Let \(\rho=\beta+i\gamma\) be a zero of \(\zeta\) of multiplicity \(m\ge1\), with \(\beta\in(1/2,1)\). Let \(I\) be a small interval around \(0\), and let
\(u_\sigma(t)=\log|\zeta(\sigma+it)|\). Then for \(0<\alpha<1\), \(1<p<\infty\), as \(\sigma\to\beta\),
\[
\mathcal E_{\alpha,p}\big(u_\sigma;\gamma+I\big)
 \sim m^p\,C_{\alpha,p}\,|\sigma-\beta|^{\,1-\alpha p}
 \qquad(\alpha p>1),
\tag{3.10}
\]
so the local fractional Sobolev energy of \(u_\sigma\) blows up like
\(|\sigma-\beta|^{-(\alpha p-1)/p}\) in the norm. At \(\alpha p=1\) the energy grows like a positive multiple of \(\log(1/|\sigma-\beta|)\).

#### Proof

Near \(\rho\),
\[
u_\sigma(\gamma+t)
 =m\log\sqrt{(\sigma-\beta)^2+t^2}+v(\sigma,t)
 =m f_{|\sigma-\beta|}(t)+v(\sigma,t),
\]
where \(v\) is \(C^1\) uniformly for \((\sigma,t)\) in a small neighbourhood of \((\beta,0)\). Therefore
\(|v(\sigma,\cdot)|_{W^{\alpha,p}(\gamma+I)}\le C\) uniformly. By the triangle inequality for the seminorm,
\[
\big|\,|u_\sigma|_{W^{\alpha,p}}-m|f_{|\sigma-\beta|}|_{W^{\alpha,p}}\,\big|
 \le C .
\]
Since \(|f_a|_{W^{\alpha,p}}\to\infty\) by Proposition 9, we get
\(|u_\sigma|_{W}=m|f_a|_{W}(1+o(1))\), which is (3.10). The endpoint \(\alpha p=1\) is analogous. ∎

## 4. Sharpness, counterexamples, and no-go results

### 4.1 Subcritical collapse: fractional Sobolev regularity cannot see zeros when \(\alpha p<n\)

In one dimension, if \(\alpha p<1\), then by Lemma 1 a logarithmic singularity belongs to \(W^{\alpha,p}_{\rm loc}\). Since zeros of \(\zeta\) are discrete, every compact interval contains only finitely many zeros. Hence for **every** \(\sigma\in(1/2,1)\), even if the vertical line \(\Re s=\sigma\) contains one or infinitely many zeros, one has
\[
u_\sigma\in W^{\alpha,p}_{\rm loc}(\mathbb R)
\qquad\text{whenever }\alpha p<1.
\tag{4.1}
\]
The set \(\mathcal B_{\alpha,p}\) is therefore always empty in the subcritical range; the condition at \(\alpha p<1\) cannot distinguish RH from any off-line zero configuration. Similarly, in the two-dimensional strip, Lemma 1 gives
\[
\log|\zeta|\in W^{\alpha,p}_{\rm loc}(\Omega)
\quad\text{for every }\alpha p<2
\tag{4.2}
\]
unconditionally (zeros are isolated). Again the criterion is vacuous below the critical exponent.

At the threshold \(\alpha p=1\) (one-dimensional lines) or \(\alpha p=2\) (two-dimensional strip), logarithmic singularities fail logarithmically; so the endpoint must be included. This is the sharpness of Theorems 5 and 6.

### 4.2 The fractional Laplacian below its \(L^p\) threshold is blind

By Corollary 4, if \(\beta p<1\), then at every simple (or multiple) zero on a line,
\[
|t-\gamma|^{-\beta}\in L^p_{\rm loc}
\quad\Longleftrightarrow\quad \beta p<1,
\]
so \(D_R^\beta u_\sigma\) is locally \(L^p\) even when the line contains zeros. Thus no \(L^p\) criterion based on a Riesz derivative of order \(\beta<1/p\) can detect zero abscissae. At \(\beta p\ge1\), (3.5) detects them; the threshold is sharp.

### 4.3 Counterexample to finite-line or finite-height certification

The criteria of Theorem 5 require all \(\sigma\in(1/2,1)\) (or all of \(\Omega\) in Theorem 6). No finite sample can replace this without additional global arithmetic input. A concrete model shows the logical obstruction.

Fix finitely many vertical lines \(\sigma_1,\dots,\sigma_N\in(1/2,1)\) and \(T>0\). Choose
\[
\beta_0\in(1/2,1)\setminus\{\sigma_1,\dots,\sigma_N\},\qquad M>T,
\]
and define the real symmetric polynomials
\[
P_0(s)=\left(s-\frac12\right)^2+1,
\qquad
P_1(s)=\big((s-\beta_0)^2+M^2\big)
       \big((s-(1-\beta_0))^2+M^2\big).
\tag{4.3}
\]
Both are symmetric under \(s\mapsto1-s\) and conjugation. The zeros of \(P_0\) are \(\frac12\pm i\), all on \(\Re s=\frac12\). The zeros of \(P_1\) are
\[
\beta_0\pm iM,\qquad 1-\beta_0\pm iM,
\]
so \(P_1\) has zeros off the critical line. Yet on each line \(\Re s=\sigma_j\), neither polynomial has a zero, so both
\(\log|P_0(\sigma_j+it)|\) and \(\log|P_1(\sigma_j+it)|\) are real analytic in \(t\in\mathbb R\) and belong to every local Sobolev space. If one only checks the compact time window \(|t|\le T\), the singularities of \(P_1\) at \(t=\pm M\) still lie outside the window even if one additionally examines the line \(\operatorname{Re}s=\beta_0\).

This model is not \(\zeta\), and it does **not** contradict the exact equivalence for actual \(\zeta\). It proves that a method based solely on Sobolev regularity on finitely many vertical lines or a bounded time window cannot by itself be a proof of RH across analytic functions: the same finite regularity data are compatible with off-critical zeros placed elsewhere. To prove RH for \(\zeta\), global arithmetic/analytic information about all zeros is unavoidable.

### 4.4 No-go against a naive smoothness statement on the closed half-plane

Proposition 8 shows that under RH, \(u_{1/2}(t)=\log|\zeta(1/2+it)|\) *must* fail \(W^{\alpha,p}_{\rm loc}\) at every zero ordinate when \(\alpha p\ge1\). Thus any proposed criterion of the form
\[
\text{“}\log|\zeta(\sigma+it)|\in W^{\alpha,p}_{\rm loc}
\text{ for all }\sigma\ge1/2\text{”}
\]
is false under RH. One must stop at \(\sigma>1/2\), or keep a critical boundary where singularities are allowed. This is an exact obstruction to overstrong fractional regularity claims.

### 4.5 What fractional calculus does and does not contribute here

The positive content is exact:

- fractional Sobolev regularity provides a sharp threshold \(\alpha p=n\) separating smooth and logarithmic singularities;
- the whole-line Riesz derivative provides the exact local formula
  \(D_R^\beta\log|t|=-\Gamma(\beta)\cos(\pi\beta/2)|t|^{-\beta}\);
- these yield exact equivalences (Theorems 5, 6, Corollary 7) and the exact blow-up rate (Proposition 9).

The limitation is equally exact:

- below the threshold, fractional regularity is blind to zeros and the criterion collapses;
- the criterion is global in the complex argument, so finite-line or finite-height data are insufficient (§4.3);
- the critical line itself violates the regularity condition under RH, so including it is impossible;
- the equivalence does not by itself prove RH or provide an independent route to the critical line; it reformulates the zero-free statement in the language of fractional Sobolev spaces. RH remains an open hypothesis.

## 5. Numerical verification

The script `source_verify_m7.py` performs independent numerical checks of the analytic formulas; its output is saved in `source_verify_m7_output.txt`. It checks:

1. The evaluation (2.8)–(2.9) of
   \(J(\beta)=-\int_{\mathbb R}\log|t|\,|1-t|^{-1-\beta}\,dt\)
   against \(-\pi\cot(\pi\beta/2)/\beta\), and
   \(C_{1,\beta/2}J(\beta)\) against
   \(-\Gamma(\beta)\cos(\pi\beta/2)\) at several \(\beta\in(0,1)\).
2. The exact one-dimensional double-integral reduction
   \[
   \int_0^R\int_0^R
   \frac{|\log x-\log y|^p}{|x-y|^{1+\alpha p}}\,dx\,dy
   =2\left(\int_0^R x^{-\alpha p}\,dx\right)
     \left(\int_0^1\frac{|\log\rho|^p}{(1-\rho)^{1+\alpha p}}\,d\rho\right),
   \tag{5.1}
   \]
   and the resulting transition at \(\alpha p=1\).
3. The quantitative blow-up (3.7) for \(f_a(t)=\log|t-ia|\) at \(\alpha=0.8\), \(p=3\) (\(\alpha p=2.4>1\)): numerical energies at \(a=0.05,0.02,0.01,0.005\) agree with the predicted exponent
   \(1-\alpha p=-1.4\).

These computations are corroboration only; every threshold used in the proofs above is established analytically.

## 6. Open points

1. **Higher-order and Besov refinements.** We treated \(0<\alpha<1\). Higher-order fractional Sobolev spaces \(W^{\alpha,p}\) (\(\alpha\ge1\)) and Besov spaces \(B^{s}_{p,q}\) may give finer endpoint information (logarithmic corrections at \(\alpha p=n\)); whether they yield useful zero-free-region criteria beyond reformulation is open.
2. **Quantitative zero-free regions.** Proposition 9 gives the local blow-up at a zero when one already locates its real part. A converse estimate with uniform constants from bounds on \(\mathcal E_{\alpha,p}(u_\sigma;\cdot)\) to explicit zero-free regions (with numerical dependence on height) was not attempted and is not claimed.
3. **Global zero-sum identities for fractional Riesz operators.** We provided the exact local singularity formula (2.3) and local criteria; a globally convergent fractional-Laplacian representation of \(\log|\xi|\) summed over all zeros under explicit truncation/subtraction conventions is a separate problem and is not needed for the results here.
4. **RH itself.** None of the results proves RH. The exact equivalences are of logical value and obstructions; they do not make the critical-line problem computationally finite or easy.

## References

See `references_source_m7.md` for the separated list of external background, prior project inputs, and results proved here.
