# Fractional Sobolev thresholds and positivity obstructions in the Riemann–Weil explicit formula

## 0. Scope, conventions, and summary

This report studies what fractional Sobolev/calculus notions actually contribute to the Riemann–Weil explicit formula and to Weil positivity. It does **not** claim a proof of RH. All conditional statements are explicitly labelled.

### Fourier and branch conventions

For a function $f\in L^1(\mathbb R)$ we use
\[
 \widehat f(\xi)=\int_{\mathbb R} f(x)e^{-ix\xi}\,dx,
 \qquad
 f(x)=\frac1{2\pi}\int_{\mathbb R}\widehat f(\xi)e^{ix\xi}\,d\xi
\]
when the inversion hypotheses hold. For even real $f$ this gives $\widehat f(-z)=\widehat f(z)$ and an entire extension
\[
 \widehat f(z)=\int_{\mathbb R}f(x)e^{-izx}\,dx
\]
whenever $f$ is compactly supported or decays sufficiently fast. All square roots are positive real square roots of positive quantities. Fractional Bessel powers are defined by the real positive Fourier multiplier
\[
 \Lambda^s u=(1-\Delta)^{s/2}u,\qquad
 \widehat{\Lambda^s u}(\xi)=(1+\xi^2)^{s/2}\widehat u(\xi).
\]
No complex branch is involved. For $0<s<1$ we use the standard Bessel-potential Sobolev space
\[
 H^s(\mathbb R)=\left\{u\in L^2(\mathbb R):
   \int_{\mathbb R}(1+\xi^2)^s|\widehat u(\xi)|^2\,d\xi<\infty\right\},
\]
and for general $s\ge 0$ the same definition. When $0<s<1$, the norm is equivalent to $\bigl(\|u\|_{L^2}^2+[u]_{H^s}^2\bigr)^{1/2}$ with homogeneous Slobodeckij seminorm
\[
 [u]_{H^s}^2=\int_{\mathbb R}\int_{\mathbb R}
   \frac{|u(x)-u(y)|^2}{|x-y|^{1+2s}}\,dx\,dy .
\]
Here $x$ is the logarithmic prime variable ($x=\log n$), $t$ or $z$ is the Fourier/spectral variable ($z=(\rho-\tfrac12)/i$ at a zeta zero), and $s,a$ are dimensionless exponents. No physical dimension is attached to $x$, $t$, or $\Lambda(n)/\sqrt n$.

We denote the nontrivial zeros of $\zeta$ by $\rho=\beta+i\gamma$, counted with multiplicity, and set
\[
 z_\rho=\frac{\rho-\tfrac12}{i}=-i\Bigl(\rho-\frac12\Bigr)
       =\gamma+i\Bigl(\frac12-\beta\Bigr).
\]
Thus RH is the assertion $\operatorname{Im}z_\rho=0$ for every nontrivial zero.

The main conclusions are:

1. For compactly supported even test functions $g$ in the logarithmic variable, the separated Riemann–Weil identity has a canonical continuous extension to $H^s$ for $s>1/2$. At $s=1/2$ and below, the prime evaluation functional is unbounded on supports with $L>\log 2$ (Theorem 2.3(2)); an explicit compactly supported even function in $H^{1/2}$ with singularities at $\pm\log 2$ gives a counterexample.
2. If compact support is replaced by exponential decay of the analytic strip width $a$, the prime tail and the boundary terms converge exactly for $a>1/2$. The value $a=1/2$ is sharp and gives simultaneous boundary and prime divergence.
3. No unweighted global Sobolev scale $H^s(\mathbb R)$, for any finite $s$, controls the prime functional: translations to infinity carry fixed $H^s$ norm but pair against an exponentially growing prime measure. Even a single function in $\bigcap_{s\ge0}H^s(\mathbb R)$ can have divergent prime series.
4. Fractional Bessel integration by parts gives an exact $L^2$ representation of the pairing with a finite atomic measure precisely for $s>1/2$, with logarithmic divergence at $s=1/2$. This is the analytic obstruction behind (1).
5. Classical Weil positivity is equivalent to RH. In fractional Sobolev form it is well defined only for $s>1/2$ (or in the exponential class $a>1/2$), and then it is merely the continuous extension of the classical smooth criterion, not a weaker finite-order criterion. Positivity at or below $s=1/2$ cannot even be stated as a bounded quadratic form.

## 1. The Riemann–Weil explicit formula

Let $\xi(s)=\frac12s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)$ and $\Xi(z)=\xi(\frac12+iz)=\xi(\frac12-iz)$. Then $\Xi$ is entire and even, and its zeros are exactly $z_\rho=(\rho-\frac12)/i$ for nontrivial zeros $\rho$ of $\zeta$. The trivial zeros of $\zeta$ correspond to $z=i(2n+\tfrac12)$ for $n\ge1$, the first at $2.5i$.

### Theorem 1.1 (Riemann–Weil explicit formula; classical)

Let $R>1/2$ and $R<5/2$. Suppose $h$ is real and even, holomorphic in $|\operatorname{Im}z|<R$, and has sufficient decay on horizontal lines (for example, $h(x+iy)$ is a Schwartz function uniformly for $|y|\le R$). Put
\[
 \widehat h(x)=\int_{\mathbb R}h(t)e^{-itx}\,dt ,
\]
where the transform is the restriction to real $x$ of the entire Fourier transform. Then the sum over zeros converges absolutely, and
\[
 \sum_{\rho}h(z_\rho)
 =
 h\!\left(\frac{i}{2}\right)+h\!\left(-\frac{i}{2}\right)
 -\frac{\log\pi}{2\pi}\,\widehat h(0)
 +\frac{1}{2\pi}\int_{\mathbb R}h(t)\,
   \operatorname{Re}\psi\!\left(\frac14+\frac{it}{2}\right)\,dt
 -\frac{1}{2\pi}\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}
   \bigl[\widehat h(\log n)+\widehat h(-\log n)\bigr].
 \tag{1.1}
\]
Here $\psi=\Gamma'/\Gamma$ is the digamma function and $\Lambda$ is the von Mangoldt function.

#### Proof (contour derivation)

Set $F(s)=\xi'(s)/\xi(s)$ and integrate
\[
 \frac1{2\pi i}\oint_{\mathcal R_T}h(z)\frac{\Xi'(z)}{\Xi(z)}\,dz
\]
over the counterclockwise rectangle $|x|\le T$, $|y|\le R$, where $h$ is represented by $z=x+iy$. For $1/2<R<5/2$ this rectangle contains all zeros $z_\rho$ with $|\operatorname{Re}z_\rho|\le T$, and no trivial zeros. The vertical edges vanish as $T\to\infty$. On the bottom $z=x-iR$ we have $s=\frac12+R+ix$, while on the top $z=x+iR$ we have $s=\frac12-R+ix$. Thus, after the substitution $s=\frac12+iz$ and using $\Xi'(z)\,dz=\xi'(s)\,ds$,
\[
 \sum_{\rho}h(z_\rho)
 =
 \lim_{T\to\infty}\frac1{2\pi i}
 \int_{c_+ -iT}^{c_+ +iT}h\!\left(\frac{s-\frac12}{i}\right)\frac{\xi'}{\xi}(s)\,ds
 +
 \lim_{T\to\infty}\frac1{2\pi i}
 \int_{c_- +iT}^{c_- -iT}h\!\left(\frac{s-\frac12}{i}\right)\frac{\xi'}{\xi}(s)\,ds
 \tag{1.2}
\]
with $c_+=R+\frac12>1$ and $c_-=\frac12-R<0$. Since $\xi(s)=\xi(1-s)$ gives $\xi'/\xi(s)=-\xi'/\xi(1-s)$ and since $h$ is even, the substitution $u=1-s$ shows that the top integral equals the bottom integral. Hence the right-hand side is twice the bottom contribution. On $\operatorname{Re}s=c_+>1$,
\[
 \frac{\xi'}{\xi}(s)
 =\frac1s+\frac1{s-1}-\frac12\log\pi
  +\frac12\psi\!\left(\frac{s}{2}\right)
  -\sum_{n\ge2}\frac{\Lambda(n)}{n^s}.
 \tag{1.3}
\]
We insert (1.3) into the bottom integral. When shifting the contour from $\operatorname{Re}s>1$ to $\operatorname{Re}s=1/2$, only the pole at $s=1$ (i.e. $z=-i/2$) is crossed; the point $s=0$ lies to the left of the new line and is not crossed. The pole at $s=1$ contributes $h(-i/2)\cdot2$ after the factor $2$ (and evenness gives $2h(-i/2)=h(i/2)+h(-i/2)$). On $\operatorname{Re}s=1/2$ the real part of
$\frac1s+\frac1{s-1}+\frac12\psi(s/2)$ is $\frac12\operatorname{Re}\psi(\frac14+\frac{it}{2})$, because the rational part has zero real part there. The constant $-\frac12\log\pi$ gives $-\frac{\log\pi}{2\pi}\widehat h(0)$. Termwise, for $n\ge2$, shifting the line and using $s=\frac12+iz$,
\[
 \frac1{2\pi i}\int_{c_+ -i\infty}^{c_+ +i\infty}
 h\!\left(\frac{s-\frac12}{i}\right)n^{-s}\,ds
 =\frac{1}{2\pi\sqrt n}\,\widehat h(\log n).
\]
Both the bottom and the doubled top contribution therefore give the factor $1/\pi=2\cdot1/(2\pi)$ in the displayed formula, and the sum of $\widehat h(\log n)+\widehat h(-\log n)$ appears symmetrically. The decay assumptions justify the contour shifts and termwise passage. This proves (1.1). $\square$

### Remark 1.2 (the $g$-variable form)

Let $g\in C_c^\infty(\mathbb R)$ be real and even and put $h=\widehat g$. Then $h$ is Schwartz and even, hence satisfies Theorem 1.1 for every $R<5/2$; moreover $\widehat h=2\pi g$ by Fourier inversion, and
\[
 h\!\left(\frac{i}{2}\right)+h\!\left(-\frac{i}{2}\right)
 =\int_{\mathbb R}g(x)(e^{x/2}+e^{-x/2})\,dx
 =2\int_{\mathbb R}g(x)\cosh(x/2)\,dx.
\]
Defining
\[
 \mathcal Q(g):=
 2\int_{\mathbb R}\cosh(x/2)g(x)\,dx
 -g(0)\log\pi
 +\frac1{2\pi}\int_{\mathbb R}\widehat g(t)
   \operatorname{Re}\psi\!\left(\frac14+\frac{it}{2}\right)\,dt
 -\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}
   \bigl[g(\log n)+g(-\log n)\bigr],
 \tag{1.4}
\]
formula (1.1) becomes
\[
 \sum_{\rho}\widehat g(z_\rho)=\mathcal Q(g).
 \tag{1.5}
\]
For even $g$ this also reads
\[
 \sum_{\rho}\widehat g(z_\rho)=
 2\int_{\mathbb R}\cosh(x/2)g(x)\,dx-g(0)\log\pi
 +\frac1{2\pi}\int_{\mathbb R}\widehat g(t)
  \operatorname{Re}\psi\!\left(\frac14+\frac{it}{2}\right)\,dt
 -2\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}g(\log n).
 \tag{1.6}
\]
The prime measure appearing here is
\[
 P=\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}
   \bigl(\delta_{\log n}+\delta_{-\log n}\bigr),
 \qquad
 \langle P,g\rangle
 =\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}
  \bigl[g(\log n)+g(-\log n)\bigr].
 \tag{1.7}
\]

## 2. The two sharp thresholds

### 2.1 Local Sobolev threshold: compact support

We first record the elementary point-evaluation fact.

#### Lemma 2.1 (point trace threshold)

For $s>1/2$, the evaluation $u\mapsto u(x_0)$ is continuous on $H^s(\mathbb R)$, with
\[
 |u(x_0)|\le C_s\|u\|_{H^s(\mathbb R)}.
\]
For $s\le1/2$ it is not continuous. Equivalently, the Dirac distribution $\delta_{x_0}$ belongs to $H^{-s}(\mathbb R)$ if and only if $s>1/2$.

Indeed, $\widehat{\delta_{x_0}}(\xi)=e^{-ix_0\xi}$, so
\[
 \|\delta_{x_0}\|_{H^{-s}}^2
 =\frac{1}{2\pi}\int_{\mathbb R}(1+\xi^2)^{-s}\,d\xi<\infty
 \quad\Longleftrightarrow\quad 2s>1.
\]
The embedding for $s>1/2$ is the one-dimensional Sobolev embedding $H^s(\mathbb R)\hookrightarrow C_0$, and follows from this duality.

#### Lemma 2.2 (sampling at zeta zeros)

Let $s>1/2$ and let $g\in H^s(\mathbb R)$ have support in a fixed interval $[-L,L]$. Put $G(z)=\widehat g(z)=\int_{\mathbb R}g(x)e^{-izx}\,dx$. Then
\[
 \sum_{\rho}|G(z_\rho)|
 \le C_{s,L}\,\|g\|_{H^s(\mathbb R)} ,
 \tag{2.1}
\]
where the sum is over all nontrivial zeros counted with multiplicity. In particular, the zero sum in (1.5) is absolutely convergent.

#### Proof

This is where the exponent $1/2$ comes from. Choose $r_0>0$ so small that $|\operatorname{Im}z_\rho|+r_0<3/5$ for every zero (all zeros satisfy $0<\operatorname{Re}\rho<1$, hence $|\operatorname{Im}z_\rho|<1/2$). Write $z_\rho=\gamma_\rho+i\eta_\rho$. Since $G$ is entire, the mean-value inequality for the subharmonic function $|G|^2$ gives
\[
 |G(z_\rho)|^2
 \le \frac{1}{\pi r_0^2}\int_{|w-z_\rho|\le r_0}|G(w)|^2\,dA(w).
 \tag{2.2}
\]
Partition the real axis into intervals $I_k=[k-\frac12,k+\frac12)$. By the classical Riemann–von Mangoldt zero count, the number $M_k$ of zeros with $\gamma_\rho\in I_k$ satisfies
\[
 M_k\le C\log(2+|k|).
 \tag{2.3}
\]
Putting
\[
 A_k=\int_{k-2}^{k+2}\int_{-3/5}^{3/5}|G(u+iv)|^2\,dv\,du,
\]
(2.2) gives, after summing over the zeros in $I_k$,
\[
 \sum_{\gamma_\rho\in I_k}|G(z_\rho)|^2\le C M_k A_k.
\]
By Cauchy–Schwarz inside the block and again over $k$,
\[
 \sum_{\rho}|G(z_\rho)|
 \le C\sum_k M_k^{1/2}(M_kA_k)^{1/2}
 =C\sum_k M_k A_k^{1/2}
 \le C\sum_k \log(2+|k|)\,A_k^{1/2}.
 \tag{2.4}
\]
On each horizontal line $v$ fixed, $G(u+iv)$ is the Fourier transform of $x\mapsto g(x)e^{vx}$ (with the sign convention absorbed). Since $g$ is supported in $[-L,L]$,
\[
 \int_{\mathbb R}(1+u^2)^s|G(u+iv)|^2\,du
 \le C_s e^{C|v|L}\|g\|_{H^s}^2
 \tag{2.5}
\]
uniformly for $|v|\le3/5$ (multiplication by $e^{vx}$ is bounded on $H^s$ for compactly supported functions). Consequently
\[
 \sum_k(1+k^2)^s A_k\le C\|g\|_{H^s}^2.
 \tag{2.6}
\]
Now apply Cauchy–Schwarz to the last sum in (2.4):
\[
 \sum_k\log(2+|k|)A_k^{1/2}
 =
 \sum_k
 \left[\frac{\log(2+|k|)}{(1+k^2)^{s/2}}\right]
 \left[(1+k^2)^{s/2}A_k^{1/2}\right]
 \le C_s\|g\|_{H^s},
\]
because
\[
 \sum_{k\in\mathbb Z}\frac{\log^2(2+|k|)}{(1+k^2)^s}<\infty
 \quad\Longleftrightarrow\quad s>\frac12 .
 \tag{2.7}
\]
This proves (2.1). $\square$

#### Theorem 2.3 (compact-support extension and sharp Sobolev threshold)

Fix $L>0$ and let $H^s_{0,e}((-L,L))$ denote the even real subspace of functions in $H^s(\mathbb R)$ supported in $[-L,L]$ (defined as the closure of even $C_c^\infty$ functions).

1. If $s>1/2$, then for every $g\in H^s_{0,e}((-L,L))$, all terms in (1.4) are well defined and absolutely convergent, the zero sum is absolutely convergent, and identity (1.5) holds.
2. If $0<s\le1/2$, the prime term $\langle P,g\rangle$ cannot be defined as a finite continuous functional on $H^s_{0,e}((-L,L))$ when $L>\log2$. More precisely, for every $s\le1/2$ there is an even compactly supported function $g_0\in H^s(\mathbb R)$ which is unbounded at both $\pm\log2$, while the prime sum has only the $\pm\log2$ contributions and diverges.

#### Proof of (1)

Let $g_k\in C_c^\infty(\mathbb R)$ be even, supported in $[-L-1,L+1]$, and converging to $g$ in $H^s(\mathbb R)$. For each $g_k$, identity (1.5) holds by Theorem 1.1. We pass to the limit term by term.

* The boundary term converges because $[ -L-1,L+1]$ is compact and $g_k\to g$ in $L^2$.
* Only finitely many primes satisfy $|\log n|\le L+1$, and $g_k(\pm\log n)\to g(\pm\log n)$ by Lemma 2.1.
* For the archimedean term, $\operatorname{Re}\psi(\frac14+it/2)=O(\log(2+|t|))$ as $|t|\to\infty$. Hence Cauchy–Schwarz gives
  \[
  \int_{\mathbb R}|\widehat g_k(t)-\widehat g_\ell(t)|\,|\operatorname{Re}\psi(\tfrac14+\tfrac{it}{2})|\,dt
  \le C_s\|g_k-g_\ell\|_{H^s},
  \]
  because $(1+t^2)^{-s}\log^2(2+|t|)$ is integrable for $s>1/2$.
* The zero terms converge by Lemma 2.2 applied to $g_k-g_\ell$.

Thus all terms are Cauchy in $k$, and the identity extends to $g$. The absolute convergence is (2.1). $\square$

#### Proof of (2): the critical function $\log\log$

We first construct a compactly supported even function in $H^{1/2}$ which is unbounded at the origin. Let $\chi\in C_c^\infty(\mathbb R)$ be even, $0\le\chi\le1$, $\chi=1$ on $[-1/4,1/4]$, and $\operatorname{supp}\chi\subset[-1/2,1/2]$. For $0<|x|<1/2$ put
\[
 \Phi(x)=\chi(x)\log\log\frac{e^2}{|x|}
 \tag{2.8}
\]
and define $\Phi(0)=+\infty$ (the value at a single point does not affect the $L^2$ class; it records the singularity). On $(-1/4,1/4)$ the function is $f(r)=\log\log(e^2/r)$ with $r=|x|$.

We verify $\Phi\in H^{1/2}(\mathbb R)$. Finiteness of the $L^2$ norm follows from
\[
 \int_0^{1/4}\left(\log\log\frac{e^2}{r}\right)^2dr<\infty .
\]
For the Slobodeckij seminorm we use the dyadic annuli
\[
 A_j=\{2^{-(j+1)}<|x|\le2^{-j}\},\qquad j\ge2.
\]
On $A_j$ we have $r\asymp2^{-j}$ and
\[
 |f'(r)|=\frac{1}{r\log(e^2/r)}\le \frac{C}{r(j+2)}.
 \tag{2.9}
\]
If $x,y\in A_j$ (or in two adjacent annuli), then $|x|,|y|\asymp2^{-j}$; applying the mean-value theorem on radii gives
\[
 |f(|x|)-f(|y|)|\le \frac{C}{2^{-j}(j+2)}\,|x-y|.
\]
Hence the corresponding double integral is at most
\[
 \frac{C}{2^{-2j}(j+2)^2}\int_{A_j\times A_j}dx\,dy
 \asymp \frac{1}{(j+2)^2},
\]
whose sum over $j$ is finite. If $|x|\in A_j$ and $|y|\in A_k$ with $k\ge j+3$, then $|x-y|\ge 2^{-j}/4$ and
\[
 |f(|x|)-f(|y|)|\le C\log\frac{k+2}{j+2}.
\]
The product of the two annulus measures is $\asymp 2^{-j}2^{-k}$, so these pairs contribute at most
\[
 C\sum_{j\ge2}\sum_{k\ge j+3}
   \log^2\!\left(\frac{k+2}{j+2}\right)2^{j-k}
 =:C\sum_{j,m}\log^2\!\left(1+\frac{m}{j+2}\right)2^{-m}.
 \tag{2.10}
\]
For fixed $m\ge1$, splitting $j\le m$ and $j>m$ yields
\[
 \sum_{j\ge2}\log^2\!\left(1+\frac{m}{j+2}\right)
 \le Cm\log^2(m+2)+Cm,
\]
and therefore the double sum in (2.10) converges because $\sum_m m\log^2(m+2)2^{-m}<\infty$. Pairs on opposite sides of the origin satisfy the same bounds since $|x-y|\ge\max(|x|,|y|)$, and away from the origin $\Phi$ is smooth with compact support. Thus $\Phi\in H^{1/2}(\mathbb R)$.

Now choose $x_0=\log2$ and a smooth even cutoff $\eta_0$ supported in $[-\delta,\delta]$ with $\eta_0(0)=1$, where $0<\delta<\min(\tfrac15,L-\log2)$; this is possible for every $L>\log2$. Put
\[
 g_0(x)=\eta_0(x-x_0)\log\log\frac{e^2}{|x-x_0|}
      +\eta_0(x+x_0)\log\log\frac{e^2}{|x+x_0|},
\]
with support inside $(\log2-\delta,\log2+\delta)\cup(-\log2-\delta,-\log2+\delta)\subset(-L,L)$. Since $\delta\le1/5<\log3-\log2$ (as $\log3\approx1.099$ and $\log2\approx0.693$), the only points $\pm\log n$ inside the supports are $\pm\log2$. Translating $\Phi$ preserves $H^{1/2}$, so $g_0\in H^{1/2}$ (and hence in $H^s$ for every $s\le1/2$). At $x=\log2$ and at $x=-\log2$ the displayed function tends to $+\infty$.

If $s\le1/2$, the restriction of the prime functional to this support reduces to
\[
 \langle P,g\rangle
 =\frac{\Lambda(2)}{\sqrt2}\bigl[g(\log2)+g(-\log2)\bigr]
 =\frac{\log2}{\sqrt2}\,\bigl[g(\log2)+g(-\log2)\bigr],
\]
since $\Lambda(2)=\log2$.
For $g=g_0$ this is $+\infty$. More importantly, if the prime functional were continuous on this closed subspace of $H^s$, then the point evaluation at $\log2$ would be continuous on $H^s$, contradicting Lemma 2.1. This proves the critical and subcritical failure. $\square$

### 2.2 The exponential-strip threshold

The compact-support class avoids the tail of the prime measure. If one allows noncompact test functions in the logarithmic variable, the classical contour analyticity condition on $h$ translates into exponential decay of $g=\widehat h/(2\pi)$. This yields a second sharp threshold at $a=1/2$.

For $a>0$ define the smooth even function
\[
 g_a(x)=e^{-a\sqrt{1+x^2}}.
 \tag{2.11}
\]
Then $g_a\in H^s(\mathbb R)$ for every $s\ge0$ (all derivatives decay exponentially), and $g_a(\pm\log n)\sim e^{-a\log n}=n^{-a}$ up to a relative factor $1+O(1/\log n)$.

#### Theorem 2.4 (exponential tail threshold and equality case)

Let $g$ be even, real, and assume that for some $a>1/2$ and $s>1/2$ it belongs to $H^s(\mathbb R)$ and all its derivatives satisfy $|g^{(k)}(x)|\le C_k e^{-a|x|}$. Then the extension $\widehat g(z)$ of the Fourier transform is holomorphic in the strip $|\operatorname{Im}z|<a$ (it is not entire in general), the boundary terms $\widehat g(\pm i/2)$ and the prime series converge absolutely, the zero sum converges absolutely, and identity (1.5) holds.

The exponent $a>1/2$ is sharp. For $g=g_a$:

* If $a>1/2$, the comparison series $\sum_{n\ge2}\Lambda(n)n^{-1/2-a}$ converges absolutely (the prime series of (1.5) has terms $2\Lambda(n)n^{-1/2}g_a(\log n)$ with $g_a(\log n)=n^{-a}(1+O(1/\log n))$ and is comparable to it), and all terms in (1.5) are finite.
* If $0<a\le1/2$, the prime series diverges to $+\infty$ and the boundary integral
  \[
  \widehat g_a(i/2)=\int_{\mathbb R}g_a(x)e^{x/2}\,dx
  \]
  diverges at $+\infty$ as well (and, by evenness, $\widehat g_a(-i/2)=\int_{\mathbb R}g_a(x)e^{-x/2}\,dx$ diverges at $-\infty$).

#### Proof

If $|g(x)|\le Ce^{-a|x|}$, then for $z=t+iv$,
\[
 |\widehat g(t+iv)|
 \le \int_{\mathbb R}Ce^{-a|x|}|e^{-izx}|\,dx
 =C\int_{\mathbb R}e^{-(a-|v|)|x|}\,dx<\infty
 \qquad(|v|<a),
\]
so $\widehat g$ is holomorphic in the strip $|\operatorname{Im}z|<a$. Since $a>1/2$, the points $\pm i/2$ and all values at zero ordinates lie inside the allowed strip region. The boundary terms are bounded because $e^{|x|/2}|g(x)|\le Ce^{-(a-1/2)|x|}$. The prime term is dominated by
\[
 \sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}\,e^{-a\log n}(1+o(1))
 =\sum_{n\ge2}\frac{\Lambda(n)}{n^{1/2+a}}(1+o(1)),
\]
which converges absolutely for $1/2+a>1$. The archimedean term converges by the weighted $L^2$ estimate on horizontal lines and $s>1/2$ exactly as in the proof of Theorem 2.3. For fixed $|v|<a$, the derivatives of $g(x)e^{vx}$ still decay exponentially, so $g(x)e^{vx}\in H^s$; the zero sum therefore converges by the mean-value/sampling argument of Lemma 2.2, run with the strip $|v|\le a'$ and $r_0<a'-1/2$ for some $a'\in(1/2,a)$ (with a constant depending on $g$). Approximation by compactly supported cutoffs and dominated convergence gives (1.5).

For $g_a$ and $a\le1/2$, positivity of the coefficients shows that the prime series is
\[
 \sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}
  \bigl[g_a(\log n)+g_a(-\log n)\bigr]
 \asymp \sum_{n\ge2}\frac{\Lambda(n)}{n^{1/2+a}},
\]
which diverges for $1/2+a\le1$. Indeed, for $\sigma>1$, $-\zeta'(\sigma)/\zeta(\sigma)=\sum_{n\ge2}\Lambda(n)n^{-\sigma}$ has a pole at $\sigma=1$ with positive divergence; monotonicity of the positive partial sums forces divergence at $\sigma=1$ and a fortiori for $\sigma<1$. At $a=1/2$, $\sum_{n\le N}\Lambda(n)/n\sim\log N$. Independently, near $x\to+\infty$, $g_a(x)\sim e^{-ax}$ and hence
\[
 \int_0^R g_a(x)e^{x/2}\,dx
 \sim \int_0^R e^{-(a-1/2)x}\,dx
\]
converges if $a>1/2$ and diverges if $a\le1/2$. Thus both the boundary term and the prime term fail at the exact boundary $a=1/2$. $\square$

### 2.3 No unweighted global Sobolev scale can work

The failure above is not repaired by increasing Sobolev regularity.

#### Theorem 2.5 (global no-go)

Let $P$ be the prime measure (1.7). For every finite $s\ge0$:

1. $P$ cannot be extended to a continuous linear functional on $H^s(\mathbb R)$.
2. There exists a single even real function $g\in\bigcap_{t\ge0}H^t(\mathbb R)$ for which the prime series in (1.7) diverges.

#### Proof

For (1), fix a nonzero even $\varphi\in C_c^\infty(\mathbb R)$ supported in $[-1/2,1/2]$, nonnegative, with $\int\varphi=1$. Put
\[
 g_X(x)=\varphi(x-X)+\varphi(x+X),\qquad X\ge1.
\]
Translation is an isometry of $H^s$, and for large $X$ the two supports are disjoint, so $\|g_X\|_{H^s}\le2\|\varphi\|_{H^s}$ uniformly in $X$. Choose a fixed interval $[a,b]\subset(-1/2,1/2)$ and $c_0>0$ such that $\varphi\ge c_0$ on $[a,b]$. Then
\[
 \langle P,g_X\rangle
 \ge c_0\sum_{e^{X+a}\le n\le e^{X+b}}\frac{\Lambda(n)}{\sqrt n}.
\]
By the prime number theorem (or even Chebyshev estimates and partial summation), this sum is asymptotic to
\[
 \int_{e^{X+a}}^{e^{X+b}}t^{-1/2}\,d\psi(t)
 \sim \int_{e^{X+a}}^{e^{X+b}}t^{-1/2}\,dt
 =2(e^{(X+b)/2}-e^{(X+a)/2})
 =c_{a,b}\,e^{X/2}\longrightarrow+\infty .
\]
Thus $P$ is unbounded on the unit ball of $H^s$ for every $s$.

For (2), take $g_0(x)=(1+x^2)^{-1}$. Because $\widehat g_0(\xi)=\pi e^{-|\xi|}$, one has
\[
 \|g_0\|_{H^s}^2
 =\frac1{2\pi}\int_{\mathbb R}(1+\xi^2)^s\pi^2e^{-2|\xi|}\,d\xi<\infty
 \qquad\text{for every }s\ge0.
\]
Thus $g_0\in\bigcap_{s\ge0}H^s(\mathbb R)$. But $g_0(\log n)\sim(\log n)^{-2}$, so by the prime number theorem and partial summation,
\[
 \sum_{n\le N}\frac{\Lambda(n)}{\sqrt n\,(\log n)^2}
 \sim \int_2^N\frac{dt}{\sqrt t\,(\log t)^2}\longrightarrow+\infty .
 \tag{2.12}
\]
Hence the prime series diverges. $\square$

## 3. Fractional integration by parts and Sobolev order of the prime measure

We now express the threshold $s>1/2$ as the exact Sobolev order of an atomic measure. This isolates precisely what fractional integration by parts can and cannot do.

### Proposition 3.1 (fractional integration by parts)

Let $s>0$ and let
\[
 \Lambda^s=(1-\Delta)^{s/2},\qquad
 \widehat{\Lambda^s u}(\xi)=(1+\xi^2)^{s/2}\widehat u(\xi).
\]
Let $\mu$ be a finite signed measure with compact support, and let $g\in H^s(\mathbb R)$ be smooth. If $\Lambda^{-s}\mu\in L^2(\mathbb R)$ (equivalently $\widehat\mu/(1+\xi^2)^{s/2}\in L^2$), then
\[
 \langle\mu,g\rangle
 =\bigl\langle \Lambda^{-s}\mu,\Lambda^s g\bigr\rangle_{L^2(\mathbb R)} .
 \tag{3.1}
\]
For a single atom $\mu=c\delta_{x_0}$ with $c\ne0$, the condition is
\[
 \int_{\mathbb R}(1+\xi^2)^{-s}\,d\xi<\infty ,
\]
which holds exactly when $s>1/2$. For a finite sum of distinct atoms, the same threshold is necessary and sufficient. At $s=1/2$ the norm diverges logarithmically:
\[
 \int_{-R}^R(1+\xi^2)^{-1/2}\,d\xi
 =2\operatorname{arsinh}R\sim2\log(2R).
 \tag{3.2}
\]
For $s>1/2$ and a finite atomic measure supported in a compact interval, $\Lambda^{-s}\mu\in L^2$ and (3.1) gives a bounded evaluation functional on compactly supported $H^s$.

#### Proof

Plancherel and the definition of the multiplier give
\[
 \langle\mu,g\rangle
 =\frac1{2\pi}\int_{\mathbb R}\widehat g(\xi)\overline{\widehat\mu(\xi)}\,d\xi.
\]
If $U=\Lambda^{-s}\mu$, then $\widehat U=(1+\xi^2)^{-s/2}\widehat\mu$, and
\[
 \langle U,\Lambda^s g\rangle
 =\frac1{2\pi}\int_{\mathbb R}
  (1+\xi^2)^{-s/2}\widehat\mu(\xi)\,
  \overline{(1+\xi^2)^{s/2}\widehat g(\xi)}\,d\xi
 =\frac1{2\pi}\int_{\mathbb R}\widehat\mu(\xi)\overline{\widehat g(\xi)}\,d\xi.
\]
This is the conjugate of the previous pairing (depending on the convention for the $L^2$ inner product) and gives (3.1). For $\delta_{x_0}$, $|\widehat\delta_{x_0}(\xi)|=1$, giving the stated criterion. For a finite sum $\sum_{j=1}^N c_j\delta_{x_j}$, the diagonal terms are bounded below after Cesàro averaging over $\xi$, because
\[
 \frac1{2T}\int_{-T}^T|\widehat\mu(\xi)|^2\,d\xi
 =\sum_{j=1}^N|c_j|^2+o(1)_{T\to\infty}
\]
for distinct $x_j$. Therefore finiteness of $\int(1+\xi^2)^{-s}|\widehat\mu|^2$ requires $s>1/2$; conversely $|\widehat\mu|^2\le N\sum|c_j|^2$ gives sufficiency for $s>1/2$. $\square$

### Corollary 3.2 (no fractional rescue of the critical and subcritical prime term)

For every compact interval containing $\log2$, the finite truncation
\[
 P_N=\sum_{2\le n\le N}\frac{\Lambda(n)}{\sqrt n}
  \bigl(\delta_{\log n}+\delta_{-\log n}\bigr)
\]
contains a nonzero atom at $\log2$ and hence is not in the dual $H^{-s}(\mathbb R)$ for any $s\le1/2$. At $s=1/2$ the obstruction is a logarithmic integral. No choice of fractional Bessel order, and no fractional integration-by-parts step, can make the evaluation $g(\log2)$ bounded on $H^s$ at or below $s=1/2$. For the infinite measure $P$, the tail obstruction of Theorem 2.5 rules out every global unweighted $H^s$.

This shows exactly what fractional calculus contributes: it identifies the critical Sobolev order $s=1/2$ and gives the Bessel-potential representation (3.1) above it, but it cannot remove atomic singularities or exponential growth of the prime measure.

## 4. Weil positivity: exact statement and fractional limitations

For real $F\in C_c^\infty(\mathbb R)$ put
\[
 g=F*\widetilde F,\qquad \widetilde F(x)=F(-x).
 \tag{4.1}
\]
Then $g$ is real and even, and
\[
 \widehat g(t)=|\widehat F(t)|^2\ge0\qquad(t\in\mathbb R).
 \tag{4.2}
\]
Under RH, every zero satisfies $z_\rho=\gamma_\rho\in\mathbb R$, so
\[
 \mathcal Q(g)=\sum_\rho \widehat g(z_\rho)
 =\sum_\rho |\widehat F(\gamma_\rho)|^2\ge0.
 \tag{4.3}
\]
Thus RH implies Weil positivity.

### Theorem 4.1 (classical Weil positivity criterion)

The following assertions are equivalent:

1. The Riemann hypothesis holds.
2. For every real $F\in C_c^\infty(\mathbb R)$, with $g=F*\widetilde F$,
   \[
   \mathcal Q(g)\ge0,
   \]
   where $\mathcal Q$ is given by (1.4).

This is the distributional form of Weil's criterion. We record the exact mechanism and the standard external tool used. The distribution $W$ defined by the right-hand side of (1.4) on compactly supported even smooth test functions satisfies
\[
 \langle W,g\rangle=\sum_\rho\widehat g(z_\rho)
\]
by the explicit formula. Condition 2 says that $W$ is positive definite on $C_c^\infty$. By the Bochner–Schwartz representation theorem for positive-definite distributions of at most exponential growth, there is a positive Radon measure $\mu$ on $\mathbb R$ (of at most exponential growth at infinity) such that
\[
 \langle W,g\rangle=\int_{\mathbb R}\widehat g(t)\,d\mu(t)
\]
for all compactly supported smooth $g$. Comparing the exponential frequencies with the representation $\sum_\rho\widehat g(z_\rho)$ (uniqueness of the Fourier–Laplace transform of distributions of exponential growth) forces every frequency $z_\rho$ to be real, i.e. $\beta=1/2$. Conversely, (4.3) gives positivity under RH. The implication 2$\Rightarrow$1 is therefore the only non-elementary distributional step, and it is the standard content of Weil's criterion; no proof of Condition 2 is claimed or given here. $\square$

### Corollary 4.2 (fractional Sobolev versions and their limits)

1. If $s>1/2$ and $F\in C_c^\infty$ (or in an appropriate compactly supported $H^s$ space for which $g=F*\widetilde F$ lies in the continuous test class of Theorem 2.3), then $\mathcal Q(g)$ is continuous in $g$ in the $H^s$ norm, and checking positivity on the smooth compactly supported tests is equivalent to checking it on the corresponding closed $H^s$ subspace. No new fractional condition is obtained: it is the same Weil quadratic form extended continuously.
2. If $s\le1/2$, the inequality $\mathcal Q(g)\ge0$ for all compactly supported $g\in H^s$ is not a well-defined bounded quadratic inequality, because the prime term $\langle P,g\rangle$ is already unbounded/undefined on $H^s$ by Theorem 2.3 and Corollary 3.2. In particular, it cannot yield an independent fractional route to RH at or below the critical exponent.
3. If one allows noncompact tests, the exponential-strip condition $a>1/2$ of Theorem 2.4 is necessary for the boundary and prime terms; at $a\le1/2$ positivity cannot even be formulated without divergent terms. Without any tail/exponential condition, Theorem 2.5 rules out every unweighted global Sobolev scale.

Thus fractional Sobolev calculus gives a sharp regularity threshold and a precise integration-by-parts representation, but no relaxed positivity criterion: above the threshold it is equivalent to the classical problem, and at/below the threshold it breaks down.

### Proposition 4.3 (why real nonnegativity alone cannot be continued to complex zeros)

Let $a>0$ and
\[
 h(t)=t^2e^{-at^2}.
\]
Then $h$ is even, entire, decaying, and $h(t)\ge0$ for all real $t$. However, for $\eta\ne0$,
\[
 h(i\eta)=-\eta^2e^{a\eta^2}<0.
\]
Hence nonnegativity of $h$ on the real axis does not imply nonnegativity of its analytic continuation at a complex frequency. Under RH all spectral zero coordinates are real, so the sign of $h(z_\rho)$ agrees with the smooth function on the real axis; without real zero coordinates this inference fails. This elementary example shows why a positivity proof must control the analytic continuation and cannot be replaced by a formal “$h\ge0$ on $\mathbb R$” argument.

## 5. What fractional calculus adds and what it does not

The proved statements separate genuine fractional analysis from heuristic reformulations.

**Genuine contributions.**

* Fractional Sobolev regularity gives exact critical thresholds $s>1/2$ and $a>1/2$ for the separated Weil formula.
* The sampling lemma (Lemma 2.2) exhibits the logarithmic zeta-zero density and shows precisely why $s>1/2$ is sufficient and why at $s=1/2$ the harmless-looking sum over $k$ diverges like $(\log K)^3$.
* Bessel-potential integration by parts (Proposition 3.1) gives an exact $L^2$ representation and explains the universal atomic barrier: a nonzero Dirac atom has Sobolev order exactly $1/2$.
* The counterexample $\Phi(x)=\chi(x)\log\log(e^2/|x|)$ is an explicit $H^{1/2}$ function with a point singularity at $\log2$, proving sharpness at the critical exponent rather than merely observing failure for $H^s$ with $s<1/2$.
* The exponential function $g_a(x)=e^{-a\sqrt{1+x^2}}$ proves the sharp tail threshold $a=1/2$, with simultaneous failure of the prime series and boundary integrals.

**What fractional calculus does not do.**

* It does not prove RH or make Weil positivity easier: positivity at $s>1/2$ is equivalent to the full classical Weil criterion, while at $s\le1/2$ the form is undefined.
* It does not regularize point evaluations at $\log n$: fractional powers of $1-\Delta$ are invertible only down to the atomic threshold $s>1/2$; at the critical value the divergence is logarithmic and cannot be removed by integration by parts.
* It does not control the exponential growth of the prime measure in an unweighted Sobolev space of any finite order.
* It does not rescue a heuristic argument that checks only a finite set of fractional moments or only real nonnegativity of test functions; analytic continuation at complex zeros is essential, as Proposition 4.3 illustrates.

## 6. Numerical corroboration

A Python script `source_verify_m3.py` accompanies this report and saves its output in `source_verify_m3_output.txt`. It performs four independent checks.

1. **Explicit formula.** For $h_a(t)=e^{-at^2}$ with $a=0.03$, it evaluates the right-hand side of (1.1) using 40 positive zeros (paired with their conjugates, so all zeros), a finite prime sum over $n\le10^4$, and numerical quadrature for the digamma integral. It compares it with $2\sum_{\gamma_k>0}e^{-a\gamma_k^2}$. The residual is at the level of floating-point/mpmath precision, corroborating all signs, factors $1/(2\pi)$, and the factor of two from pairing $\pm\gamma$.
2. **Tail threshold.** With a sieve for $\Lambda(n)$, it computes partial sums $\sum_{n\le N}\Lambda(n)n^{-1/2-a}$ for $a=0.75$, $0.5$, and $0.25$, showing convergence only for $a>1/2$, logarithmic growth at $a=1/2$, and power growth below. It also compares the convergent case with $-\zeta'/\zeta(1.25)$.
3. **Critical $H^{1/2}$ singular function.** It evaluates the dyadic bound series in (2.10) for increasing cutoffs and observes stabilization, and records the growth of $\log\log(e^2/r)$ as $r\downarrow0$.
4. **Atomic threshold.** It numerically evaluates the truncated Bessel norm
   $\int_{-R}^R(1+\xi^2)^{-s}\,d\xi$ for $s=0.45,0.5,0.75$ and shows divergence at and below $s=1/2$ versus convergence above.

These numerical checks corroborate, but do not replace, the proofs above.

## 7. Open points and limitations

1. The Riemann hypothesis itself remains open. The classical Weil positivity criterion is an equivalence, not a method for verifying all inequalities; this report does not establish Condition 2 of Theorem 4.1.
2. The present Sobolev analysis treats Bessel spaces $H^s$ and the exponential class of Theorem 2.4. Sharper endpoint spaces (Lorentz–Sobolev, Besov, or weighted spaces with exact logarithmic corrections at $s=1/2$) may refine the critical borderline, but they cannot eliminate the atomic obstruction without a compensating distributional renormalization. Such a renormalization would have to be specified and compared with the classical explicit formula; it is not established here.
3. The closed range of support lengths for the positivity criterion, and possible localization of Weil positivity on a fixed interval, were not analyzed. The criterion stated here uses all compactly supported test functions, which is sufficient for the classical equivalence.
4. No claim of literature priority is made. The explicit formula and Weil positivity criterion are classical external tools; the sharp Sobolev/exponential thresholds, the critical $\log\log$ counterexample, the atomic Bessel-order analysis, and the global no-go statements are proved directly here.

## References

See `references_source_m3.md` for the separation into classical external tools, prior project inputs consulted, and results independently proved in this report.
