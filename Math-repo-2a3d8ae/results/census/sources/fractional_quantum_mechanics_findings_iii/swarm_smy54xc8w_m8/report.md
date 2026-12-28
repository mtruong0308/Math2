# A rigorous phase-space Fresnel path integral and a finite-complex-measure obstruction for the free space-fractional propagator

**Member:** m8 (swarm `smy54xc8w`), direction `d8` (QM3).  
**Status:** one narrow self-contained result with complete proof and deterministic numerical verification. No literature-priority claim is made.

## 0. Result summary

Let \(0<\alpha\le2\), \(T>0\), \(d\ge1\), and let
\[
  \widehat f(\xi)=\int_{\mathbb R^d}e^{-ix\cdot\xi}f(x)\,dx
\]
be the unnormalized Fourier transform. The free space-fractional propagator is the unitary operator with Fourier multiplier \(e^{-iT|\xi|^\alpha}\):
\[
  (U_{\alpha,T}f)(x)=\frac1{(2\pi)^d}\int_{\mathbb R^d}e^{ix\cdot\xi}e^{-iT|\xi|^\alpha}\widehat f(\xi)\,d\xi ,
  \qquad f\in\mathcal S(\mathbb R^d).
  \tag{0.1}
\]
We work in units \(\hbar=D_\alpha=1\); the distributional kernel \(K_{\alpha,T}\) is defined by
\[
  K_{\alpha,T}(z)=\lim_{\varepsilon\downarrow0}\frac1{(2\pi)^d}
  \int_{\mathbb R^d}e^{iz\cdot\xi}e^{-(\varepsilon+iT)|\xi|^\alpha}\,d\xi
  \tag{0.2}
\]
in \(\mathcal S'(\mathbb R^d)\) (the Abel limit). The archived Part II report proved, among other things, that no **positive** Borel measure on \(\mathbb R^d\) has characteristic function \(e^{-iT|\xi|^\alpha}\) and raised the question whether a rigorous **oscillatory (Fresnel-type) path integral with a complex signed weight** exists.

The new results of this report are two complementary statements, neither contained in the archived reports.

1. **Obstruction (finite complex measures).** For every \(d\ge1\), \(0<\alpha\le2\) and \(T>0\), there is **no finite complex Borel measure** \(\mu\) on \(\mathbb R^d\) (i.e. no countably additive complex measure of bounded total variation) such that
   \[
     \int_{\mathbb R^d}e^{-ix\cdot\xi}\,d\mu(x)=e^{-iT|\xi|^\alpha}
     \qquad(\xi\in\mathbb R^d).
     \tag{0.3}
   \]
   Consequently no countably additive complex Borel measure of bounded variation on configuration path space can represent the free real-time kernel. This strictly strengthens the archived positive-measure no-go theorem; its proof is different and uses the explicit asymptotics of the one-dimensional kernel.

2. **Positive construction (phase-space Fresnel integral).** For every \(d\ge1\), \(0<\alpha\le2\), \(T>0\), every time partition \(0=t_0<\cdots<t_N=T\), and all \(f,g\in\mathcal S(\mathbb R^d)\), the Gaussian-regularized finite-dimensional **phase-space** oscillatory integrals
   \[
     I_{\Delta}^{\delta,\eta}(g,f)
     =\frac1{(2\pi)^{dN}}\int_{(\mathbb R^d)^{2N+1}}
     g(x_N)f(x_0)\prod_{j=0}^{N}e^{-\eta|x_j|^2}\prod_{j=1}^{N}
     e^{-\delta|p_j|^2+i p_j\cdot(x_j-x_{j-1})-i h_j|p_j|^\alpha}
     \,dx\,dp ,
     \tag{0.4}
   \]
   where \(h_j=t_j-t_{j-1}\), are absolutely convergent for every \(\delta,\eta>0\), and satisfy
   \[
     \lim_{\delta\downarrow0}\lim_{\eta\downarrow0}I_{\Delta}^{\delta,\eta}(g,f)
     =\int_{\mathbb R^d}g(x)\,(U_{\alpha,T}f)(x)\,dx .
     \tag{0.5}
   \]
   The right side is independent of the partition. Thus (0.4) with the real phase-space action
   \[
     A_{\Delta}(x,p)=\sum_{j=1}^N\Big(p_j\cdot(x_j-x_{j-1})-h_j|p_j|^\alpha\Big)
     \tag{0.6}
   \]
   gives a rigorous Fresnel-type oscillatory path integral with complex signed weight \(e^{iA_\Delta}\). The same construction extends to finitely many inserted Schwartz potentials at prescribed times (cylinder functionals). The obstruction (1) shows that this Fresnel object cannot be compressed into a countably additive complex measure of bounded variation on configuration paths.

---

## 1. Conventions and the one-dimensional kernel

We use the Fourier convention (0.1)–(0.2). The kernel is even,
\(K_{\alpha,T}(-z)=K_{\alpha,T}(z)\), because \(e^{-iT|\xi|^\alpha}\) is even. In this section \(d=1\). Then, as a distribution,
\[
  K_{\alpha,T}(x)=\frac1{2\pi}\int_{\mathbb R}e^{ix\xi}e^{-iT|\xi|^\alpha}\,d\xi .
  \tag{1.1}
\]
For \(x>0\), write
\[
  I_+(x)=\int_0^\infty e^{i(x\xi-T\xi^\alpha)}\,d\xi ,
  \qquad
  I_-(x)=\int_0^\infty e^{i(-x\xi-T\xi^\alpha)}\,d\xi ,
  \tag{1.2}
\]
with Abel (or oscillatory) regularization. Then
\[
  K_{\alpha,T}(x)=\frac1{2\pi}\big(I_+(x)+I_-(x)\big),\qquad x>0.
  \tag{1.3}
\]

### Lemma 1 (one-dimensional kernel asymptotics)

Let \(0<\alpha\le2\), \(T>0\).

**(a) \(\alpha\ne1\).** For \(x>0\) put
\[
  \xi_*=\left(\frac{x}{T\alpha}\right)^{\frac1{\alpha-1}},
  \qquad \lambda=x\xi_*>0 .
  \tag{1.4}
\]
Then, in the two limits
\[
  \alpha>1,\ x\to\infty;\qquad 0<\alpha<1,\ x\downarrow0,
\]
one has \(\lambda\to\infty\) and
\[
  I_+(x)=\xi_*\,e^{i\lambda(1-1/\alpha)}
  e^{i\pi\,\mathrm{sgn}(1-\alpha)/4}
  \sqrt{\frac{2\pi}{\lambda|1-\alpha|}}\,(1+o(1)),
  \tag{1.5}
\]
while
\[
  I_-(x)=O(x^{-1}).
  \tag{1.6}
\]
Consequently, the distribution \(K_{\alpha,T}\) agrees on \(\mathbb R\setminus\{0\}\) with a \(C^\infty\) function and, for \(x>0\),

* if \(1<\alpha<2\), as \(x\to\infty\),
  \[
    K_{\alpha,T}(x)
    =C_+\,x^{\beta}e^{i\Phi_+(x)-i\pi/4}\,(1+o(1)),
    \tag{1.7}
  \]
  where
  \[
    \beta=\frac{2-\alpha}{2(\alpha-1)}>0,\qquad
    C_+=\frac1{2\pi}\sqrt{\frac{2\pi}{\alpha-1}}\,(T\alpha)^{-\frac1{2(\alpha-1)}}>0,
    \tag{1.8}
  \]
  \[
    \Phi_+(x)=\frac{\alpha-1}{\alpha}\,(T\alpha)^{-\frac1{\alpha-1}}\,
    x^{\frac{\alpha}{\alpha-1}}>0;
    \tag{1.9}
  \]

* if \(0<\alpha<1\), as \(x\downarrow0\),
  \[
    K_{\alpha,T}(x)
    =C_-\,x^{-\gamma}e^{i\Phi_-(x)+i\pi/4}\,(1+o(1)),
    \tag{1.10}
  \]
  where
  \[
    \gamma=\frac{2-\alpha}{2(1-\alpha)}>1,\qquad
    C_-=\frac1{2\pi}\sqrt{\frac{2\pi}{1-\alpha}}\,(T\alpha)^{\frac1{2(1-\alpha)}}>0,
    \tag{1.11}
  \]
  \[
    \Phi_-(x)=\frac{\alpha-1}{\alpha}\,(T\alpha)^{\frac1{1-\alpha}}\,
    x^{-\frac{\alpha}{1-\alpha}}<0.
    \tag{1.12}
  \]

The same asymptotics hold for \(x<0\) by evenness.

**(b) \(\alpha=1\).** As a distribution in \(\mathcal S'(\mathbb R)\),
\[
  K_{1,T}(x)=\frac12\big(\delta(x-T)+\delta(x+T)\big)
  +\frac{i}{2\pi}\left(\operatorname{pv}\frac1{x-T}
  -\operatorname{pv}\frac1{x+T}\right).
  \tag{1.13}
\]

**(c) \(\alpha=2\).** Pointwise,
\[
  K_{2,T}(x)=(4\pi iT)^{-1/2}e^{ix^2/(4T)},
  \qquad |K_{2,T}(x)|=(4\pi T)^{-1/2}>0.
  \tag{1.14}
\]

#### Proof of Lemma 1

**(a) Stationary phase.** Fix \(x>0\) and set \(\xi=\xi_*s\) with \(\xi_*\) as in (1.4). Since
\[
  x\xi_*=x\left(\frac{x}{T\alpha}\right)^{\frac1{\alpha-1}}=\lambda ,
  \qquad
  T\xi_*^\alpha=\frac{\lambda}{\alpha}
\]
(the second identity follows from \(x=T\alpha\xi_*^{\alpha-1}\)), we get
\[
  I_+(x)=\xi_*\int_0^\infty e^{i\lambda\varphi(s)}\,ds ,
  \qquad \varphi(s)=s-\frac{s^\alpha}{\alpha}.
  \tag{1.15}
\]
The phase has the unique critical point \(s=1\) on \((0,\infty)\), with
\[
  \varphi(1)=1-\frac1\alpha,\qquad
  \varphi'(1)=0,\qquad \varphi''(1)=1-\alpha\ne0.
  \tag{1.16}
\]
We claim that for \(\alpha\ne1\), as \(\lambda\to\infty\),
\[
  \int_0^\infty e^{i\lambda\varphi(s)}\,ds
  =e^{i\lambda(1-1/\alpha)}e^{i\pi\,\mathrm{sgn}(1-\alpha)/4}
  \sqrt{\frac{2\pi}{\lambda|1-\alpha|}}\,(1+o(1)).
  \tag{1.17}
\]
To prove (1.17), take a smooth cutoff \(\chi\) with \(\chi=1\) near \(s=1\) and support in \((1/2,3/2)\). On the support of \(\chi\), the ordinary one-dimensional stationary-phase lemma (obtained by the Morse change of variable \(\varphi(s)-\varphi(1)=\frac12\varphi''(1)u^2\)) gives
\[
  \int_0^\infty \chi(s)e^{i\lambda\varphi(s)}\,ds
  =e^{i\lambda\varphi(1)}e^{i\pi\,\mathrm{sgn}(\varphi''(1))/4}
  \sqrt{\frac{2\pi}{\lambda|\varphi''(1)|}}\,(1+O(\lambda^{-1})).
  \tag{1.18}
\]
On the complement of the support of \(\chi\), write \(1-\chi\) as a sum of smooth pieces supported near \(0\), on a compact subset of \((1/2,3/2)\setminus\{1\}\), and near \(+\infty\). On each piece \(|\varphi'(s)|\) is bounded below in a way that integration by parts is legitimate and gives \(O(\lambda^{-1})\): near \(s=0\), \(|\varphi'(s)|=s^{\alpha-1}-1\to\infty\) for \(0<\alpha<1\), so the boundary term at \(0\) vanishes and \(|(\varphi')^{-1}|'\) is integrable on \((0,\delta)\); for \(\alpha>1\), \(\varphi'(0)=1\); near \(+\infty\), \(\varphi'(s)=1-s^{\alpha-1}\) has modulus bounded below for \(\alpha>1\) and tends to \(1\) for \(0<\alpha<1\), while \(|(\varphi')^{-1}|'\) is integrable at infinity (the exponent is \(\alpha-2<-1\) in the relevant ranges); in the \(0<\alpha<1\) tail the Abel damping \(e^{-\varepsilon s}\) is used to kill the boundary at infinity before \(\varepsilon\downarrow0\). In all cases the nonstationary part is \(O(\lambda^{-1})=o(\lambda^{-1/2})\). This proves (1.17).

It remains to bound \(I_-(x)\). 

* For \(\alpha>1\) and \(x\to\infty\), the phase \(\psi_-(\xi)=-x\xi-T\xi^\alpha\) satisfies
  \(\psi_-'(\xi)=-x-T\alpha\xi^{\alpha-1}\le -x\) and \(\psi_-''\le0\). Integration by parts gives
  \[
    I_-(x)=-\frac{e^{i\psi_-(0)}}{i\psi_-'(0)}
    -\int_0^\infty e^{i\psi_-(\xi)}\frac{d}{d\xi}\frac1{i\psi_-'(\xi)}\,d\xi
    =O(x^{-1})+O(x^{-2})=O(x^{-1}).
    \tag{1.19}
  \]
* For \(0<\alpha<1\) and \(x\downarrow0\), set \(\xi=(T/x)^{1/(1-\alpha)}y\), so that
  \(x\xi=\lambda' y\), \(T\xi^\alpha=\lambda' y^\alpha\) with
  \(\lambda'=(T/x)^{1/(1-\alpha)}x=T^{1/(1-\alpha)}x^{-\alpha/(1-\alpha)}\to\infty\).
  Then
  \[
    I_-(x)=\left(\frac{T}{x}\right)^{1/(1-\alpha)}
    \int_0^\infty e^{-i\lambda'(y+y^\alpha)}\,dy .
  \]
  The phase \(y+y^\alpha\) has derivative \(1+\alpha y^{\alpha-1}\ge1\); integration by parts gives
  \(\int_0^\infty e^{-i\lambda'(y+y^\alpha)}dy=O(\lambda'^{-1})\). Since
  \((T/x)^{1/(1-\alpha)}/\lambda'=1/x\), we again get \(I_-(x)=O(x^{-1})\).

Now (1.5)–(1.6) follow by (1.15), (1.17) and \(\xi_*=\lambda/x\). For \(1<\alpha<2\), \(\lambda\to\infty\) as \(x\to\infty\), and
\[
  \frac{\xi_*}{\sqrt\lambda}
  =\left(\frac{\xi_*}{x}\right)^{1/2}
  =(T\alpha)^{-\frac1{2(\alpha-1)}}x^{\frac{2-\alpha}{2(\alpha-1)}} ,
  \qquad
  \lambda(1-1/\alpha)
  =\frac{\alpha-1}{\alpha}(T\alpha)^{-\frac1{\alpha-1}}x^{\frac{\alpha}{\alpha-1}},
\]
which gives (1.7)–(1.9). For \(0<\alpha<1\), \(\lambda\to\infty\) as \(x\downarrow0\), and
\[
  \frac{\xi_*}{\sqrt\lambda}
  =(T\alpha)^{\frac1{2(1-\alpha)}}x^{-\frac{2-\alpha}{2(1-\alpha)}},
\]
which gives (1.10)–(1.12). Note \(I_-(x)=O(x^{-1})=o(x^{-\gamma})\) because \(\gamma>1\). 

The statement \(K_{\alpha,T}\in C^\infty(\mathbb R\setminus\{0\})\) is the standard smoothness of an oscillatory Fourier integral with no degenerate phase away from the stationary set; the asymptotic expansions above also show the pointwise convergence of the Abel limit for fixed \(x\ne0\). (Equivalently, multiplication by a smooth cutoff supported away from \(0\) reduces the Abel integral to an absolutely convergent Fourier pairing with a Schwartz function; differentiating in \(x\) and integrating by parts in \(\xi\) gives \(C^\infty\) regularity on \(\mathbb R\setminus\{0\}\).)

**(b) \(\alpha=1\).** Splitting the \(\xi\)-integral into \(\xi>0\) and \(\xi<0\), and using the Abel distribution identities
\[
  \int_0^\infty e^{ia\xi}\,d\xi=\pi\delta(a)+i\operatorname{pv}\frac1a,
  \qquad
  \int_0^\infty e^{-ia\eta}\,d\eta=\pi\delta(a)-i\operatorname{pv}\frac1a ,
  \tag{1.20}
\]
we obtain
\[
  K_{1,T}(x)=\frac1{2\pi}\Big[\pi\delta(x-T)+i\operatorname{pv}\frac1{x-T}
  +\pi\delta(x+T)-i\operatorname{pv}\frac1{x+T}\Big],
\]
which is (1.13). 

**(c) \(\alpha=2\).** The Gaussian Fresnel integral gives
\[
  \frac1{2\pi}\int_{\mathbb R}e^{ix\xi-iT\xi^2}\,d\xi
  =\frac1{2\pi}\sqrt{\frac{\pi}{iT}}\,e^{ix^2/(4T)}
  =(4\pi iT)^{-1/2}e^{ix^2/(4T)} ,
\]
which is (1.14). \(\square\)

---

## 2. Obstruction: no finite complex measure in configuration space

### Theorem 1 (no finite complex measure with the fractional characteristic function)

Let \(d\ge1\), \(0<\alpha\le2\), \(T>0\). There is no finite complex Borel measure \(\mu\) on \(\mathbb R^d\) satisfying
\[
  \widehat\mu(\xi):=\int_{\mathbb R^d}e^{-ix\cdot\xi}\,d\mu(x)
  =e^{-iT|\xi|^\alpha}\qquad(\xi\in\mathbb R^d).
  \tag{2.1}
\]
Equivalently, there is no countably additive complex Borel measure of bounded total variation on a configuration path space whose time-\(T\) displacement marginal has characteristic function \(e^{-iT|\xi|^\alpha}\).

#### Proof

It suffices to consider \(d=1\). Indeed, if \(\mu\) were a finite complex Borel measure on \(\mathbb R^d\) satisfying (2.1), its pushforward \(\nu\) under the first coordinate projection,
\[
  \nu(B)=\mu(B\times\mathbb R^{d-1}),
\]
would be a finite complex Borel measure on \(\mathbb R\) with total variation at most that of \(\mu\), and
\[
  \widehat\nu(s)=\int_{\mathbb R}e^{-isx_1}\,d\nu(x_1)
  =\widehat\mu(s e_1)=e^{-iT|s|^\alpha}\qquad(s\in\mathbb R).
  \tag{2.2}
\]
So suppose \(d=1\) and such a complex measure \(\nu\) exists. Since \(\widehat\nu(\xi)=e^{-iT|\xi|^\alpha}\) is the Fourier transform of the distribution \(K_{\alpha,T}\), we have \(\nu=K_{\alpha,T}\) as distributions on \(\mathbb R\).

We treat the four cases.

**Case \(1<\alpha<2\).** By Lemma 1(a), \(K_{\alpha,T}\) is a \(C^\infty\) function on \(\mathbb R\setminus\{0\}\), and as \(x\to+\infty\),
\[
  |K_{\alpha,T}(x)|=C_+\,x^\beta(1+o(1)),\qquad \beta>0,\quad C_+>0.
\]
If \(\nu\) is a finite complex Borel measure representing the same distribution, then on the open set \((R,\infty)\) the measure \(\nu\) must equal the absolutely continuous measure \(K_{\alpha,T}(x)\,dx\): a finite measure and a locally integrable function defining the same distribution on an open set coincide there. Therefore
\[
  |\nu|((R,\infty))=\int_R^\infty |K_{\alpha,T}(x)|\,dx=\infty
\]
for every \(R>0\) (the integrand grows like \(x^\beta\) with \(\beta>0\)). This contradicts \(\|\nu\|_{\mathrm{TV}}<\infty\). The same argument applies at \(-\infty\) by evenness of \(K_{\alpha,T}\).

**Case \(0<\alpha<1\).** By Lemma 1(a), for \(x\downarrow0\),
\[
  |K_{\alpha,T}(x)|=C_-\,x^{-\gamma}(1+o(1)),\qquad
  \gamma=\frac{2-\alpha}{2(1-\alpha)}>1,\quad C_->0.
\]
Thus \(K_{\alpha,T}\) is not locally integrable near \(0\), and if \(\nu\) is a finite complex measure representing \(K_{\alpha,T}\), then on \((0,\varepsilon)\) it must equal the absolutely continuous measure \(K_{\alpha,T}(x)\,dx\), whose total variation on \((0,\varepsilon)\) is
\[
  \int_0^\varepsilon |K_{\alpha,T}(x)|\,dx=\infty
\]
because \(\gamma>1\). Contradiction.

**Case \(\alpha=1\).** By Lemma 1(b),
\[
  \nu-\frac12(\delta_T+\delta_{-T})
  =\frac{i}{2\pi}\left(\operatorname{pv}\frac1{x-T}
  -\operatorname{pv}\frac1{x+T}\right)
  \tag{2.3}
\]
would be a finite complex Borel measure on \(\mathbb R\) (the difference of two finite complex measures). Restricting to a small interval around \(T\), the second principal-value term is a \(C^\infty\) function there, so \(\operatorname{pv}(1/(x-T))\) would be a finite complex measure on that interval. This is impossible: if it were a finite complex measure \(\rho\), then \(|\langle\rho,\psi\rangle|\le\|\rho\|_{\mathrm{TV}}\|\psi\|_\infty\) for all \(\psi\in C_c\), whereas for smooth \(\psi_n\) with \(\|\psi_n\|_\infty\le1\), \(\psi_n(x)=\operatorname{sgn}(x-T)\) outside a \(1/n\)-neighborhood of \(T\), smoothly interpolated across \((T-1/n,T+1/n)\),
\[
  \left\langle\operatorname{pv}\frac1{x-T},\psi_n\right\rangle
  =\int_{1/n<|x-T|<1}\frac{1}{|x-T|}\,dx+O(1)
  =2\log(1/n)+O(1)\longrightarrow\infty .
  \tag{2.4}
\]
Contradiction.

**Case \(\alpha=2\).** By Lemma 1(c), \(K_{2,T}(x)\) is a function with
\(|K_{2,T}(x)|=(4\pi T)^{-1/2}>0\) for all \(x\). Hence if a finite complex measure \(\nu\) represented it, on every interval \((R,R+1)\) it would equal \(K_{2,T}(x)\,dx\), giving
\(|\nu|((R,R+1))=(4\pi T)^{-1/2}\), and summing over \(R\in\mathbb N\) gives
\(\|\nu\|_{\mathrm{TV}}=\infty\). Contradiction, or directly
\(\int_{\mathbb R}|K_{2,T}(x)|dx=\infty\).

This proves the one-dimensional case, hence (2.2) rules out all \(d\ge1\). The path-space formulation follows by taking the time-\(T\) coordinate pushforward of a putative bounded-variation complex path-space measure; its characteristic function would be (2.1). \(\square\)

**Remark 2.1 (relation to the archived positive-measure no-go).** The archived Part II theorem excluded positive Borel measures using the equality case of \(|{\widehat\mu}|=1\). Theorem 1 excludes **all finite complex measures**, signed or not, and is proved by kernel asymptotics. It is strictly stronger and does not use the positivity argument. It does not exclude a Fresnel functional defined by regularized oscillatory integrals (Theorem 2 below), because such a functional is not a countably additive bounded-variation measure.

---

## 3. Positive construction: the phase-space Fresnel path integral

### 3.1 The free propagator theorem

Let \(d\ge1\), \(0<\alpha\le2\), \(T>0\), and let \(\Delta=\{0=t_0<t_1<\cdots<t_N=T\}\) be any partition with \(h_j=t_j-t_{j-1}>0\). For \(f,g\in\mathcal S(\mathbb R^d)\) and \(\delta,\eta>0\), define \(I_\Delta^{\delta,\eta}(g,f)\) by (0.4). For fixed \(\delta,\eta>0\) the integrand has modulus bounded by
\[
  |g(x_N)f(x_0)|e^{-\eta\sum_{j=0}^N|x_j|^2}
  \prod_{j=1}^N e^{-\delta|p_j|^2},
\]
which is integrable on \((\mathbb R^d)^{2N+1}\) because \(f,g\) are Schwartz and bounded. Thus (0.4) is absolutely convergent.

### Theorem 2 (phase-space Fresnel path integral)

For every \(d\ge1\), \(0<\alpha\le2\), \(T>0\), every partition \(\Delta\), and all \(f,g\in\mathcal S(\mathbb R^d)\),
\[
  \lim_{\delta\downarrow0}\lim_{\eta\downarrow0}
  I_\Delta^{\delta,\eta}(g,f)
  =\int_{\mathbb R^d}g(x)(U_{\alpha,T}f)(x)\,dx .
  \tag{3.1}
\]
In particular, the limit exists, is finite, and is independent of the chosen partition.

#### Proof

For \(\eta>0\) set
\[
  f_\eta(x)=f(x)e^{-\eta|x|^2},\qquad g_\eta(x)=g(x)e^{-\eta|x|^2},
  \qquad
  \widehat f_\eta(p)=\int e^{-ip\cdot x}f_\eta(x)\,dx .
\]
Integrating the \(x\)-variables in (0.4) first is legitimate for \(\delta,\eta>0\). At \(x_0\) and \(x_N\),
\[
  \int e^{-ip_1\cdot x_0}f_\eta(x_0)\,dx_0=\widehat f_\eta(p_1),
  \qquad
  \int e^{ip_N\cdot x_N}g_\eta(x_N)\,dx_N=\widehat g_\eta(-p_N).
\]
For \(1\le j\le N-1\),
\[
  \int_{\mathbb R^d}e^{i(p_j-p_{j+1})\cdot x_j}e^{-\eta|x_j|^2}\,dx_j
  =\left(\frac{\pi}{\eta}\right)^{d/2}
  e^{-|p_j-p_{j+1}|^2/(4\eta)}.
\]
Hence
\[
  I_\Delta^{\delta,\eta}(g,f)
  =\frac{1}{(2\pi)^{dN}}\left(\frac{\pi}{\eta}\right)^{\frac{d(N-1)}2}
  \int_{(\mathbb R^d)^N}
  \widehat f_\eta(p_1)\widehat g_\eta(-p_N)e^{-\delta\sum_{j=1}^N|p_j|^2}
  \prod_{j=1}^{N-1}e^{-\frac{|p_j-p_{j+1}|^2}{4\eta}}\,
  e^{-i\sum_{j=1}^N h_j|p_j|^\alpha}\,dp .
  \tag{3.2}
\]

Now write the Gaussian factor in probabilistic form. Let \(G_\eta(u)=(4\pi\eta)^{-d/2}e^{-|u|^2/(4\eta)}\) be the density of a centred Gaussian with covariance \(2\eta I_d\). Since
\[
  \left(\frac{\pi}{\eta}\right)^{d/2}e^{-\frac{|u|^2}{4\eta}}
  =(2\pi)^d G_\eta(u),
\]
\(N-1\) factors produce \((2\pi)^{d(N-1)}\). Therefore (3.2) becomes
\[
  I_\Delta^{\delta,\eta}(g,f)
  =\frac1{(2\pi)^d}\int_{\mathbb R^d}\widehat f_\eta(p_1)\,
  \mathbb E\!\left[
  \widehat g_\eta(-P_N)\,
  e^{-\delta\sum_{j=1}^N|P_j|^2-i\sum_{j=1}^N h_j|P_j|^\alpha}
  \right]dp_1 ,
  \tag{3.3}
\]
where \(P_1=p_1\), \(P_j=p_1+\sqrt{2\eta}\,(Y_1+\cdots+Y_{j-1})\), and \(Y_\ell\) are independent standard \(\mathbb R^d\)-valued Gaussians; equivalently the \(P_j-P_{j-1}\) are independent with density \(G_\eta\).

As \(\eta\downarrow0\), \(P_j\to p_1\) in probability, uniformly in \(j\le N\). Since \(f,g\in\mathcal S\), the Fourier transforms \(\widehat f_\eta,\widehat g_\eta\) converge to \(\widehat f,\widehat g\) pointwise and are uniformly bounded and rapidly decaying (they are convolutions of \(\widehat f,\widehat g\in\mathcal S\) with Gaussians). The phases are bounded by \(1\), and \(\sum_j|P_j|^2\) has bounded Gaussian moments, so dominated convergence gives
\[
  \lim_{\eta\downarrow0}I_\Delta^{\delta,\eta}(g,f)
  =\frac1{(2\pi)^d}\int_{\mathbb R^d}
  \widehat f(p_1)\widehat g(-p_1)\,
  e^{-\delta N|p_1|^2}e^{-iT|p_1|^\alpha}\,dp_1,
  \tag{3.4}
\]
because \(\sum_{j=1}^N h_j=T\). Note that \(\delta\) is the same in every momentum variable; after \(P_j\to p_1\) it gives \(e^{-N\delta|p_1|^2}\). Finally, letting \(\delta\downarrow0\), dominated convergence (now justified by \(\widehat f,\widehat g\in L^1\)) gives
\[
  \lim_{\delta\downarrow0}\lim_{\eta\downarrow0}I_\Delta^{\delta,\eta}(g,f)
  =\frac1{(2\pi)^d}\int_{\mathbb R^d}
  \widehat f(p)\widehat g(-p)e^{-iT|p|^\alpha}\,dp .
  \tag{3.5}
\]
By the Fourier inversion formula (0.1),
\[
  \int_{\mathbb R^d}g(x)(U_{\alpha,T}f)(x)\,dx
  =\frac1{(2\pi)^d}\int_{\mathbb R^d}\widehat f(p)\widehat g(-p)
  e^{-iT|p|^\alpha}\,dp ,
\]
which is (3.5). \(\square\)

### 3.2 Cylinder insertions (path-dependent functionals)

The same construction handles finitely many insertions. Let
\(0<s_1<\cdots<s_m<T\) and \(V_1,\dots,V_m\in\mathcal S(\mathbb R^d)\). Choose a partition \(\Delta\) containing all \(s_i\), say \(s_i=t_{n_i}\), and define
\[
  I_{\Delta}^{\delta,\eta}(g;V_1,\dots,V_m;f)
  =\frac1{(2\pi)^{dN}}\int
  g(x_N)f(x_0)\prod_{i=1}^m V_i(x_{n_i})
  \prod_{j=0}^N e^{-\eta|x_j|^2}
  \prod_{j=1}^N e^{-\delta|p_j|^2+i p_j\cdot(x_j-x_{j-1})-i h_j|p_j|^\alpha}
  \,dx\,dp .
  \tag{3.6}
\]
For fixed \(\delta,\eta>0\) the integral is absolutely convergent. In the \(x\)-integration, at an insertion node \(n_i\) the damping factor \(e^{-\eta|x_{n_i}|^2}\) is replaced by \(V_i(x_{n_i})e^{-\eta|x_{n_i}|^2}\), whose Fourier transform
\[
  \widehat{V_{i,\eta}}(q)=\int e^{-iq\cdot x}V_i(x)e^{-\eta|x|^2}\,dx
\]
converges in \(\mathcal S\) to \(\widehat V_i\) as \(\eta\downarrow0\). The remaining (non-insertion) nodes give the same Gaussian difference factors as in (3.2). Thus as \(\eta\downarrow0\) and then \(\delta\downarrow0\), dominated convergence on the resulting \(p\)-integral yields
\[
  \lim_{\delta\downarrow0}\lim_{\eta\downarrow0}
  I_{\Delta}^{\delta,\eta}(g;V_1,\dots,V_m;f)
  =\int_{\mathbb R^d}g(x)\,
  \Big(U_{\alpha,T-s_m}M_{V_m}U_{\alpha,s_m-s_{m-1}}
  \cdots M_{V_1}U_{\alpha,s_1}f\Big)(x)\,dx ,
  \tag{3.7}
\]
where \((M_V h)(x)=V(x)h(x)\). Formula (3.7) is the Fourier representation of the operator product on the right side; therefore the limit is independent of the chosen refinement and defines the Fresnel integral of the cylinder functional \(f(x_0)g(x_T)\prod_i V_i(x_{s_i})\) with respect to the complex weight \(e^{iA_\Delta}\). This establishes a rigorous oscillatory path integral on phase-space cylinder functions.

**Remark 3.1 (why no contradiction with Theorem 1).** For fixed \(\delta,\eta>0\), (0.4) can be viewed as integrating against a smooth complex density in finitely many variables, but not an integrable density in the remaining free variables unless the test functions are present; its oscillatory limit as \(\delta,\eta\downarrow0\) is a distributional/Fresnel pairing, not a finite complex Borel measure on paths. Theorem 1 shows that no such bounded-variation countably additive complex measure on configuration paths can exist. Thus the appropriate positive answer to the oscillatory-path-integral problem is phase-space Fresnel regularization, not a complex path measure.

---

## 4. Numerical verification

The deterministic script `verify.py` (Python 3, mpmath/scipy, no random sampling) produces the saved output `verification_output.txt`, ending in `ALL CHECKS PASSED`. It checks:

1. **\(\alpha=2\) exact kernel.** For \(T=1\), \(x=1,2,4\), the quadrature representation of (1.3) with stationary-phase split and integration-by-parts tail agrees with the exact Gaussian (1.14) to \(<6\times10^{-16}\).
2. **\(\alpha=1\) distribution identity.** For \(\varphi(x)=e^{-x^2/2}\), the right side of (1.13) paired with \(\varphi\) agrees with the spectral side \((2\pi)^{-1}\int e^{-iT|\xi|}\widehat\varphi(\xi)\,d\xi\) (computed by quadrature) to \(<10^{-12}\). The principal value is evaluated using the classical Dawson-function identity.
3. **\(\alpha=1/2\) singular asymptotics.** Using the exact Gaussian-integral continuation for \(\alpha=1/2\) (the \(u=\sqrt r\) substitution reduces the kernel to two complex Gaussian integrals expressible by `erfc`), the relative error of (1.10)–(1.12) is \(0.0062\) at \(x=0.02\) and \(0.0022\) at \(x=0.01\); and \(|K_{1/2,1}(0.01)|\approx281.7\) confirms the divergence.
4. **\(\alpha=3/2\) growth asymptotics.** Using the split (1.3) and eight-term repeated integration by parts for the tail, the relative error of (1.7)–(1.9) at \(x=8\) is \(0.00188\); the magnitude ratio \(|K(8)|/|K(4)|=1.3978\) agrees with \(2^\beta=\sqrt2=1.4142\) within \(0.05\) (the \(x=4\) value still has a few-percent correction), and \(\operatorname{Re}K(8)=1.0057>0\).
5. **Fresnel convergence.** For \(d=1\), \(\alpha\in\{1/2,3/2\}\), \(T=1\), \(f(x)=e^{-x^2}\), \(g(x)=e^{-(x-1)^2}\), the two-slice Gaussian-regularized integral (3.2) is evaluated by deterministic nested quadrature for \(\eta=0.05,0.01,0.001\) (with \(\delta=0\)); its distance from the spectral pairing (3.5) decreases \(0.0548\to0.0113\to0.00108\) for \(\alpha=1/2\) and \(0.0792\to0.0169\to0.00172\) for \(\alpha=3/2\), confirming (3.1).

No numerical value is used as a substitute for a proof; the computations check constants, signs, exponents and convergence rates.

---

## 5. Scope and limitations

* The positive result constructs the free propagator's phase-space Fresnel integral. It does **not** construct a real-time oscillatory Feynman–Kac formula for a nontrivial potential; only finitely many Schwartz insertions (cylinder functionals) are covered.
* The obstruction is for countably additive complex Borel measures of bounded variation. It does not rule out finitely additive Fresnel functionals or non-additive pseudo-measures; Theorem 2 shows that a phase-space Fresnel functional does exist.
* The \(\alpha=1\) kernel is a distribution with principal-value terms; all statements for \(\alpha=1\) are distributional.
* No claim of literature priority is made. Classical ingredients are separated in `sources.md`; archived material is cited there; all computations and the stationary-phase/asymptotic analysis above are part of this report.
