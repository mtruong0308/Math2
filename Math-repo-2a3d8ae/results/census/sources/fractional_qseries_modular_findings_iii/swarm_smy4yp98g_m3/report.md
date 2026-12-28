# Sharp $q\to1^-$ asymptotics, non-$O(1-q)$ fractional rates, and complex-parameter limits for fractional $q$-calculus

**Swarm:** `smy4yp98g`, member `m3` (direction `d6`).
**Topic:** Open Question 7 of the volume II problem statement (report `m3` of swarm `smy4wuytj`): sharp (possibly non-$O(1-q)$) rates for the fractional $q$-integral $I_q^\alpha$ and the $q$-Mittag-Leffler function $E^{(q)}_{\alpha,\beta}$ for general parameters, $q\to1^-$ limits of noninteger fractional $q$-derivatives of order $\alpha>1$ on $C^m$ (non-analytic) data, and uniformity for complex $(\alpha,\beta)$ and complex $q$ near $1$.

**Conventions.** Throughout $0<q<1$ unless $q\in\mathbb C$, $|q|<1$, is explicitly allowed. Put $h:=1-q$ for real $q$ (or for complex $q$ near $1$) and $\varepsilon:=-\log q>0$ for real $q$. Natural logarithms are used. For $z\in\mathbb C$, $q^z:=\exp(z\log q)$ with the principal logarithm when $q$ is complex. All limits $q\to1^-$ are along real $q\in(0,1)$ unless stated; limits $q\to1$ with $|q|<1$ are in the complex unit disc. We write $I^\alpha,D^\alpha,{}^CD^\alpha$ for the classical Riemann--Liouville fractional integral, Riemann--Liouville derivative and Caputo derivative, and $I_q^\alpha,D_q^\alpha,{}^CD_q^\alpha$ for their Al--Salam/Jackson $q$-analogues (definitions reproduced in §1).

---

## 0. Summary of results and proof status

We prove the following unconditional theorems; complete proofs are in §§2--7, imported classical facts are collected in §1 and in `sources.md`, and deterministic numerical verification is in `verify.py` / `verify_output.txt`.

1. **First- and second-order $q$-Gamma expansion (Lemma 1).** From the exact product identity of Banerjee--Wilkerson (imported, `sources.md` S1) we derive, uniformly for complex $z$ in compact sets and complex $q\to1$ inside the unit disc,
   $$\frac{\Gamma_q(z)}{\Gamma(z)}
   =1-\frac{(z-1)(z-2)}4\,h+P_2(z)h^2+O(h^3),$$
   $$\frac{\Gamma(z)}{\Gamma_q(z)}
   =1+\frac{(z-1)(z-2)}4\,h+Q_2(z)h^2+O(h^3),$$
   with the explicit quartic polynomials
   $$P_2(z)=\frac{z^4}{32}-\frac{25z^3}{144}+\frac{25z^2}{96}-\frac{5z}{144}-\frac1{12},
   \qquad
   Q_2(z)=\frac{z^4}{32}-\frac{29z^3}{144}+\frac{53z^2}{96}-\frac{103z}{144}+\frac13.$$

2. **Sharp asymptotics of $I_q^\alpha$ on analytic data, with complex $q$ and complex $\alpha$ (Theorem 2).** Let $f(z)=\sum_{n\ge0}a_nz^n$ be holomorphic in $|z|<R$, let $K\Subset\{\alpha\in\mathbb C:\operatorname{Re}\alpha>0\}$, and let $0<X<R$. Then, uniformly for $\alpha\in K$, $x\in[0,X]$, and $q\to1$ in the unit disc,
   $$(I_q^\alpha f)(x)=(I^\alpha f)(x)
   +\frac h4\,\alpha\big(2x\partial_x-(\alpha+1)\big)(I^\alpha f)(x)+O_K(h^2),$$
   and even
   $$(I_q^\alpha f)(x)=(I^\alpha f)(x)+\frac h4\,\alpha(2\theta-\alpha-1)I^\alpha f
   +h^2\,Q_\alpha^{\rm(2)}(\theta-\alpha)I^\alpha f+O_K(h^3),\qquad \theta=x\partial_x,$$
   with the explicit cubic
   $$Q_\alpha^{\rm(2)}(n)=\Big(\frac{\alpha^2}{8}-\frac{\alpha}{24}\Big)n^2
   +\Big(\frac{\alpha^3}{8}-\frac{\alpha^2}{6}+\frac{5\alpha}{24}\Big)n
   +\frac{\alpha^4}{32}-\frac{11\alpha^3}{144}+\frac{13\alpha^2}{96}-\frac{13\alpha}{144}.$$
   The $O(h)$ term is sharp: for $f\equiv1$ and $\alpha\neq1$ its value is $\frac{\alpha(\alpha-1)}4x^\alpha/\Gamma(\alpha+1)\neq0$ (while $I_q^1 1=x$ identically); for $\alpha=1$ and $f(z)=z$ the correction is the nonzero $x^2h/4$. More precisely, for holomorphic $f$ the first-order coefficient vanishes identically only when $\alpha=1$ and $f$ is constant; thus for every $\alpha>0$ there are nonconstant $f$ with error $\Theta(h)$ (and for $\alpha\neq1$ also $f\equiv1$ already gives $\Theta(h)$).

3. **Sharp asymptotics of the $q$-Mittag-Leffler function for complex parameters (Theorem 3).** For every compact $K\Subset\{\operatorname{Re}\alpha>0\}\times\mathbb C$, every $R>0$, and $q\to1$ in the unit disc,
   $$E^{(q)}_{\alpha,\beta}(z)=E_{\alpha,\beta}(z)
   +\frac h4\big[(\alpha\theta+\beta-1)(\alpha\theta+\beta-2)E_{\alpha,\beta}\big](z)
   +h^2\,Q_2(\alpha\theta+\beta)E_{\alpha,\beta}(z)+O_K(h^3),$$
   uniformly for $|z|\le R$, $(\alpha,\beta)\in K$. In particular $E^{(q)}_{\alpha,\beta}\to E_{\alpha,\beta}$ locally uniformly on $\mathbb C$ for complex $\alpha$ with $\operatorname{Re}\alpha>0$ and arbitrary complex $\beta$ (extending the real-parameter theorem of volume II), and the $O(h)$ coefficient is never identically zero, so the rate is $\Theta(h)$ on every disc of positive radius. The fixed-$q$ radius of convergence is
   $$\rho_q(\alpha)=|1-q|^{-\operatorname{Re}\alpha}\qquad(|q|<1,\ \operatorname{Re}\alpha>0).$$

4. **A genuinely non-$O(1-q)$ rate on continuous data (Theorem 5).** Let $\alpha>0$, $0<\gamma<1$ and $\alpha+\gamma<1$. Then, with $h=1-q\to0^+$,
   $$I_q^\alpha\big[(1-t)^\gamma\big](1)
   =\frac{1}{(\alpha+\gamma)\Gamma(\alpha)}
   +\mathcal C(\alpha,\gamma)\,h^{\alpha+\gamma}+O(h),$$
   where
   $$\mathcal C(\alpha,\gamma)
   :=\frac{1}{\Gamma(-\gamma)}\int_0^\infty
   t^{-\gamma-1}\Big((1-e^{-t})^{-\alpha}-t^{-\alpha}\Big)\,dt\ <\ 0.$$
   Equivalently, for every $x_0>0$ and $f(t)=|t-x_0|^\gamma$,
   $$I_q^\alpha f(x_0)=I^\alpha f(x_0)
   +x_0^{\alpha+\gamma}\mathcal C(\alpha,\gamma)\,h^{\alpha+\gamma}+O(h).$$
   Since $\alpha+\gamma<1$, $h^{\alpha+\gamma}\gg h$; hence the error is $\Theta(h^{\alpha+\gamma})$ and is **not** $O(1-q)$. This answers the "possibly non-$O(1-q)$" part of the open question affirmatively, with an explicit constant. (For $\alpha+\gamma\ge1$ the $h^{\alpha+\gamma}$ term disappears into the analytic $O(h)$ term; this is confirmed numerically in §8 but is not needed for the theorem.)

5. **Fractional $q$-derivatives of all noninteger orders on $C^m$ data (Theorem 6).** Let $\alpha>0$, $\alpha\notin\mathbb N$, $m=\lfloor\alpha\rfloor+1$, and $0<X$. For every $f\in C^m([0,X])$,
   $$\lim_{q\to1^-}\ {}^{C}D_q^\alpha f={}^{C}D^\alpha f
   \quad\text{uniformly on }[0,X],$$
   and, for every $0<a<X$,
   $$\lim_{q\to1^-}\ D_q^\alpha f=D^\alpha f
   \quad\text{uniformly on }[a,X].$$
   This settles the case $\alpha>1$ on $C^m$ (non-analytic) data left open in volume II, and also recovers the $\alpha\in(0,1)$, $C^1$ theorem of volume II. The key auxiliary result is that the Riemann--Liouville/Caputo relation
   $$D_q^\alpha f(x)={}^{C}D_q^\alpha f(x)
   +\sum_{k=0}^{m-1}\frac{D_q^k f(0)}{\Gamma_q(k+1-\alpha)}\,x^{k-\alpha}$$
   holds for all $f\in C^m([0,X])$ and $x\in(0,X]$; the archived proof was for analytic germs only.

**What is not proved / remains open (honest status).**
* For $C^0$ or Hölder data we do not claim a complete modulus-of-continuity rate theorem; Theorem 5 provides an explicit sharp non-$O(h)$ example and its exact constant. Whether the exact constant $\mathcal C(\alpha,\gamma)$ admits a closed form in elementary/standard constants is left open (we give a convergent integral and a series expression (5.7)).
* For $f\in C^{m+1}$ we do not claim an $O(h)$ rate for $D_q^\alpha f$; Theorem 6 is qualitative on $C^m$ data (analytic data has the sharp rates of Theorem 2).
* The case $\alpha+\gamma\ge1$ of the power test function is not covered by Theorem 5's constant; the $O(h)$ bound there is supported by numerics but not proved here.
* No modular, arithmetic or coefficient-asymptotic claims are made; this report addresses only the $q\to1^-$ questions of direction D6.

---

## 1. Definitions and imported facts

### 1.1 Operators and functions

For $0<|q|<1$ and $z\in\mathbb C$ set $[z]_q=(1-q^z)/(1-q)$, $(a;q)_n=\prod_{k=0}^{n-1}(1-aq^k)$, $(a;q)_\infty=\prod_{k=0}^\infty(1-aq^k)$, and $(a;q)_\alpha=(a;q)_\infty/(aq^\alpha;q)_\infty$. The $q$-Gamma function is
$$\Gamma_q(z)=\frac{(1-q)^{1-z}(q;q)_\infty}{(q^z;q)_\infty}
=(1-q)^{1-z}\prod_{n=0}^\infty\frac{1-q^{n+1}}{1-q^{n+z}},
\qquad \frac1{\Gamma_q(z)}=(1-q)^{z-1}\frac{(q^z;q)_\infty}{(q;q)_\infty}. \tag{1.1}$$
We have $\Gamma_q(z+1)=[z]_q\Gamma_q(z)$, $\Gamma_q(1)=\Gamma_q(2)=1$.

The Jackson derivative and integral are
$$(D_qf)(x)=\frac{f(x)-f(qx)}{(1-q)x},\qquad
\int_0^xf(t)\,d_qt:=x(1-q)\sum_{k=0}^\infty q^kf(xq^k). \tag{1.2}$$
The Al--Salam fractional $q$-integral is
$$(I_q^\alpha f)(x)=\frac{x^{\alpha-1}}{\Gamma_q(\alpha)}
\int_0^x(qt/x;q)_{\alpha-1}f(t)\,d_qt,\qquad x>0,\quad \alpha>0. \tag{1.3}$$
For real $0<q<1$ and $\alpha>0$ noninteger, $m=\lfloor\alpha\rfloor+1$,
$$D_q^\alpha f=D_q^mI_q^{m-\alpha}f,\qquad
{}^{C}D_q^\alpha f=I_q^{m-\alpha}D_q^mf. \tag{1.4}$$
For analytic germs $f(z)=\sum_{n\ge0}a_nz^n$ we use the diagonal actions (volume I/II archives, (F1) below), which we also take as the definition of $I_q^\alpha f$ and $D_q^\alpha f$ for complex $q$ near $1$:
$$I_q^\alpha f(x)=\sum_{n=0}^\infty a_n\frac{\Gamma_q(n+1)}{\Gamma_q(n+\alpha+1)}x^{n+\alpha},\qquad
D_q^\alpha f(x)=\sum_{n=0}^\infty a_n\frac{\Gamma_q(n+1)}{\Gamma_q(n+1-\alpha)}x^{n-\alpha}. \tag{1.5}$$
The corresponding classical operators are
$$I^\alpha f(x)=\frac1{\Gamma(\alpha)}\int_0^x(x-t)^{\alpha-1}f(t)\,dt,\qquad
D^\alpha f=\frac{d^m}{dx^m}I^{m-\alpha}f,\qquad
{}^{C}D^\alpha f=I^{m-\alpha}f^{(m)}. \tag{1.6}$$
The $q$-Mittag-Leffler function and its classical limit are
$$E^{(q)}_{\alpha,\beta}(z)=\sum_{n=0}^\infty\frac{z^n}{\Gamma_q(\alpha n+\beta)},\qquad
E_{\alpha,\beta}(z)=\sum_{n=0}^\infty\frac{z^n}{\Gamma(\alpha n+\beta)}. \tag{1.7}$$

### 1.2 Imported facts (identified in `sources.md`)

* **(S1) Exact $q$-Gamma product formula (Banerjee--Wilkerson 2016, Theorem 4.1).** For $0<q<1$ and $z\in\mathbb C$ (away from the poles),
  $$\Gamma_q(z)=\Gamma(z)\left(\frac{\log q}{q-1}\,q^{z/4}\right)^{z-1}
  \prod_{k=3}^{\infty}\exp\!\left(-\frac{\zeta(2-k)}{k!}B_k(z)(\log q)^{k-1}\right), \tag{1.8}$$
  where $B_k$ are the Bernoulli polynomials. The right side is holomorphic in $q$ on the annulus $e^{-2\pi}<|q|<1$ (the product converges locally uniformly since $\zeta(2-k)B_k(z)/k!=O((2\pi)^{-k})$ for fixed $z$), so (1.8) extends by analytic continuation to complex $q$ near $1$ inside the unit disc. We verify (1.8) numerically against the direct product (1.1) in §8.
* **(S2) Limits and archived diagonal formulas.** $\Gamma_q(z)\to\Gamma(z)$ as $q\to1$ for $z\notin\mathbb Z_{\le0}$ and $1/\Gamma_q(z)\to1/\Gamma(z)$ locally uniformly on $\mathbb C$ (DLMF 5.18.10; volume II (F2)). The diagonal actions (1.5), the identity $I_q^\alpha x^\beta=\Gamma_q(\beta+1)/\Gamma_q(\beta+\alpha+1)x^{\beta+\alpha}$, and the analytic Caputo--Riemann--Liouville relation
  $${}^{C}D_q^\alpha f=D_q^\alpha f-\sum_{k=0}^{m-1}\frac{D_q^kf(0)}{\Gamma_q(k+1-\alpha)}x^{k-\alpha} \tag{1.9}$$
  are imported from the volume I report of `m3` (as recorded in volume II report `m3`, (F1)).
* **(S3) Archived convergence and positive-measure theorems (volume II report `m3`).** We import: Theorem 3.2 (if $f\in C[0,X]$ then $I_q^\alpha f\to I^\alpha f$ uniformly on $[0,X]$, with $\|I_q^\alpha\|_{C[0,X]\to C[0,X]}\le X^\alpha/\Gamma_q(\alpha+1)$); Theorem 4.1 and (4.3) (there is a positive finite Borel measure $\mu_{q,m}$ on $[q^m,1]$ of mass $[m]_q!/m!$ such that $D_q^mf(x)=\int_{[q^m,1]}f^{(m)}(xs)\,d\mu_{q,m}(s)$ for $f\in C^m$); Theorem 4.2 ($D_q^mf\to f^{(m)}$ uniformly on $[0,X]$ for $f\in C^m$).
* **(S4) Classical fractional calculus.** The classical operators (1.6), their monomial formulas, and the classical Riemann--Liouville/Caputo relation
  $$D^\alpha f(x)={}^{C}D^\alpha f(x)+\sum_{k=0}^{m-1}\frac{f^{(k)}(0)}{\Gamma(k+1-\alpha)}x^{k-\alpha}
  \qquad(f\in C^m,\ x>0) \tag{1.10}$$
  (Kilbas--Srivastava--Trujillo, *Theory and Applications of Fractional Differential Equations*, Ch. 2). Also standard: $E_{\alpha,\beta}$ is entire of order $1/\operatorname{Re}\alpha$ for $\operatorname{Re}\alpha>0$ and arbitrary $\beta\in\mathbb C$ (Stirling's formula), and the Weierstrass approximation theorem on $C^m([0,X])$.
* **(S5) Euler--Maclaurin.** The Euler--Maclaurin summation formula with remainder, applied to $G(t)=\log(1-ye^{-\varepsilon t})$ on $[0,\infty)$ in the proof of Lemma 4.

---

## 2. The $q$-Gamma expansion

**Lemma 1 (first- and second-order expansion).** Let $0<|q|<1$, $q\to1$, $h=1-q$. Uniformly for $z$ in compact subsets of $\mathbb C$ (interpreting the quotients by continuity at the common poles/zeros $0,-1,-2,\dots$),
$$\frac{\Gamma_q(z)}{\Gamma(z)}
=1-\frac{(z-1)(z-2)}4\,h+P_2(z)h^2+O(h^3), \tag{2.1}$$
$$\frac{\Gamma(z)}{\Gamma_q(z)}
=1+\frac{(z-1)(z-2)}4\,h+Q_2(z)h^2+O(h^3), \tag{2.2}$$
where
$$P_2(z)=\frac{z^4}{32}-\frac{25z^3}{144}+\frac{25z^2}{96}-\frac{5z}{144}-\frac1{12},
\qquad
Q_2(z)=\frac{z^4}{32}-\frac{29z^3}{144}+\frac{53z^2}{96}-\frac{103z}{144}+\frac13. \tag{2.3}$$

*Proof.* Set $\varepsilon=-\log q$, so $q=e^{-\varepsilon}$ and $h=1-e^{-\varepsilon}=\varepsilon-\varepsilon^2/2+O(\varepsilon^3)$. By (1.8),
$$\log\frac{\Gamma_q(z)}{\Gamma(z)}
=(z-1)\left[\log\frac{\varepsilon}{1-e^{-\varepsilon}}-\frac{z\varepsilon}{4}\right]
-\sum_{k=3}^\infty\frac{\zeta(2-k)}{k!}B_k(z)\varepsilon^{k-1}. \tag{2.4}$$
Now $\log(\varepsilon/(1-e^{-\varepsilon}))=\varepsilon/2-\varepsilon^2/24+O(\varepsilon^4)$ (the next nonvanishing term is $\varepsilon^4/2880$ with a minus sign), so the bracket equals
$\varepsilon(\frac12-\frac z4)-\varepsilon^2/24+O(\varepsilon^3)$. For the Bernoulli sum, only $k=3$ contributes to order $\varepsilon^2$: $\zeta(-1)=-1/12$, $B_3(z)=z^3-\frac32z^2+\frac12z$, so
$-\zeta(-1)B_3(z)\varepsilon^2/3!=B_3(z)\varepsilon^2/72$, and the $k\ge4$ terms are $O(\varepsilon^3)$ uniformly on compact $z$-sets: standard bounds for Bernoulli polynomials (from the generating function, $\sup_{z\in K}|B_k(z)|\le C_K k!(2\pi)^{-k}$) together with the functional equation of $\zeta$ give geometric decay of the $k$-th factor as soon as $|\log q|<2\pi$, so the series converges locally uniformly and its tail from $k=4$ is $O(\varepsilon^3)$. Therefore
$$\log\frac{\Gamma_q(z)}{\Gamma(z)}
=\varepsilon\Big(-\frac{(z-1)(z-2)}4\Big)
+\varepsilon^2\Big(\frac{z^3}{72}-\frac{z^2}{48}-\frac{5z}{144}+\frac1{24}\Big)+O(\varepsilon^3). \tag{2.5}$$
Indeed the $\varepsilon^2$-coefficient is
$-\frac{z-1}{24}+\frac{B_3(z)}{72}
=-\frac{z-1}{24}+\frac{z^3-\frac32z^2+\frac12z}{72}
=\frac{z^3}{72}-\frac{z^2}{48}-\frac{5z}{144}+\frac1{24}$.
Substituting $\varepsilon=h+h^2/2+O(h^3)$ and exponentiating yields (2.1) with the stated $P_2$; inverting the series yields (2.2) with $Q_2$. (The coefficients are also checked symbolically and numerically in `verify.py`.) The extension to complex $q$ in the annulus $e^{-2\pi}<|q|<1$ follows from (1.8) (the expansion uses only $|\log q|<2\pi$ and the principal branch of $\log(1-h)$). $\square$

**Remark 2.** At $z=3$ one has $\Gamma_q(3)=1+q=2-h$, and (2.1) reproduces it with $P_2(3)=0$ (indeed the exact product is linear in $h$); at $z=4$, $\Gamma_q(4)=(1+q+q^2)(1+q)=6-9h+5h^2-h^3$ matches $1-\frac32h+\frac56h^2$. These are checked in `verify.py`.

---

## 3. Sharp asymptotics of $I_q^\alpha$ on analytic data

**Theorem 2.** *Let $R>0$ and $f(z)=\sum_{n\ge0}a_nz^n$ be holomorphic in $|z|<R$. Let $K$ be a compact subset of $\{\alpha\in\mathbb C:\operatorname{Re}\alpha>0\}$ and $0<X<R$. Then, as $q\to1$ with $|q|<1$, uniformly for $\alpha\in K$ and $x\in[0,X]$,*
$$(I_q^\alpha f)(x)=\sum_{n=0}^\infty a_nc_n^{(\alpha)}x^{n+\alpha}
+\frac h4\sum_{n=0}^\infty a_nc_n^{(\alpha)}\alpha(2n+\alpha-1)x^{n+\alpha}
+h^2\sum_{n=0}^\infty a_nc_n^{(\alpha)}Q_\alpha^{\rm(2)}(n)x^{n+\alpha}+O_K(h^3), \tag{3.1}$$
*where $c_n^{(\alpha)}=\Gamma(n+1)/\Gamma(n+\alpha+1)$,*
$$Q_\alpha^{\rm(2)}(n)=\Big(\frac{\alpha^2}{8}-\frac{\alpha}{24}\Big)n^2
+\Big(\frac{\alpha^3}{8}-\frac{\alpha^2}{6}+\frac{5\alpha}{24}\Big)n
+\frac{\alpha^4}{32}-\frac{11\alpha^3}{144}+\frac{13\alpha^2}{96}-\frac{13\alpha}{144}, \tag{3.2}$$
*and the sums converge absolutely (their sums are $(I^\alpha f)(x)$ and $I^\alpha f$ acted on by polynomial differential operators in $\theta=x\partial_x$). Equivalently,*
$$(I_q^\alpha f)(x)=(I^\alpha f)(x)
+\frac h4\,\alpha(2\theta-\alpha-1)I^\alpha f(x)
+h^2\,Q_\alpha^{\rm(2)}(\theta-\alpha)I^\alpha f(x)+O_K(h^3). \tag{3.3}$$

*Proof.* By (1.5),
$$(I_q^\alpha f)(x)=\sum_{n\ge0}a_nR_n^{(\alpha)}(q)x^{n+\alpha},\qquad
R_n^{(\alpha)}(q)=\frac{\Gamma_q(n+1)}{\Gamma_q(n+\alpha+1)}.$$
Applying (2.1) to $n+1$ and $n+\alpha+1$,
$$\frac{R_n^{(\alpha)}(q)}{c_n^{(\alpha)}}
=\frac{1-\frac{n(n-1)}4h+P_2(n+1)h^2+O(h^3)}
{1-\frac{(n+\alpha)(n+\alpha-1)}4h+P_2(n+\alpha+1)h^2+O(h^3)}.$$
Using the elementary difference
$$-\frac{n(n-1)}4+\frac{(n+\alpha)(n+\alpha-1)}4=\frac{\alpha(2n+\alpha-1)}4,$$
and expanding the quotient to second order gives
$$\frac{R_n^{(\alpha)}(q)}{c_n^{(\alpha)}}=1+\frac h4\alpha(2n+\alpha-1)+h^2Q_\alpha^{\rm(2)}(n)+O(h^3(1+n)^3),\qquad n\ge0, \tag{3.4}$$
where the $O$-constant depends only on $\alpha$ in a compact set (and the error constant is polynomial in $n$ of degree $3$). To justify summation, choose $r$ with $X<r<R$. Since $f$ is holomorphic in $|z|<R$, Cauchy's estimates give $|a_n|\le M_r r^{-n}$. Also $|c_n^{(\alpha)}|\le C_\alpha(1+n)^{-\operatorname{Re}\alpha}$ for $\alpha\in K$ (Stirling's formula), and $(1+n)^k(X/r)^n$ is summable for every fixed $k$. Hence the series in (3.1) converge absolutely and uniformly for $x\in[0,X]$, $\alpha\in K$, and the termwise application of (3.4) is legitimate. The equivalence of (3.1) and (3.3) uses $\theta\,x^{n+\alpha}=(n+\alpha)x^{n+\alpha}$, i.e. $(2n+\alpha-1)=2(\theta-\alpha)+(\alpha-1)$. $\square$

**Corollary 2.1 (sharpness).** *For $\alpha>0$, the rate $O(h)$ in (3.3) cannot be improved in general.*
Indeed, for $f\equiv1$, $I_q^\alpha1=x^\alpha/\Gamma_q(\alpha+1)$ exactly, so the first-order term equals
$$\frac h4\alpha(2\cdot0+\alpha-1)\frac{x^\alpha}{\Gamma(\alpha+1)}
=\frac{\alpha(\alpha-1)}4\frac{x^\alpha}{\Gamma(\alpha+1)}h,$$
which is nonzero whenever $\alpha\neq1$. For $\alpha=1$, $I_q^1f=\int_0^x f(t)\,d_qt$ gives $I_q^1 1=x$ identically; taking $f(z)=z$ gives $I_q^1 z=z^2/(1+q)=z^2/2+(z^2/4)h+O(h^2)$, matching (3.3) with nonzero coefficient $z^2/4$. $\square$

**Remark 3 (complex $q$).** The proof uses only (2.1) and (1.5). Hence Theorem 2 holds for complex $q\to1$ inside the unit disc, including complex $\alpha$ with $\operatorname{Re}\alpha>0$, with the same constants depending on $K$. The convergence of the defining series (1.5) for complex $q$ near $1$ is justified by (3.4): for fixed $q$ near $1$ and $n\to\infty$, the ratios $R_n^{(\alpha)}(q)$ tend to $h^\alpha$ (from (1.1): $(q^{n+1+\alpha};q)_\infty/(q^{n+1};q)_\infty\to1$), hence are bounded; this also follows from (3.4) for $n\lesssim h^{-1}$ and the product formula for larger $n$.

---

## 4. The $q$-Mittag-Leffler function for complex parameters

**Lemma 3 (fixed-$q$ radius).** Let $0<|q|<1$, $\operatorname{Re}\alpha>0$, $\beta\in\mathbb C$. The series (1.7) defining $E^{(q)}_{\alpha,\beta}$ has radius of convergence $|1-q|^{-\operatorname{Re}\alpha}$.

*Proof.* With $c_n(q)=1/\Gamma_q(\alpha n+\beta)$, formula (1.1) and $(a;q)_\alpha=(a;q)_\infty/(aq^\alpha;q)_\infty$ give
$$\frac{c_{n+1}(q)}{c_n(q)}
=\frac{\Gamma_q(\alpha n+\beta)}{\Gamma_q(\alpha n+\alpha+\beta)}
=\frac{(1-q)^\alpha}{(q^{\alpha n+\beta};q)_\alpha}. \tag{4.1}$$
Since $|q|<1$ and $\operatorname{Re}\alpha>0$, we have $q^{\alpha n+\beta}=\exp((\alpha n+\beta)\log q)\to0$ as $n\to\infty$ (here $\operatorname{Re}\log q<0$), so $(q^{\alpha n+\beta};q)_\alpha\to1$. Hence $|c_{n+1}/c_n|\to|1-q|^{\operatorname{Re}\alpha}$. $\square$

**Theorem 3 (sharp asymptotics of $E^{(q)}_{\alpha,\beta}$).** *Let $K\Subset\{\alpha\in\mathbb C:\operatorname{Re}\alpha>0\}\times\mathbb C$ and $R>0$. Then, as $q\to1$ with $|q|<1$, uniformly for $(\alpha,\beta)\in K$ and $|z|\le R$,*
$$E^{(q)}_{\alpha,\beta}(z)
=E_{\alpha,\beta}(z)
+\frac h4\big[(\alpha\theta+\beta-1)(\alpha\theta+\beta-2)E_{\alpha,\beta}\big](z)
+h^2\,Q_2(\alpha\theta+\beta)E_{\alpha,\beta}(z)+O_K(h^3), \tag{4.2}$$
*members of the form $(\alpha\theta+\beta-a)$ acting diagonally on $z^n$ by multiplication by $\alpha n+\beta-a$; $Q_2$ is the polynomial (2.3). In particular*
$$E^{(q)}_{\alpha,\beta}(z)=E_{\alpha,\beta}(z)
+\frac h4\sum_{n=0}^\infty\frac{(\alpha n+\beta-1)(\alpha n+\beta-2)}{\Gamma(\alpha n+\beta)}z^n+O_K(h^2), \tag{4.3}$$
*and $E^{(q)}_{\alpha,\beta}\to E_{\alpha,\beta}$ locally uniformly on $\mathbb C$ with rate $\Theta(h)$ on every disc $|z|\le R$, $R>0$.*

*Proof.* By (2.2) applied to $w=\alpha n+\beta$,
$$\frac{1}{\Gamma_q(\alpha n+\beta)}
=\frac{1}{\Gamma(\alpha n+\beta)}\Big(1+\frac{(\alpha n+\beta-1)(\alpha n+\beta-2)}4h+Q_2(\alpha n+\beta)h^2+O(h^3)\Big), \tag{4.4}$$
uniformly for $(\alpha,\beta)\in K$, $n\ge0$ (the error constant grows at most polynomially in $n$ on $K$; this follows from the product formula (2.2) with uniform bounds or from Stirling's formula for $\Gamma$, which bounds derivatives of the error). Multiplying by $z^n$ and summing over $n$ gives (4.2); the sums converge uniformly for $|z|\le R$ because $1/|\Gamma(\alpha n+\beta)|$ decays faster than any exponential in $n$ (Stirling: $\log|\Gamma(\alpha n+\beta)|\ge c n\log n$ for large $n$ uniformly on $K$), while the error coefficient grows at most polynomially. The fixed-$q$ radius statement is Lemma 3. $\square$

**Sharpness.** The $O(h)$ coefficient in (4.3) vanishes identically only if $(\alpha n+\beta-1)(\alpha n+\beta-2)=0$ for every $n\ge0$. For $n=0$ this forces $\beta\in\{1,2\}$; if $\beta=2$, the $n=1$ factor is $\alpha(\alpha+1)\neq0$ (as $\operatorname{Re}\alpha>0$); if $\beta=1$, it is $\alpha(\alpha-1)$, vanishing only at $\alpha=1$, and then the $n=2$ factor is $2\alpha(2\alpha-1)=2\neq0$. Hence on any disc $|z|\le R$ with $R>0$ the error is $\Theta(h)$. $\square$

---

## 5. A non-$O(1-q)$ rate on continuous data

We first record the uniform large-$m$ scaling of the $q$-Gamma ratio.

**Lemma 4 (scaling asymptotic of $R_m^{(\alpha)}$).** *Let $\alpha>0$, $q=e^{-\varepsilon}$ with $0<\varepsilon\le\varepsilon_0$, and $m\ge1$. Then*
$$R_m^{(\alpha)}(q):=\frac{\Gamma_q(m+1)}{\Gamma_q(m+\alpha+1)}
=\varepsilon^\alpha\big(1-e^{-\varepsilon(m+1)}\big)^{-\alpha}(1+\rho_m),
\qquad |\rho_m|\le C_\alpha\Big(\frac1m+\varepsilon\Big). \tag{5.1}$$

*Proof.* By (1.1),
$$R_m^{(\alpha)}(q)
=(1-e^{-\varepsilon})^\alpha
\frac{(e^{-\varepsilon(m+1+\alpha)};e^{-\varepsilon})_\infty}
     {(e^{-\varepsilon(m+1)};e^{-\varepsilon})_\infty}. \tag{5.2}$$
Put $y=e^{-\varepsilon(m+1)}\in(0,1)$ and $G(u)=\log(1-ye^{-u})$. Then
$\log(yq^s;q)_\infty=\sum_{j=0}^\infty G(\varepsilon(s+j))$. Applying Euler--Maclaurin (S5) to this sum (with $G(\infty)=0$ and all derivatives at $\infty$ vanishing) gives, uniformly for $y\in(0,1)$ and small $\varepsilon$,
$$\sum_{j=0}^\infty G(\varepsilon(s+j))
=\frac1\varepsilon\int_{\varepsilon s}^\infty G(u)\,du+\frac12G(\varepsilon s)-\frac\varepsilon{12}G'(\varepsilon s)
+O\!\left(\sum_{r\ge2}\varepsilon^{2r-1}\frac{y}{(1-y)^{2r-1}}\right),$$
Now $\int_0^\infty G(u)\,du=-\operatorname{Li}_2(y)$ and $G(0)=\log(1-y)$, $G'(0)=y/(1-y)$. Subtracting the value at $s=1$ from that at $s=1+\alpha$ yields
$$\log\frac{(yq^\alpha;q)_\infty}{(yq;q)_\infty}
=-\alpha\log(1-y)+O\!\left(\varepsilon\frac{y}{1-y}\right)+O\!\left(\varepsilon^2\frac{y}{(1-y)^2}\right)+O(\varepsilon^2), \tag{5.3}$$
where the terms displayed come from $\frac12[G(\varepsilon(1+\alpha))-G(\varepsilon)]-\frac\varepsilon{12}[G'(\varepsilon(1+\alpha))-G'(\varepsilon)]$. The higher Bernoulli terms in Euler--Maclaurin are $O(\varepsilon^{2r-1}y/(1-y)^{2r-1})=O(m^{-(2r-1)})$ for $r\ge2$ (uniformly summable in $r$), because $1-y\ge c\varepsilon(m+1)$; they contribute $O(m^{-2})$ and are absorbed in $O(1/m)$. Since $y=e^{-\varepsilon(m+1)}\le e^{-\varepsilon}$ we have
$\varepsilon\,\frac{y}{1-y}\le C\varepsilon\frac{e^{-\varepsilon m}}{\varepsilon m}\le \frac{C}{m}$ and
$\varepsilon^2\frac{y}{(1-y)^2}\le \frac{C}{m^2}$, for all $m\ge1$ (using $1-e^{-u}\ge u/(1+u)$ and $u e^{-u}\le1$). Thus
$$\frac{(yq^\alpha;q)_\infty}{(yq;q)_\infty}=(1-y)^{-\alpha}\Big(1+O\Big(\frac1m\Big)\Big).$$
Finally $(1-e^{-\varepsilon})^\alpha=\varepsilon^\alpha(1+O(\varepsilon))$, which gives (5.1). $\square$

**Lemma 5 (matching asymptotic).** *Let $\alpha>0$, $0<\gamma<1$, $\alpha+\gamma<1$, and $a_m=(-1)^m\binom{\gamma}{m}=\Gamma(m-\gamma)/(\Gamma(-\gamma)\Gamma(m+1))$ ($m\ge0$). Then, with $q=e^{-\varepsilon}$,*
$$\sum_{m=0}^\infty a_mR_m^{(\alpha)}(q)
=\frac{1}{(\alpha+\gamma)\Gamma(\alpha)}
+\frac{\varepsilon^{\alpha+\gamma}}{\Gamma(-\gamma)}
\int_0^\infty t^{-\gamma-1}\Big((1-e^{-t})^{-\alpha}-t^{-\alpha}\Big)\,dt
+O(\varepsilon). \tag{5.4}$$
*The integral converges absolutely at both ends because the integrand is $O(t^{-\alpha-\gamma})$ as $t\to0^+$ and $O(t^{-\gamma-1})$ as $t\to\infty$.*

*Proof.* The classical identity is
$$\sum_{m=0}^\infty a_m\frac{\Gamma(m+1)}{\Gamma(m+\alpha+1)}
=I^\alpha\big[(1-t)^\gamma\big](1)
=\frac1{\Gamma(\alpha)}\int_0^1(1-t)^{\alpha+\gamma-1}dt
=\frac{1}{(\alpha+\gamma)\Gamma(\alpha)}. \tag{5.5}$$
Put $c_m=\Gamma(m+1)/\Gamma(m+\alpha+1)$ and fix $\theta\in(0,1)$ so close to $1$ that $(1-\theta)(\alpha+\gamma)<1-\alpha-\gamma$ (possible since $\alpha+\gamma<1$). Let $M=\lfloor\varepsilon^{-\theta}\rfloor$ and split the sum at $M$. For $m\le M$, the first-order expansion (3.4) gives $R_m-c_m=O(\varepsilon m c_m)$ (indeed uniformly for $\varepsilon m\to0$), and using $a_m=O(m^{-\gamma-1})$, $c_m=O(m^{-\alpha})$ we obtain
$$\sum_{m\le M}a_m(R_m-c_m)=O\!\Big(\varepsilon\sum_{m\le M}m^{-\alpha-\gamma}\Big)
=O\big(\varepsilon M^{1-\alpha-\gamma}\big)
=O\big(\varepsilon^{1-\theta(1-\alpha-\gamma)}\big). \tag{5.6}$$
Since $1-\theta(1-\alpha-\gamma)-(\alpha+\gamma)=(1-\theta)(1-\alpha-\gamma)>0$, this is $o(\varepsilon^{\alpha+\gamma})$.

For $m>M$, use $a_m=m^{-\gamma-1}/\Gamma(-\gamma)(1+O(1/m))$, $c_m=m^{-\alpha}(1+O(1/m))$, and Lemma 4 with $t_m=\varepsilon(m+1)$:
$$R_m^{(\alpha)}(q)=\varepsilon^\alpha(1-e^{-t_m})^{-\alpha}\big(1+O(1/m+\varepsilon)\big),\qquad
c_m=\varepsilon^\alpha t_m^{-\alpha}(1+O(1/m+\varepsilon)).$$
(The first relation also absorbs the replacement of $m$ by $m+1$; the second uses $m=t_m/\varepsilon+O(1)$.) Hence
$$\sum_{m>M}a_m(R_m-c_m)
=\frac{\varepsilon^{\alpha+\gamma+1}}{\Gamma(-\gamma)}
\sum_{m>M}\psi\big(\varepsilon(m+1)\big)+o(\varepsilon^{\alpha+\gamma}), \tag{5.7}$$
where $\psi(t)=t^{-\gamma-1}\big[(1-e^{-t})^{-\alpha}-t^{-\alpha}\big]$ (using $m^{-\gamma-1}=\varepsilon^{\gamma+1}t_m^{-\gamma-1}$). The errors in replacing $a_m$, $R_m-c_m$ by their asymptotic expressions are bounded by a constant times $(\varepsilon/M+\varepsilon)=(\varepsilon^{1+\theta}+\varepsilon)$ times the main sum, hence are $o(\varepsilon^{\alpha+\gamma})$; here we use $1/m\le1/M$ for $m>M$. Note that $\psi(t)>0$ for $t>0$ and $\psi(t)=O(t^{-\alpha-\gamma})$ as $t\to0$, so $\int_0^\infty\psi<\infty$. The function $\psi$ is smooth on $(0,\infty)$ with $|\psi'(t)|\le C t^{-\alpha-\gamma-1}$ near $0$. Applying Euler--Maclaurin on $[T,\infty)$ with $T=\varepsilon(M+1)\asymp\varepsilon^{1-\theta}\to0$ and $T\ge\varepsilon$, the Riemann-sum error is bounded by
$O\big(\varepsilon\int_T^\infty|\psi'(t)|dt\big)=O(\varepsilon T^{-\alpha-\gamma})=O\big(\varepsilon^{1-(1-\theta)(\alpha+\gamma)}\big)=o(\varepsilon^{\alpha+\gamma})$
by the choice of $\theta$; the boundary terms at $T$ are $O(\varepsilon T^{-\alpha-\gamma})$ as well, and the tail $t<T$ contributes $\varepsilon^{\alpha+\gamma}\int_0^T\psi=O(\varepsilon^{\alpha+\gamma}T^{1-\alpha-\gamma})\to$ the full integral up to $o(\varepsilon^{\alpha+\gamma})$. Combining with (5.6) and (5.5) gives (5.4). $\square$

**Remark 6 (positivity and convergence of $\mathcal C$).** For $t>0$ one has $1-e^{-t}<t$, hence $(1-e^{-t})^{-\alpha}>t^{-\alpha}$ and the integrand in (5.4) is positive; since $\Gamma(-\gamma)<0$ for $0<\gamma<1$, we have $\mathcal C(\alpha,\gamma)<0$. Near $t=0$ the integrand is
$t^{-\gamma-1}\cdot\frac{\alpha}{2}t^{1-\alpha}(1+o(1))=O(t^{-\alpha-\gamma})$, integrable because $\alpha+\gamma<1$; near $t=\infty$ it is $O(t^{-\gamma-1})$, integrable because $\gamma>0$. The integral representation (5.4) is the primary formula for $\mathcal C$ used in the proof and in the numerical checks.

**Theorem 5.** *Let $\alpha>0$, $0<\gamma<1$, $\alpha+\gamma<1$. Then as $h=1-q\to0^+$,*
$$I_q^\alpha\big[(1-t)^\gamma\big](1)
=\frac{1}{(\alpha+\gamma)\Gamma(\alpha)}
+\mathcal C(\alpha,\gamma)h^{\alpha+\gamma}+O(h), \tag{5.9}$$
*with $\mathcal C(\alpha,\gamma)$ as in (5.4) (negative). Consequently, for every $x_0>0$ and $f(t)=|t-x_0|^\gamma$,*
$$I_q^\alpha f(x_0)=I^\alpha f(x_0)
+x_0^{\alpha+\gamma}\mathcal C(\alpha,\gamma)h^{\alpha+\gamma}+O(h). \tag{5.10}$$
*Thus the error is $\Theta(h^{\alpha+\gamma})$, which is not $O(h)$.*

*Proof.* On the one hand, for $t\in(0,1)$,
$(1-t)^\gamma=\sum_{m\ge0}a_mt^m$ with $a_m=(-1)^m\binom{\gamma}{m}$, absolutely for $|t|<1$; at $t=1$ the series converges (for $\gamma>0$) to $0$. Since $I_q^\alpha[t^m](1)=R_m^{(\alpha)}(q)$ (1.5), the dominated-convergence argument of Theorem 2 (or absolute convergence for $|t|<1$ and continuity at endpoints) gives
$I_q^\alpha[(1-t)^\gamma](1)=\sum_{m\ge0}a_mR_m^{(\alpha)}(q)$.
Lemma 5 with $\varepsilon=-\log q=h+O(h^2)$ and $\varepsilon^{\alpha+\gamma}=h^{\alpha+\gamma}(1+O(h))$ gives (5.9) (the difference $\varepsilon^{\alpha+\gamma}-h^{\alpha+\gamma}=O(h^{\alpha+\gamma+1})=o(h)$ since $\alpha+\gamma+1>1$). For (5.10), write $t=x_0s$ in the diagonal action (or scale the Jackson $q$-integral, which is homogeneous): with $f(t)=|t-x_0|^\gamma=(x_0-t)^\gamma$ for $0\le t\le x_0$,
$I_q^\alpha f(x_0)=x_0^{\alpha+\gamma}I_q^\alpha[(1-s)^\gamma](1)$,
and similarly $I^\alpha f(x_0)=x_0^{\alpha+\gamma}/((\alpha+\gamma)\Gamma(\alpha))$. Finally $\Gamma(-\gamma)<0$ for $0<\gamma<1$ and the integral in (5.4) is positive because $1-e^{-t}<t$ for $t>0$, so $\mathcal C(\alpha,\gamma)<0$. $\square$

---

## 6. Fractional $q$-derivatives of order $\alpha>1$ on $C^m$ data

Throughout this section $0<q<1$ is real, $\alpha>0$ is noninteger, $m=\lfloor\alpha\rfloor+1$, $\beta=m-\alpha\in(0,1)$.

**Lemma 7 (Caputo--Riemann--Liouville relation on $C^m$).** *For every $f\in C^m([0,X])$ and every $x\in(0,X]$,*
$$D_q^\alpha f(x)=D_q^mI_q^\beta f(x)={}^{C}D_q^\alpha f(x)
+\sum_{k=0}^{m-1}\frac{D_q^kf(0)}{\Gamma_q(k+1-\alpha)}\,x^{k-\alpha}, \tag{6.1}$$
*where $D_q^kf(0):=\lim_{x\downarrow0}D_q^kf(x)=\frac{[k]_q!}{k!}f^{(k)}(0)$ for $0\le k\le m$.*

*Proof.* For a polynomial $p$ the identity is the archived analytic relation (1.9). Let $f\in C^m([0,X])$ and choose polynomials $p_j\to f$ in $C^m([0,X])$ (Weierstrass). We pass to the limit in each term of (1.9) for $p_j$, at a fixed $x\in(0,X]$:
* $D_q^k p_j(0)=\frac{[k]_q!}{k!}p_j^{(k)}(0)\to\frac{[k]_q!}{k!}f^{(k)}(0)$. The equality $D_q^k g(0)=\frac{[k]_q!}{k!}g^{(k)}(0)$ for $g\in C^m$ follows from the positive-measure representation (S3): $D_q^kg(x)=\int_{[q^k,1]}g^{(k)}(xs)\,d\mu_{q,k}(s)\to\mu_{q,k}([q^k,1])g^{(k)}(0)=\frac{[k]_q!}{k!}g^{(k)}(0)$ as $x\downarrow0$.
* $I_q^\beta p_j\to I_q^\beta f$ uniformly on $[0,X]$, by the operator norm bound in (S3).
* $D_q^m I_q^\beta p_j\to D_q^m I_q^\beta f$ uniformly on $[a,X]$ for every $a>0$: indeed $D_q^m$ is a finite linear combination of terms $x^{-m}g(q^j x)$ ($0\le j\le m$) with coefficients depending on $q$, hence bounded on $C[0,X]\to C[a,X]$, and $I_q^\beta p_j\to I_q^\beta f$ in $C[0,X]$.
* ${}^{C}D_q^\alpha p_j=I_q^\beta D_q^m p_j\to I_q^\beta D_q^mf={}^{C}D_q^\alpha f$ uniformly on $[0,X]$: by (S3), $\|D_q^m(p_j-f)\|_\infty\le \frac{[m]_q!}{m!}\|(p_j-f)^{(m)}\|_\infty\to0$, and $I_q^\beta$ is bounded on $C[0,X]$.
Letting $j\to\infty$ gives (6.1). $\square$

**Theorem 6.** *Let $\alpha>0$ noninteger, $m=\lfloor\alpha\rfloor+1$, and $f\in C^m([0,X])$. Then*
$$\lim_{q\to1^-}\sup_{0\le x\le X}\big|{}^{C}D_q^\alpha f(x)-{}^{C}D^\alpha f(x)\big|=0, \tag{6.2}$$
*and for every $0<a<X$,*
$$\lim_{q\to1^-}\sup_{a\le x\le X}\big|D_q^\alpha f(x)-D^\alpha f(x)\big|=0. \tag{6.3}$$

*Proof.* Put $\beta=m-\alpha\in(0,1)$ and $g_q=D_q^mf$, $g=f^{(m)}\in C[0,X]$. By (1.4) and (S3) (Theorem 4.2), $\|g_q-g\|_{C[0,X]}\to0$ as $q\to1^-$. By Theorem 3.2 of (S3), $I_q^\beta g\to I^\beta g$ uniformly on $[0,X]$, and by the operator norm bound,
$$\|I_q^\beta g_q-I_q^\beta g\|_\infty\le\frac{X^\beta}{\Gamma_q(\beta+1)}\|g_q-g\|_\infty\to0.$$
Hence ${}^{C}D_q^\alpha f=I_q^\beta g_q\to I^\beta g={}^{C}D^\alpha f$ uniformly on $[0,X]$, proving (6.2). For the Riemann--Liouville derivative, Lemma 7 gives (6.1), and the boundary coefficients satisfy
$D_q^kf(0)=\frac{[k]_q!}{k!}f^{(k)}(0)\to f^{(k)}(0)$ and $\Gamma_q(k+1-\alpha)\to\Gamma(k+1-\alpha)$ (which is finite and nonzero because $\alpha\notin\mathbb N$ and $0\le k\le m-1$; note $k+1-\alpha\notin\mathbb Z_{\le0}$ unless $\alpha\in\mathbb N$). Thus the finite sum in (6.1) tends to
$\sum_{k=0}^{m-1}f^{(k)}(0)x^{k-\alpha}/\Gamma(k+1-\alpha)$ uniformly on $[a,X]$ for every $a>0$ (each term $x^{k-\alpha}$ is continuous there; exponent $k-\alpha\le m-1-\alpha<0$ is bounded on $[a,X]$). Combining with (6.2) and the classical relation (1.10) gives (6.3). $\square$

**Remark 8.** For $0<\alpha<1$ this recovers Theorem 5.3 of volume II (which assumed $f\in C^1$), and it extends the analytic theorem (volume II Theorem 5.2) to the intermediate $C^m$ scale for every $\alpha>1$. In the analytic case the sharp rate is supplied by Theorem 2 together with the expansion of the boundary terms in (6.1). For $f\in C^m$ with only continuous $f^{(m)}$ we do not claim a rate better than qualitative convergence; the modulus of continuity of $f^{(m)}$ enters through the positive-measure bound
$\|D_q^mf-f^{(m)}\|_\infty\le \omega_{f^{(m)}}((1-q^m)X)+O(1-q)\|f^{(m)}\|_\infty$ from the proof of (S3) Theorem 4.2.

**Corollary 6.1 (analytic data, complex $q$, complex $\alpha$).** Let $f$ be holomorphic on $|z|<R$, $K\Subset\{\alpha\in\mathbb C:\operatorname{Re}\alpha>0,\ \alpha\notin\mathbb N\}$; then for $0<a<X<R$, as $q\to1$ with $|q|<1$, uniformly $\alpha\in K$,
$$D_q^\alpha f(x)=D^\alpha f(x)+O_K(h), \qquad
{}^{C}D_q^\alpha f(x)={}^{C}D^\alpha f(x)+O_K(h)$$
*on $[a,X]$ (and for the Caputo derivative also at $x=0$).* The leading coefficient is obtained from (2.1): for $n\ge m$,
$$\frac{\Gamma_q(n+1)\Gamma(n+1-\alpha)}{\Gamma(n+1)\Gamma_q(n+1-\alpha)}
=1-\frac h4\alpha(2n-\alpha-1)+O(h^2).$$
Indeed, the same dominated-convergence argument as in Theorem 2 applied to the series (1.5) gives the first assertion on $[a,X]$ (the terms $x^{n-\alpha}$ are bounded there), and for the Caputo derivative one combines this with the boundary terms in (6.1), whose coefficients satisfy $D_q^k f(0)=[k]_q!a_k\to k!a_k=f^{(k)}(0)$ and $\Gamma_q(k+1-\alpha)\to\Gamma(k+1-\alpha)\neq0$, both to first order in $h$ by Lemma 1 and $[k]_q=1+O(h)$.

---

## 7. Completion of proofs and remarks on the method

The proof of Theorem 2 rests on the exact product formula (1.8) (S1), which is imported from the literature and checked against the direct product in `verify.py` at 30 digits. Lemma 4 and Lemma 5 are proved here by Euler--Maclaurin; the matching argument is the only place where a real-analytic estimate (rather than algebraic manipulation) enters the $C^0$ result. Theorem 5's constant is a convergent integral; for $(\alpha,\gamma)=(0.3,0.2)$ its numerical evaluation agrees with direct summation of $I_q^\alpha[(1-t)^\gamma](1)$ to within $2\times10^{-4}$ already at $h=10^{-3}$, and in all tested cases the residual after subtracting the leading term is $O(h)$, as recorded in `verify_output.txt`.

The restriction $\alpha+\gamma<1$ in Theorem 5 is exactly the integrability threshold of $\psi(t)=t^{-\gamma-1}[(1-e^{-t})^{-\alpha}-t^{-\alpha}]$ at $t=0$. For $\alpha+\gamma>1$ the singular part is integrable only after subtracting the first-order Taylor term of $(1-e^{-t})^{-\alpha}-t^{-\alpha}$, which produces an $O(h)$ term; the numerical experiments in §8 illustrate that the leading behavior returns to $O(h)$ (e.g. for $\alpha=1.2,\gamma=0.3$ at $x=1$ the ratio $(I_q^\alpha-I^\alpha)/h^{1.5}$ grows like $h^{-1/2}$), but we do not state this as a theorem.

---

## 8. Numerical verification

`verify.py` is deterministic (mpmath at 35 decimal digits for special functions and integrals, IEEE double precision for the two long positive Jackson sums in check 6, fixed grids, no randomness) and reproduces `verify_output.txt` ending in `ALL CHECKS PASSED`. It checks:

1. **(S1) exact product formula** (1.8) against the direct $q$-Pochhammer product (1.1) for real and complex $q$ and real/complex $z$ (relative error $<10^{-25}$), and the identity $\Gamma_q(z+1)=[z]_q\Gamma_q(z)$.
2. **Lemma 1**: the first- and second-order expansions (2.1)--(2.2) at real and complex $z$, real and complex $q$ (residual after subtracting the $h^2$ term is $O(h^3)$), and the exact values at $z=3,4$.
3. **Theorem 2**: first- and second-order asymptotics (3.1)--(3.3) for $f(z)=e^z$ (the diagonal series is evaluated termwise), for real and complex $\alpha$ and real/complex $q$; the residual after the $h$ term is $O(h^2)$ with the predicted $Q_\alpha^{(2)}$ coefficient, and the residual after the $h^2$ term is $O(h^3)$.
4. **Sharpness** in Corollary 2.1: exact evaluation $I_q^\alpha1=x^\alpha/\Gamma_q(\alpha+1)$ and $I_q^1z=z^2/(1+q)$, and nonzero leading coefficient.
5. **Theorem 3**: (4.2)--(4.3) for real and complex $(\alpha,\beta)$ and real/complex $q$, including the predicted $Q_2(\alpha n+\beta)$ second-order term; fixed-$q$ radius ratio check (Lemma 3); sharpness of the $h$ coefficient.
6. **Theorem 5**: direct summation of $I_q^\alpha[(1-t)^\gamma](1)$ for several $(\alpha,\gamma)$ with $\alpha+\gamma<1$; comparison with the classical value plus $\mathcal C(\alpha,\gamma)h^{\alpha+\gamma}$ (the residual divided by $h$ is stable as $h$ halves), and the integral formula for $\mathcal C(\alpha,\gamma)$ against the finite-$h$ extrapolation; the scaled interior cusp formula (5.10) at $x_0=1/2$.
7. **Numerical check of the threshold $\alpha+\gamma$:** for $\alpha=1.2$, $\gamma=0.3$ (so $\alpha+\gamma=1.5$) the ratio $(I_q^\alpha[(1-t)^\gamma](1)-1/((\alpha+\gamma)\Gamma(\alpha)))/h^{1.5}$ grows like $h^{-1/2}$ while the difference divided by $h$ stays bounded, confirming that the leading behavior returns to $O(h)$ when $\alpha+\gamma>1$ (reported as a numerical observation, not a theorem).
8. **Theorem 6**: the $C^m$ Riemann--Liouville/Caputo relation (6.1) for a non-analytic $C^2$ function $f(t)=(t-0.3)_+^3$ at $q=0.7$, $x=0.8$ (identity to $10^{-25}$), convergence of ${}^CD_q^{3/2}f$ and $D_q^{3/2}f$ to their classical values at points $x=0.8,0.9$ for a sequence $q\to1^-$, and the analytic boundary-term identity (1.9) for polynomials/functions with nonzero boundary data.

