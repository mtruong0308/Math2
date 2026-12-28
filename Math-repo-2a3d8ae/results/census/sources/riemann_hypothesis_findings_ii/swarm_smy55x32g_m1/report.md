# Globally convergent fractional-Riesz representations of \(\log|\xi|\) summed over the zeta zeros

**Status.** The Riemann Hypothesis (RH) is an open hypothesis throughout and is never asserted or proved. All results in Sections 2--5 are unconditional. RH enters only in the explicitly labelled extension in Section 6. This report settles Open Point 3 of archived Part IV: a globally convergent fractional-Laplacian representation of \(\log|\xi|\) as a sum over all nontrivial zeros, with explicit truncation and subtraction conventions.

## 1. Conventions and notation

Let
\[
 \xi(s)=\frac12 s(s-1)\pi^{-s/2}\Gamma\!\left(\frac{s}{2}\right)\zeta(s).
\]
It is entire of order \(1\), satisfies \(\xi(1-s)=\xi(s)\) and \(\xi(0)=\xi(1)=\tfrac12\), and its zeros are the nontrivial zeros \(\rho=\beta_\rho+i\gamma_\rho\) of \(\zeta\), counted with multiplicity. Throughout, \(\mathcal Z\) denotes this multiset, and all sums over \(\rho\) count multiplicity.

For \(\sigma>1\) put
\[
 u_\sigma(t):=\log|\xi(\sigma+it)|,\qquad t\in\mathbb R .
\]
Since all zeros of \(\xi\) lie in \(0<\Re s<1\), \(u_\sigma\) is smooth on \(\mathbb R\). It has linear growth at infinity; the precise asymptotic is proved in Lemma 4.1.

For \(0<\beta<1\), let \(D_R^\beta\) be the whole-line Riesz derivative with Fourier multiplier \(|\xi|^\beta\):
\[
 \widehat{D_R^\beta f}(\xi)=|\xi|^\beta\widehat f(\xi),
 \qquad \widehat f(\xi)=\int_{\mathbb R} e^{-it\xi}f(t)\,dt,
\]
equivalently, on Schwartz functions,
\[
 D_R^\beta f(t)
 =C_{1,\beta/2}\,\operatorname{p.v.}\!\int_{\mathbb R}
   \frac{f(t)-f(y)}{|t-y|^{1+\beta}}\,dy,
 \qquad
 C_{1,\beta/2}=
 \frac{\beta\,2^{\beta-1}\Gamma\!\left(\frac{1+\beta}{2}\right)}
      {\sqrt{\pi}\,\Gamma\!\left(1-\frac{\beta}{2}\right)} .
\tag{1.1}
\]
These are exactly the conventions of archived Part IV. For \(\beta>0\) the Fourier multiplier definition extends on tempered distributions; the explicit formulas below are valid for every \(\beta>0\) unless a statement restricts \(0<\beta<1\).

We use the principal complex power \(z^{-\beta}=\exp(-\beta\Log z)\) on \(|\arg z|<\pi\).

## 2. Classical Hadamard product and two exact Riesz identities

### Lemma 2.1 (Hadamard product in symmetric pairs)
The zeros of \(\xi\), grouped into pairs \(\{\rho,1-\rho\}\), satisfy
\[
 \xi(s)=\xi(0)\prod_{\{\rho,1-\rho\}}
 \left(1-\frac{s}{\rho}\right)\left(1-\frac{s}{1-\rho}\right),
\tag{2.1}
\]
the product converging absolutely and locally uniformly. Consequently, for every \(s\in\mathbb C\) which is not a zero,
\[
 \frac{\xi'(s)}{\xi(s)}
 =\sum_{\{\rho,1-\rho\}}
 \left(\frac{1}{s-\rho}+\frac{1}{s-(1-\rho)}\right),
\tag{2.2}
\]
where each pair is summed together; the paired series is locally uniformly absolutely convergent.

**Proof.** For a pair, the factor is
\[
 Q_\rho(s)=\left(1-\frac{s}{\rho}\right)
          \left(1-\frac{s}{1-\rho}\right)
 =1+\frac{s^2-s}{\rho(1-\rho)}.
\tag{2.3}
\]
Since \(N(T)=O(T\log T)\), we have
\[
 \sum_{\{\rho,1-\rho\}}\frac{1}{|\rho(1-\rho)|}
 \le \sum_\rho \frac{C}{1+|\gamma_\rho|^2}<\infty .
\tag{2.4}
\]
Thus \(P(s)=\prod_{\{\rho,1-\rho\}}Q_\rho(s)\) converges absolutely and locally uniformly and defines an entire function, with the same zeros and multiplicities as \(\xi\), and \(P(0)=1\). Also \(Q_\rho(1-s)=Q_\rho(s)\), hence \(P(1-s)=P(s)\).

Set \(f(s)=\xi(s)/(\xi(0)P(s))\). Then \(f\) is entire and nonvanishing, \(f(0)=f(1)=1\), and \(f(1-s)=f(s)\). Since \(P\) has order at most \(1\) (for \(|s|=R\), splitting the product at \(|\gamma_\rho|\le R\) and using \(N(T)=O(T\log T)\) gives \(\log|P(s)|\le C R(\log R)^2=O(R^{1+\varepsilon})\)), Hadamard factorization gives \(f(s)=e^{a+bs}\). From \(f(0)=f(1)=1\) we get \(a=0\) and \(e^b=1\), while \(f(1-s)=f(s)\) forces \(e^{b(1-s)}=e^{bs}\) for all \(s\), hence \(b=0\). Thus \(f\equiv1\), proving (2.1). Formula (2.2) follows by logarithmic differentiation; the pair sum is dominated by \(C/|\rho|^2\) on compact sets avoiding zeros. \(\square\)

### Lemma 2.2 (Riesz derivative of a shifted logarithm and of a Poisson kernel)
Let \(0<\beta<1\), \(a\in\mathbb R\), \(b>0\). As distributions (and as functions for \(b>0\)),
\[
 D_R^\beta\log|t-a+ib|
 =-\Gamma(\beta)\,\Re\bigl(b+i(t-a)\bigr)^{-\beta},
\tag{2.5}
\]
and
\[
 D_R^\beta\left(\frac{b}{(t-a)^2+b^2}\right)
 =\Gamma(\beta+1)\,\Re\bigl(b+i(t-a)\bigr)^{-\beta-1}.
\tag{2.6}
\]
More generally, (2.5)--(2.6) hold for every \(\beta>0\) by the Fourier integral computation below.

**Proof.** With the Fourier convention above,
\[
 \mathcal F\bigl[\log|t+ib|\bigr](\xi)
 =-\pi\,\frac{e^{-b|\xi|}}{|\xi|}
 \qquad(\xi\ne0),
\tag{2.7}
\]
since \(\partial_b\log|t+ib|=b/(t^2+b^2)\) and \(\mathcal F[b/(t^2+b^2)](\xi)=\pi e^{-b|\xi|}\), while \(\mathcal F[\log|t|]=-\pi/|\xi|\) in the finite-part sense. Multiplication by \(|\xi|^\beta\) therefore yields
\[
 D_R^\beta\log|t+ib|
 =-\frac{1}{2\pi}\int_{\mathbb R}\pi |\xi|^{\beta-1}e^{-b|\xi|}e^{it\xi}\,d\xi
 =-\int_0^\infty \xi^{\beta-1}e^{-b\xi}\cos(t\xi)\,d\xi .
\]
For \(0<\beta<1\) the last integral converges absolutely at \(0\) and \(\infty\). The standard Gamma integral
\[
 \int_0^\infty \xi^{\beta-1}e^{-b\xi}\cos(c\xi)\,d\xi
 =\Gamma(\beta)\,\Re(b-ic)^{-\beta}
 \qquad(b>0)
\tag{2.8}
\]
gives (2.5) after the translation \(t\mapsto t-a\). Differentiating (2.5) with respect to \(b\), noting
\[
 \partial_b\log|t-a+ib|=\frac{b}{(t-a)^2+b^2},
\]
and using \((b+i(t-a))^{-\beta}\) derivative \(-\beta(b+i(t-a))^{-\beta-1}\) gives (2.6). The same integral converges for every \(\beta>0\) because of the factor \(e^{-b|\xi|}\). \(\square\)

### Lemma 2.3 (Zero-sum tail estimates)
Let \(\eta>0\). There is \(C_\eta>0\) such that for all \(T\ge2\),
\[
 \sum_{\substack{\rho\in\mathcal Z\\|\gamma_\rho|>T}}|\gamma_\rho|^{-1-\eta}
 \le C_\eta T^{-\eta}\log T,
\tag{2.9}
\]
and consequently, for every \(R>0\),
\[
 \sup_{|t|\le R}\ \sum_{\substack{\rho\in\mathcal Z\\|\gamma_\rho|>T}}
 (1+|t|)\,|\gamma_\rho|^{-1-\eta}
 \le C_{\eta,R}\,T^{-\eta}\log T .
\tag{2.10}
\]
Moreover,
\[
 \sum_{\rho\in\mathcal Z}\frac{1}{1+|\gamma_\rho|^2}<\infty .
\tag{2.11}
\]

**Proof.** Let \(N(T)=\#\{\rho:0<\Im\rho\le T\}\) with multiplicity. The classical Riemann--von Mangoldt formula gives \(N(T)=O(T\log T)\); moreover \(N(T+1)-N(T)=O(\log(T+2))\). By summation by parts (Stieltjes integration against \(dN\)),
\[
 \sum_{|\gamma|>T}|\gamma|^{-1-\eta}
 \le 2\int_T^\infty t^{-1-\eta}\,dN(t)
 =2T^{-1-\eta}N(T)
 +2(1+\eta)\int_T^\infty t^{-2-\eta}N(t)\,dt
 =O_\eta(T^{-\eta}\log T).
\]
This proves (2.9) and (2.10); (2.11) is the case \(T=0,\eta=1\). \(\square\)

## 3. Global zero representation on one vertical line

Here is the first main result: an explicitly subtracted, absolutely convergent series over all nontrivial zeros representing the fractional Riesz derivative of \(\log|\xi(\sigma+i\cdot)|\) modulo the unavoidable additive constant.

### Theorem 3.1 (Renormalized global zero expansion)
Assume \(\sigma>1\) and \(0<\beta<1\). For every \(t\in\mathbb R\) define
\[
 \boxed{\;
 \mathcal F_{\beta,\sigma}(t)
 :=-\Gamma(\beta)\sum_{\rho\in\mathcal Z}
 \left[
   \Re\left((\sigma-\beta_\rho)+i(t-\gamma_\rho)\right)^{-\beta}
   -\cos\!\left(\frac{\pi\beta}{2}\right)|\gamma_\rho|^{-\beta}
 \right].
 \;}
\tag{3.1}
\]
Then:

1. The series (3.1) converges absolutely and locally uniformly on \(\mathbb R\), and defines a \(C^\infty\) (indeed real-analytic) function of \(t\).
2. For every \(R>0\) the symmetric cutoff \(|\gamma_\rho|\le T\) satisfies the explicit truncation bound
   \[
    \sup_{|t|\le R}
    \left|
    \mathcal F_{\beta,\sigma}(t)
    +\Gamma(\beta)\!\!\sum_{\substack{\rho\in\mathcal Z\\|\gamma_\rho|\le T}}
      \Re\left((\sigma-\beta_\rho)+i(t-\gamma_\rho)\right)^{-\beta}
    -\Gamma(\beta)\cos\!\left(\frac{\pi\beta}{2}\right)
      \sum_{\substack{\rho\in\mathcal Z\\0<|\gamma_\rho|\le T}}
      |\gamma_\rho|^{-\beta}
    \right|
    \le C_{\beta,\sigma,R}\,\frac{\log(e+T)}{T^\beta}.
   \tag{3.2}
   \]
   In particular, \(\mathcal F_{\beta,\sigma}\) is the limit of the explicitly subtracted symmetric-cutoff sums in (3.2) as \(T\to\infty\).
3. For every \(\varphi\in C_c^\infty(\mathbb R)\) with \(\int_{\mathbb R}\varphi(t)\,dt=0\), the series can be paired term by term and
   \[
    \int_{\mathbb R}\mathcal F_{\beta,\sigma}(t)\varphi(t)\,dt
    =\int_{\mathbb R}u_\sigma(t)\,D_R^\beta\varphi(t)\,dt .
   \tag{3.3}
   \]
   Thus, in the space of tempered distributions modulo constants,
   \[
    \mathcal F_{\beta,\sigma}
    \equiv D_R^\beta u_\sigma \pmod{\mathbb C}.
   \tag{3.4}
   \]
   The additive constant is immaterial for \(D_R^\beta\), whose kernel contains all constants; the subtraction in (3.1) selects a canonical representative.

**Proof.**
**Convergence and cutoff bound.** Fix \(R>0\) and \(|t|\le R\). For \(|\gamma_\rho|\ge 3(R+\sigma)\), write \(w_\rho=(\sigma-\beta_\rho)+i(t-\gamma_\rho)\). Since \(t-\gamma_\rho\ne0\) and \(|w_\rho|\asymp|\gamma_\rho|\), the principal power has the expansion
\[
 w_\rho^{-\beta}=(-i\gamma_\rho)^{-\beta}
 \left(1+\frac{\sigma-\beta_\rho+it}{-i\gamma_\rho}\right)^{-\beta}
 =(-i\gamma_\rho)^{-\beta}+O\!\left(\frac{1+|\gamma_\rho|^{-1}}{|\gamma_\rho|^{\beta+1}}\right).
\]
Now \((-i\gamma_\rho)^{-\beta}=|\gamma_\rho|^{-\beta}e^{i\,\mathrm{sgn}(\gamma_\rho)\pi\beta/2}\), whose real part is \(\cos(\pi\beta/2)|\gamma_\rho|^{-\beta}\). Therefore the bracket in (3.1) is \(O((1+R)|\gamma_\rho|^{-\beta-1})\). By (2.9) with \(\eta=\beta>0\), the sum of absolute values of the brackets over \(|\gamma_\rho|>T\) is bounded by \(C(1+R)T^{-\beta}\log(e+T)\). This proves absolute convergence, (3.2), and, after differentiating in \(t\) (which multiplies the \(k\)-th derivative by \(O(|\gamma_\rho|^{-k})\)), real analyticity.

**Pairing identity.** Let \(\varphi\in C_c^\infty(\mathbb R)\) satisfy \(\int\varphi=0\). Put \(\psi=D_R^\beta\varphi\). Since \(\int\varphi=0\), \(\widehat\varphi(\xi)=O(|\xi|)\) near \(0\), hence \(\psi\in L^1(\mathbb R)\) and in fact
\[
 |\psi(t)|=O(|t|^{-2-\beta})\qquad(|t|\to\infty),
 \tag{3.5}
\]
and \(\int_{\mathbb R}\psi(t)\,dt=\widehat\psi(0)=0\). Also
\[
 \int_{\mathbb R}u_\sigma(t)\psi(t)\,dt<\infty
\]
because \(u_\sigma(t)=O(|t|)\) by Lemma 4.1 below and (3.5) gives an integrable product.

For a pair \(\{\rho,1-\rho\}\), write
\[
 L_{\{\rho\}}(t):=
 \log\left|\left(1-\frac{\sigma+it}{\rho}\right)
                 \left(1-\frac{\sigma+it}{1-\rho}\right)\right|
 =\log|Q_\rho(\sigma+it)|.
\]
From (2.3), uniformly for \(t\) in the compact support of \(\varphi\),
\[
 |L_{\{\rho\}}(t)|\le \frac{C_\varphi}{|\rho(1-\rho)|}
 \qquad(|\gamma_\rho|\ge3(\sigma+|\operatorname{supp}\varphi|)).
\tag{3.6}
\]
By (2.4) and dominated convergence, we may insert the absolutely convergent paired Hadamard product (2.1) for \(\xi(\sigma+it)\) into the integral against \(\psi\):
\[
 \int_{\mathbb R}u_\sigma(t)\psi(t)\,dt
 =\log|\xi(0)|\int_{\mathbb R}\psi(t)\,dt
 +\sum_{\{\rho,1-\rho\}}\int_{\mathbb R} L_{\{\rho\}}(t)\psi(t)\,dt .
\tag{3.7}
\]
The first term is zero because \(\int\psi=0\).

For each fixed pair, write
\[
 L_\rho(t):=\log\left|1-\frac{\sigma+it}{\rho}\right|
          =\log|t-z_\rho|-\log|\rho|,
 \qquad z_\rho:=\gamma_\rho+i(\sigma-\beta_\rho),
\]
so \(\Im z_\rho=\sigma-\beta_\rho>0\). By Lemma 2.2,
\[
 D_R^\beta\log|t-z_\rho|=-\Gamma(\beta)\Re
 \bigl((\sigma-\beta_\rho)+i(t-\gamma_\rho)\bigr)^{-\beta}.
\]
Since the constant \(-\log|\rho|\) is annihilated by \(D_R^\beta\) in the pairing with \(\varphi\) (as \(\int\psi=0\)), self-adjointness of \(D_R^\beta\) gives
\[
 \int_{\mathbb R}L_{\{\rho\}}(t)\psi(t)\,dt
 =
 -\Gamma(\beta)\sum_{\rho'\in\{\rho,1-\rho\}}
 \int_{\mathbb R}\Re\bigl((\sigma-\beta_{\rho'})+i(t-\gamma_{\rho'})\bigr)^{-\beta}
 \varphi(t)\,dt .
\tag{3.8}
\]
(Here one uses the symmetry \(\int fD_R^\beta\varphi=\int (D_R^\beta f)\varphi\), justified by (3.5), the logarithmic growth of \(L_\rho\), and approximation by smooth truncations.) Summing (3.8) over pairs and using \(\int\varphi=0\) to discard the subtracted constants \(-\Gamma(\beta)\cos(\pi\beta/2)|\gamma_\rho|^{-\beta}\), we obtain
\[
 \int_{\mathbb R}u_\sigma(t)\psi(t)\,dt
 =-\Gamma(\beta)\sum_{\rho\in\mathcal Z}
 \int_{\mathbb R}
 \Bigl[
   \Re\bigl((\sigma-\beta_\rho)+i(t-\gamma_\rho)\bigr)^{-\beta}
   -\cos\!\left(\frac{\pi\beta}{2}\right)|\gamma_\rho|^{-\beta}
 \Bigr]\varphi(t)\,dt .
\]
The sum is absolutely convergent by the bracket estimate above; interchanging sum and integral gives (3.3).

Finally, if a distribution annihilates every \(\varphi\in C_c^\infty\) with \(\int\varphi=0\), it is a constant distribution. Hence (3.4). \(\square\)

## 4. Pointwise zero series for the origin of the ambiguity

The constant ambiguity in Theorem 3.1 disappears after differentiating in \(\sigma\), because the Hadamard logarithmic derivative has absolutely summable pair terms. This yields an unambiguous pointwise series.

### Lemma 4.1 (Asymptotics of \(u_\sigma\))
For every fixed \(\sigma>1\),
\[
 u_\sigma(t)
 =-\frac{\pi}{4}|t|+\frac{\sigma+3}{2}\log|t|
   -\frac{\sigma}{2}\log(2\pi)+\frac12\log\pi+o(1)
 \qquad(|t|\to\infty).
\tag{4.1}
\]
In particular \(u_\sigma(t)=O(|t|)\) and, for any \(\sigma_1,\sigma_2>1\),
\[
 u_{\sigma_2}(t)-u_{\sigma_1}(t)=\frac{\sigma_2-\sigma_1}{2}\log|t|+O(1).
\tag{4.2}
\]

**Proof.** This is Stirling's formula applied to \(\Gamma((\sigma+it)/2)\):
\[
 \log\left|\Gamma\left(\frac{\sigma+it}{2}\right)\right|
 =\frac{\sigma-1}{2}\log|t|-\frac{\pi}{4}|t|-\frac{\sigma-1}{2}\log2
  +\frac12\log(2\pi)+O(|t|^{-1}),
\]
together with
\[
 \log|\tfrac12 s(s-1)|=2\log|t|+O(|t|^{-2})
\]
and \(\log|\zeta(\sigma+it)|\to0\) as \(|t|\to\infty\) (the Dirichlet series converges absolutely and uniformly on \(\Re s=\sigma>1\), and each factor oscillates to \(0\)). Collecting the \(\log|t|\)-coefficients gives \((\sigma-1)/2+2=(\sigma+3)/2\). \(\square\)

### Theorem 4.2 (Absolutely convergent pointwise series)
Let \(\sigma>1\) and \(\beta>0\). For every \(t\in\mathbb R\),
\[
 \boxed{\;
 D_R^\beta\bigl(\partial_\sigma u_\sigma\bigr)(t)
 =\Gamma(\beta+1)\sum_{\rho\in\mathcal Z}
 \Re\left((\sigma-\beta_\rho)+i(t-\gamma_\rho)\right)^{-\beta-1}.
 \;}
\tag{4.3}
\]
The series converges absolutely and locally uniformly on \(\mathbb R\). For every \(R>0\) and \(T\ge2\),
\[
 \sup_{|t|\le R}
 \left|
 \Gamma(\beta+1)\sum_{\substack{\rho\in\mathcal Z\\|\gamma_\rho|>T}}
 \Re\left((\sigma-\beta_\rho)+i(t-\gamma_\rho)\right)^{-\beta-1}
 \right|
 \le C_{\beta,\sigma,R}\,T^{-\beta}\log T .
\tag{4.4}
\]
Moreover, differentiating (3.1) term by term in \(\sigma\) gives the same series:
\[
 \partial_\sigma\mathcal F_{\beta,\sigma}(t)
 =\Gamma(\beta+1)\sum_{\rho\in\mathcal Z}
 \Re\left((\sigma-\beta_\rho)+i(t-\gamma_\rho)\right)^{-\beta-1}.
\tag{4.5}
\]

**Proof.** From (2.2),
\[
 \partial_\sigma u_\sigma(t)
 =\Re\frac{\xi'}{\xi}(\sigma+it)
 =\sum_{\{\rho,1-\rho\}}\Re\left(\frac{1}{\sigma+it-\rho}+\frac{1}{\sigma+it-(1-\rho)}\right).
\tag{4.6}
\]
For each \(\rho\), let \(b_\rho=\sigma-\beta_\rho>0\). Then
\[
 \Re\frac{1}{\sigma+it-\rho}
 =\frac{b_\rho}{b_\rho^2+(t-\gamma_\rho)^2},
\]
and Lemma 2.2, formula (2.6), gives
\[
 D_R^\beta\left(\Re\frac{1}{\sigma+it-\rho}\right)(t)
 =\Gamma(\beta+1)\Re\left(b_\rho+i(t-\gamma_\rho)\right)^{-\beta-1}.
\tag{4.7}
\]
For \(|\gamma_\rho|\ge3(R+\sigma)\) and \(|t|\le R\), the right side of (4.7) is \(O(|\gamma_\rho|^{-\beta-1})\). Summing over zeros with (2.9) (with \(\eta=\beta\)) proves absolute and locally uniform convergence of the series in (4.3) and the tail bound (4.4).

To justify termwise \(D_R^\beta\), truncate (4.6) at \(|\gamma_\rho|\le T\). The remainder
\[
 R_T(t):=\sum_{\substack{\{\rho,1-\rho\}\\|\gamma_\rho|>T}}
 \Re\left(\frac{1}{\sigma+it-\rho}+\frac{1}{\sigma+it-(1-\rho)}\right)
\]
satisfies \(|R_T(t)|\le C(1+|t|)\sum_{|\gamma_\rho|>T}|\rho|^{-2}\to0\) locally uniformly and is uniformly bounded by \(C(1+|t|)\) in \(T\). Hence \(R_T\to0\) in the space of tempered distributions. Since multiplication by \(|\xi|^\beta\) is continuous on tempered distributions, \(D_R^\beta R_T\to0\) in \(\mathcal S'\). The finite truncations converge pointwise to the absolutely convergent smooth series in (4.3); therefore (4.3) holds as distributions and hence pointwise. Formula (4.5) follows by termwise differentiation in \(\sigma\) of the absolutely convergent series (3.1):
\[
 \partial_\sigma\Re\left(b_\rho+i(t-\gamma_\rho)\right)^{-\beta}
 =-\beta\,\Re\left(b_\rho+i(t-\gamma_\rho)\right)^{-\beta-1},
\]
while the subtraction term in (3.1) is independent of \(\sigma\). \(\square\)

As an immediate consequence, the constant relating \(\mathcal F_{\beta,\sigma}\) and \(D_R^\beta u_\sigma\) in (3.4) is independent of \(\sigma\) as well as of \(t\).

## 5. Unambiguous pointwise representation of logarithms on differences of vertical lines

The linear growth of \(u_\sigma\) at infinity is exactly what prevents \(D_R^\beta u_\sigma\) from being defined by a convergent pointwise Marchaud integral for \(0<\beta\le1\). Taking the difference of two vertical lines cancels the linear term and leaves only logarithmic growth, for which the Marchaud integral converges absolutely.

### Theorem 5.1 (Pointwise global zero-series representation of \(u_{\sigma_2}-u_{\sigma_1}\))
Let \(\sigma_1,\sigma_2>1\) and \(0<\beta<1\). Then \(f_{\sigma_1,\sigma_2}:=u_{\sigma_2}-u_{\sigma_1}\) has logarithmic growth at infinity, its Marchaud fractional Riesz derivative \(D_R^\beta f_{\sigma_1,\sigma_2}\) is well defined pointwise and equals the absolutely convergent zero sum
\[
 \boxed{\;
 D_R^\beta\bigl(u_{\sigma_2}-u_{\sigma_1}\bigr)(t)
 =\Gamma(\beta)\sum_{\rho\in\mathcal Z}
 \Re\left[
  \bigl((\sigma_1-\beta_\rho)+i(t-\gamma_\rho)\bigr)^{-\beta}
 -\bigl((\sigma_2-\beta_\rho)+i(t-\gamma_\rho)\bigr)^{-\beta}
 \right].
 \;}
\tag{5.1}
\]
For every \(R>0\) the truncation at \(|\gamma_\rho|\le T\) satisfies
\[
 \sup_{|t|\le R}
 \left|
 \Gamma(\beta)\sum_{\substack{\rho\in\mathcal Z\\|\gamma_\rho|>T}}
 \Re\left[
  \bigl((\sigma_1-\beta_\rho)+i(t-\gamma_\rho)\bigr)^{-\beta}
 -\bigl((\sigma_2-\beta_\rho)+i(t-\gamma_\rho)\bigr)^{-\beta}
 \right]
 \right|
 \le C_{\beta,\sigma_1,\sigma_2,R}\,T^{-\beta}\log T .
\tag{5.2}
\]

**Proof.** By (4.2), \(f_{\sigma_1,\sigma_2}(t)=\frac{\sigma_2-\sigma_1}{2}\log|t|+O(1)\) as \(|t|\to\infty\). Hence for fixed \(t\),
\[
 \frac{f_{\sigma_1,\sigma_2}(t)-f_{\sigma_1,\sigma_2}(y)}{|t-y|^{1+\beta}}
 =O\!\left(\frac{1+\log(1+|y|)}{(1+|y|)^{1+\beta}}\right)
 \qquad(|y|\to\infty),
\]
which is integrable since \(\beta>0\); near \(y=t\) the function is \(C^1\). Thus the Marchaud integral (1.1) converges absolutely and defines \(D_R^\beta f_{\sigma_1,\sigma_2}(t)\) pointwise.

Integrating (4.3) in \(\sigma\) from \(\sigma_1\) to \(\sigma_2\) gives (formally, and rigorously either by Fubini for the absolutely convergent Marchaud integral or, equivalently, by subtracting (3.1) at \(\sigma_2\) and \(\sigma_1\) and using that the additive constant in (3.4) is independent of \(\sigma\) by (4.5))
\[
 D_R^\beta(u_{\sigma_2}-u_{\sigma_1})(t)
 =\Gamma(\beta+1)\sum_{\rho}\Re\int_{\sigma_1}^{\sigma_2}
 \bigl((\tau-\beta_\rho)+i(t-\gamma_\rho)\bigr)^{-\beta-1}\,d\tau .
\]
For each \(\rho\), the integrand is the \(\tau\)-derivative of
\[
 -\frac{1}{\beta}\bigl((\tau-\beta_\rho)+i(t-\gamma_\rho)\bigr)^{-\beta},
\]
and therefore
\[
 \Gamma(\beta+1)\int_{\sigma_1}^{\sigma_2}
 \bigl((\tau-\beta_\rho)+i(t-\gamma_\rho)\bigr)^{-\beta-1}d\tau
 =\Gamma(\beta)\left[
  \bigl((\sigma_1-\beta_\rho)+i(t-\gamma_\rho)\bigr)^{-\beta}
 -\bigl((\sigma_2-\beta_\rho)+i(t-\gamma_\rho)\bigr)^{-\beta}\right].
\]
This proves (5.1). For large \(|\gamma_\rho|\), the mean-value theorem applied to \(b\mapsto(b+i(t-\gamma_\rho))^{-\beta}\) shows that the difference of the two powers is
\[
 O\!\left(\frac{|\sigma_2-\sigma_1|}{|\gamma_\rho|^{\beta+1}}\right)
\]
uniformly for \(|t|\le R\) and \(|\gamma_\rho|\ge3(R+\sigma_2)\). Summing with (2.9) gives (5.2). \(\square\)

## 6. Extension under RH

Assume RH: every nontrivial zero has \(\rho=\frac12+i\gamma\) with \(\gamma\in\mathbb R\setminus\{0\}\), and zeros of equal imaginary part coincide with multiplicity. Then \(\sigma-\beta_\rho=\sigma-\frac12>0\) for every \(\sigma>\frac12\). The proofs of Lemmas 2.1--2.3, Theorems 3.1, 4.2 and 5.1 only used \(b_\rho=\sigma-\beta_\rho>0\), zero counting, and \(N(T)=O(T\log T)\). Hence, under RH:

* the series (3.1) and (5.1) converge absolutely and give the same identities for every \(\sigma>1/2\) (and for \(\sigma>1/2\) the line \(s=\sigma+it\) contains no zeros);
* the pointwise series (4.3) holds for every \(\sigma>1/2\);
* by the functional equation \(|u_\sigma(t)|=|u_{1-\sigma}(t)|\), the same representation for the difference (5.1) holds for all \(\sigma_1,\sigma_2\in\mathbb R\setminus\{\frac12\}\) with both on the same side of \(\frac12\), after replacing \(\sigma_j\) by \(1-\sigma_j\) if necessary.

No simplicity of zeros is assumed; multiplicities are included by summation over \(\mathcal Z\). RH is used here only as an explicit hypothesis and is not proved.

## 7. Numerical verification

The deterministic script `verify.py` checks, using the first 80 known zero ordinates and standard quadrature:

1. Lemma 2.2, formula (2.5), by direct Marchaud integration for \(\log|t-a+ib|\);
2. formula (2.6) for the Poisson kernel;
3. the paired Hadamard product (2.1) at \(s=2+1.3i\), and convergence of its truncations;
4. the paired Hadamard logarithmic derivative (2.2) against the direct value of \(\Re(\xi'/\xi)\);
5. absolute convergence and cutoff decay in Theorem 3.1 for two values of \(t\);
6. the algebraic \(\sigma\)-derivative relation (4.5) by finite differences of the finite sums;
7. the pointwise difference formula (5.1) against direct Marchaud integration of \(u_3-u_2\), including convergence in the zero cutoff.

The saved output ends with `ALL CHECKS PASSED`. Numerical agreement is corroboration only; it is not used as a proof.

## 8. Scope and limitations

* **No proof of RH.** RH appears only as an explicitly labelled hypothesis in Section 6.
* **One-dimensional vertical fractional Laplacian.** The operator \(D_R^\beta\) acts in the imaginary coordinate \(t\) on a vertical line \(s=\sigma+it\). A two-dimensional fractional Laplacian in the \(s\)-plane is not treated here.
* **Modulo constants.** For a single vertical line, \(u_\sigma\) has linear growth and the kernel of \(D_R^\beta\) contains constants, so the exact statement is necessarily modulo an additive constant; Theorem 3.1 fixes a canonical representative by the explicit subtraction (3.1), and Theorem 5.1 removes the ambiguity by taking differences of two vertical lines.
* **Not a zero-free-region criterion.** These are exact structural zero-sum representations, not a quantitative converse estimate on zero-free regions.
* **Truncation constants.** The constants in (3.2), (4.4), (5.2) depend on \(\beta\), \(\sigma\) (and \(R\)); they are universal but not numerically optimized. The main algebraic constants \(\Gamma(\beta)\), \(\Gamma(\beta+1)\), \(\cos(\pi\beta/2)\) are explicit.
* **Literature priority.** No literature-priority claim is made.
