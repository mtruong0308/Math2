# d2 — Misner equal-mass throat geometry: exact throat area, irreducible mass, binding inequality, and asymptotic expansions

**Status key:** (P) proved in this report; (C) checked to high precision in `verify.py` (`verify_output.txt`); (L) classical/archived input with provenance in `sources.md`.

## 0. The result in one paragraph

For the equal-mass Misner time-symmetric vacuum initial-data family of the archived report `swarm_smy5jvgwv_m6` (parameter \(\beta>0\), length scale \(a>0\), bispherical conformal factor \(\Phi\), metric \(g=\Phi^4 h\), throats \(u=\pm\beta\)), we prove the following exact throat-geometry results. The two throats are isometric; let \(A_{\rm th}(\beta,a)\) be the area of either one and put
\[
B(\beta):=\frac{A_{\rm th}(\beta,a)}{16\pi a^2}.
\]
Then \(B\) is independent of \(a\), and the exact absolutely convergent representations
\[
B(\beta)=\frac12\int_{-1}^{1}
\left(\sum_{l=0}^{\infty}\frac{P_l(x)}{\sinh((l+\tfrac12)\beta)}\right)^4dx
=8q^2\int_{-1}^{1}
\left(\sum_{j=0}^{\infty}q^j D_j(x,q)\right)^4dx ,
\qquad q=e^{-\beta},\qquad
D_j(x,q):=(1-2q^{2j+1}x+q^{4j+2})^{-1/2},
\]
hold for every \(\beta>0\). As a function of \(q\in(0,1)\), \(B\) is real analytic on the unit disc and has the exact all-order far-separation expansion
\[
B(\beta)=16q^2+64q^3+192q^4+384q^5+704q^6+1152q^7
+\frac{8896}{5}q^8+\frac{12672}{5}q^9+\frac{124128}{35}q^{10}+O(q^{11}),
\]
with all Taylor coefficients \(c_n\in\mathbb Q\) given explicitly by (3.3) below. The irreducible mass per throat is
\[
M_{\rm irr}(\beta,a):=\sqrt{\frac{A_{\rm th}}{16\pi}}=a\sqrt{B(\beta)},
\qquad
S_{\rm th}:=\frac{A_{\rm th}}4=4\pi M_{\rm irr}^2,
\]
and the binding energy is defined by \(E_b:=2M_{\rm irr}-M_{\rm ADM}\). Combining the archived \(M_{\rm ADM}=4aS(\beta)\), \(S(\beta)=\sum_{n\ge1}\operatorname{csch}(n\beta)\), with the exact Cauchy-Schwarz identity and the strictly positive Lambert-series inequality \(Q(\beta)>2S(\beta)\) proved in Section 2 gives the sharp strict area–mass inequality
\[
\boxed{\;A_{\rm th}(\beta,a)>4\pi M_{\rm ADM}(\beta,a)^2\;}\qquad(\beta>0),
\]
equivalently
\[
M_{\rm ADM}<2M_{\rm irr},\qquad E_b>0,\qquad
\frac{M_{\rm irr}}{M_{\rm ADM}}>\frac12 ,
\]
and the factor \(1/2\) is sharp: \(M_{\rm irr}/M_{\rm ADM}\to1/2\) as \(\beta\to\infty\). Near contact (\(\beta\to0^+\)), with the complete elliptic integral of the first kind \(K(k)=\int_0^{\pi/2}(1-k^2\sin^2\theta)^{-1/2}d\theta\) and
\[
J_4:=4\int_0^1 u\,K(u)^4\,du
=\int_0^\pi K(\cos(\eta/2))^4\sin\eta\,d\eta
=46.2215888842000430043746921069\ldots,
\]
we prove
\[
\boxed{\;A_{\rm th}(\beta,a)=\frac{8\pi a^2J_4}{\beta^4}
+O\!\left(\frac{a^2}{\beta^3}\log^4\frac{2}{\beta}\right)\quad(\beta\to0^+),\;}
\]
hence
\[
M_{\rm irr}(\beta,a)=\frac{a\sqrt{J_4/2}}{\beta^2}
\left(1+O\!\left(\beta\log^4\frac{2}{\beta}\right)\right),
\qquad
E_b=\frac{2a\sqrt{J_4/2}}{\beta^2}
\left(1+O\!\left(\beta\log^4\frac{2}{\beta}\right)\right),
\]
so \(E_b/M_{\rm ADM}\sim \frac{\sqrt{J_4/2}}{2}\,\bigl(\beta\log(1/\beta)\bigr)^{-1}\to\infty\). Finally, both \(A_{\rm th}\) and \(M_{\rm irr}\) (and \(S_{\rm th}\)) are strictly decreasing functions of \(\beta\in(0,\infty)\). All statements are exact identities or rigorous asymptotics; `verify.py` checks the symbolic series, the coefficient identities and arithmetic inequalities, the elliptic moment \(J_4\), direct quadratures, the far \(q\)-series, the near-contact leading term and the strict bounds.

---

## 1. Setup and exact representations

We use the notation and definitions of the archived report `results/two_black_hole_merger_findings/swarm_smy5jvgwv_m6/report.md` (there denoted d7/m6), which we do not re-prove. In particular, with \(u\in[-\beta,\beta]\), \(\eta\in[0,\pi]\), \(x=\cos\eta\), and
\[
\Phi(u,\eta)=\sqrt a\sum_{n\in\mathbb Z}
\bigl(\cosh(u+2n\beta)-\cos\eta\bigr)^{-1/2},
\qquad
g=\Phi^4\bigl(du^2+d\eta^2+\sin^2\eta\,d\varphi^2\bigr),
\tag{1.1}
\]
the two minimal throats are \(\Sigma_\pm=\{u=\pm\beta\}\), related by the isometry \(u\mapsto-u\), and the archived \(M_{\rm ADM}=4aS(\beta)\) is the ADM mass measured at either of the two isometric asymptotic ends. On \(\Sigma_+\) the induced metric is
\[
g|_{\Sigma_+}=\Phi(\beta,\eta)^4(d\eta^2+\sin^2\eta\,d\varphi^2),
\]
so
\[
A_{\rm th}(\beta,a)=2\pi\int_0^\pi\Phi(\beta,\eta)^4\sin\eta\,d\eta
=2\pi\int_{-1}^{1}\Phi(\beta,\arccos x)^4\,dx. \tag{1.2}
\]

**Lemma 1.1 (paired sine and Legendre representations on a throat).** For all \(\beta>0\), \(\eta\in[0,\pi]\), and \(x=\cos\eta\),
\[
\Phi(\beta,\eta)
=\sqrt{2a}\sum_{k=0}^{\infty}
\left(\sinh^2\!\Big((k+\tfrac12)\beta\Big)+\sin^2\frac{\eta}{2}\right)^{-1/2}
\tag{1.3}
\]
and
\[
\Phi(\beta,\eta)
=\sqrt{2a}\sum_{l=0}^{\infty}
\frac{P_l(x)}{\sinh\!\big((l+\tfrac12)\beta\big)} , \tag{1.4}
\]
where \(P_l\) are the Legendre polynomials. Both series converge absolutely and uniformly on \([0,\pi]\) for every fixed \(\beta>0\).

*Proof.* In (1.1) at \(u=\beta\), group the terms \(n\) and \(-n-1\); their arguments are \(\pm(2n+1)\beta\), and \(\cosh\) is even. For \(m=2k+1\),
\[
\cosh(m\beta)-\cos\eta
=2\left(\sinh^2\frac{m\beta}{2}+\sin^2\frac{\eta}{2}\right)
=2\left(\sinh^2\!\Big((k+\tfrac12)\beta\Big)+\sin^2\frac{\eta}{2}\right),
\]
which gives (1.3) because the two paired terms contribute \(2/\sqrt{2(\cdots)}=\sqrt2/(\cdots)^{1/2}\).

For (1.4), use the Legendre generating function
\[
(1-2xt+t^2)^{-1/2}=\sum_{l=0}^\infty P_l(x)t^l\qquad(|t|<1,\ x\in[-1,1]).
\]
With \(t=e^{-|w|}\) and \(x=\cos\eta\), one has
\(1-2xe^{-|w|}+e^{-2|w|}=2e^{-|w|}(\cosh w-x)\), hence
\[
(\cosh w-\cos\eta)^{-1/2}
=\sqrt2\sum_{l=0}^{\infty}P_l(x)e^{-(l+\tfrac12)|w|}.
\tag{1.5}
\]
Inserting (1.5) into (1.1) with \(u=\beta\), interchanging sum over \(n\) and \(l\) (justified below by absolute convergence), and using
\[
\sum_{n\in\mathbb Z}e^{-(l+\tfrac12)|(2n+1)\beta|}
=2\sum_{k=0}^\infty e^{-(2k+1)(l+\tfrac12)\beta}
=\frac{1}{\sinh((l+\tfrac12)\beta)},
\]
gives (1.4). Absolute and uniform convergence follow from \(|P_l(x)|\le1\) and
\(\operatorname{csch}((l+\tfrac12)\beta)=O(e^{-(l+\tfrac12)\beta})\); the interchange is therefore legitimate. \(\square\)

## 2. Exact throat area and the area–mass inequality

**Theorem 2.1 (exact throat area).** Let \(P_l\) be the Legendre polynomials and define
\[
B(\beta):=\frac{A_{\rm th}(\beta,a)}{16\pi a^2}
=\frac12\int_{-1}^{1}
\left(\sum_{l=0}^{\infty}\frac{P_l(x)}{\sinh((l+\tfrac12)\beta)}\right)^4dx. \tag{2.1}
\]
Then the following absolutely convergent multiple series is also valid:
\[
B(\beta)=\frac12\sum_{l_1,l_2,l_3,l_4=0}^{\infty}
\left(\prod_{r=1}^4\frac{1}{\sinh((l_r+\tfrac12)\beta)}\right)
\int_{-1}^{1}P_{l_1}(x)P_{l_2}(x)P_{l_3}(x)P_{l_4}(x)\,dx. \tag{2.2}
\]
In particular \(A_{\rm th}\) is independent of \(\varphi\) (axisymmetry) and scales as \(a^2\).

*Proof.* Insert (1.4) into (1.2), write \(\Phi^4=(2a)^2(\sum_l \operatorname{csch}((l+\tfrac12)\beta)P_l)^4=4a^2(\cdots)^4\), and use \(\int_0^\pi f(\cos\eta)\sin\eta\,d\eta=\int_{-1}^{1}f(x)\,dx\). This yields \(A_{\rm th}=8\pi a^2\int_{-1}^{1}(\sum_l\cdots P_l)^4dx\), which is (2.1) after division by \(16\pi a^2\). To justify (2.2), expand finite partial sums and use the bound \(|P_l|\le1\) and absolute convergence of \(\sum_l\operatorname{csch}((l+\tfrac12)\beta)\); dominated convergence on the finite interval \([-1,1]\) gives the result. \(\square\)

**Theorem 2.2 (area–mass inequality).** Define
\[
Q(\beta):=\sum_{l=0}^{\infty}\frac{\operatorname{csch}^2((l+\tfrac12)\beta)}{2l+1}. \tag{2.3}
\]
Then for every \(\beta>0\),
\[
B(\beta)\ge Q(\beta)^2,\qquad Q(\beta)>2S(\beta), \tag{2.4}
\]
where \(S(\beta)=\sum_{n=1}^{\infty}\operatorname{csch}(n\beta)\) is the archived mass function, and consequently
\[
B(\beta)>4S(\beta)^2,\qquad
A_{\rm th}(\beta,a)>4\pi M_{\rm ADM}(\beta,a)^2,\qquad
M_{\rm ADM}<2M_{\rm irr}. \tag{2.5}
\]
Equivalently, \(M_{\rm ADM}/(2M_{\rm irr})=2S(\beta)/\sqrt{B(\beta)}<1\). Moreover \(Q(\beta)/S(\beta)\to2\) as \(\beta\to\infty\), so the constant in \(M_{\rm irr}/M_{\rm ADM}\ge1/2\) is sharp.

*Proof.* From (1.4) we have \(\Phi^2=2a(\sum_l a_lP_l)^2\), \(a_l=\operatorname{csch}((l+\tfrac12)\beta)\). Orthogonality \(\int_{-1}^1P_lP_m\,dx=2\delta_{lm}/(2l+1)\) gives
\[
\int_{-1}^{1}\Phi(\beta,\arccos x)^2\,dx
=2a\sum_{l=0}^{\infty}a_l^2\frac{2}{2l+1}=4aQ(\beta). \tag{2.6}
\]
Cauchy–Schwarz on \([-1,1]\) (whose length is \(2\)) gives
\[
\left(\int_{-1}^{1}\Phi^2dx\right)^2\le 2\int_{-1}^{1}\Phi^4dx.
\]
Since \(A_{\rm th}=2\pi\int_{-1}^{1}\Phi^4dx\) and \(B=A_{\rm th}/(16\pi a^2)\),
\[
16a^2Q(\beta)^2\le 2\int_{-1}^{1}\Phi^4dx=\frac{A_{\rm th}}{\pi}=16a^2B(\beta),
\]
i.e. \(B\ge Q^2\).

For \(Q>2S\), put \(q=e^{-\beta}\in(0,1)\). We use the absolutely convergent expansions
\[
\operatorname{csch}^2 x=4\sum_{m=1}^{\infty}m e^{-2mx}\quad(x>0),
\qquad
\operatorname{csch} x=2\sum_{j=0}^{\infty}e^{-(2j+1)x}\quad(x>0).
\]
In \(Q\), put \(x=(l+\tfrac12)\beta\) and \(N=(2l+1)m\); the odd number \(d=2l+1\) runs over the odd divisors of \(N\), and the coefficient of \(e^{-N\beta}=q^N\) is \(4m/d=4N/d^2\). Hence
\[
Q(\beta)=4\sum_{N=1}^{\infty}N\left(\sum_{\substack{d\mid N\\ d\ \mathrm{odd}}}\frac{1}{d^2}\right)q^N.
\]
Similarly, since every \(n\in\mathbb N\) has \(\rho(N)\) odd divisors,
\[
S(\beta)=2\sum_{N=1}^{\infty}\rho(N)q^N,
\qquad
2S(\beta)=4\sum_{N=1}^{\infty}\rho(N)q^N,
\quad
\rho(N):=\#\{d\mid N:\ d\ \mathrm{odd}\}. \tag{2.7}
\]
(Equation (2.7) is also the archived far-separation expansion of \(S\).) It remains to show
\[
N\sum_{\substack{d\mid N\\ d\ \mathrm{odd}}}\frac{1}{d^2}\ge \rho(N), \tag{2.8}
\]
with strict inequality for every \(N>1\). Write \(N=2^r m\) with \(r\ge0\) and \(m\) odd. The odd divisors of \(N\) are the divisors of \(m\), so the left side of (2.8) is
\[
\sum_{d\mid m}\frac{2^r m}{d^2}.
\]
Pair each divisor \(d\mid m\) with \(m/d\). A pair with \(d\ne m/d\) contributes
\[
2^r\left(\frac{m}{d^2}+\frac{d^2}{m}\right)\ge 2^{r+1}
\]
by AM–GM, while a self-paired divisor \(d=\sqrt m\) (only when \(m\) is a square) contributes \(2^r\). Thus the total is at least \(2^r\) per divisor, hence at least \(\rho(N)=\tau(m)\); if \(N>1\), either \(r\ge1\) (then a pair contributes \(2^{r+1}>2\)) or \(r=0,m>1\) (then there is a non-self pair with strict AM–GM inequality or a self divisor contributing \(1\) plus a non-self strict pair). Hence (2.8) is strict for \(N>1\). Multiplying by \(4q^N>0\) and summing over \(N\ge1\) gives \(Q(\beta)>2S(\beta)\). (The \(N=1\) term is equality.)

Combining \(B\ge Q^2\) and \(Q>2S\) gives \(B>4S^2\). Since \(A_{\rm th}=16\pi a^2B\) and \(M_{\rm ADM}=4aS\) (archived),
\[
A_{\rm th}>16\pi a^2\cdot4S^2=4\pi(4aS)^2=4\pi M_{\rm ADM}^2.
\]
Since \(M_{\rm irr}=\sqrt{A_{\rm th}/(16\pi)}\), this is \(M_{\rm irr}>M_{\rm ADM}/2\). Finally, from the far expansion in Section 3 (or directly from (2.7) and the series for \(Q\)), \(Q=4q+8q^2+O(q^3)\) and \(2S=4q+4q^2+O(q^3)\), so \(Q/(2S)\to1\), i.e. \(Q/S\to2\) as \(\beta\to\infty\); hence \(B/(4S^2)\to1\) and \(M_{\rm irr}/M_{\rm ADM}\to1/2\). \(\square\)

**Corollary 2.1 (entropy and binding-energy inequalities).** In geometric units (\(G=c=1\)),
\[
S_{\rm th}:=\frac{A_{\rm th}}4=4\pi M_{\rm irr}^2>\pi M_{\rm ADM}^2,\qquad
S_{\rm th}^{(2)}:=2S_{\rm th}>2\pi M_{\rm ADM}^2,
\]
and the binding energy \(E_b:=2M_{\rm irr}-M_{\rm ADM}\) is strictly positive for all \(\beta>0\).

*Proof.* Immediate from \(M_{\rm irr}>M_{\rm ADM}/2\) and \(S_{\rm th}=A_{\rm th}/4=4\pi M_{\rm irr}^2\). \(\square\)

**Proposition 2.1 (strict monotonicity and limits).** For fixed \(a>0\), \(A_{\rm th}(\beta,a)\), \(M_{\rm irr}(\beta,a)\) and \(S_{\rm th}(\beta,a)\) are strictly decreasing functions of \(\beta\in(0,\infty)\), with
\[
\lim_{\beta\to0^+}A_{\rm th}=+\infty,\qquad \lim_{\beta\to\infty}A_{\rm th}=0.
\]
*Proof.* In (1.3), for each fixed \(k\) and \(\eta\), the summand
\([\sinh^2((k+\tfrac12)\beta)+\sin^2(\eta/2)]^{-1/2}\) is strictly decreasing in \(\beta>0\) because \(\sinh\) is strictly increasing on \((0,\infty)\). Hence \(\Phi(\beta,\eta)\) and therefore \(\Phi(\beta,\eta)^4\) are strictly decreasing pointwise for every \(\eta\in(0,\pi)\); integrating against \(\sin\eta>0\) gives strict decrease of \(A_{\rm th}\). The limits follow from the near-contact asymptotic of Section 4 and the far series of Section 3. \(\square\)

## 3. Exact far-separation expansion

Let \(q=e^{-\beta}\in(0,1)\). The following is an exact convergent expansion, not merely an asymptotic one inside the unit disc.

**Theorem 3.1 (\(q\)-series for the throat area).** For \(0<q<1\),
\[
B(\beta)=8q^2\int_{-1}^{1}\left(\sum_{j=0}^{\infty}q^j D_j(x,q)\right)^4dx,
\qquad
D_j(x,q)=(1-2q^{2j+1}x+q^{4j+2})^{-1/2}. \tag{3.1}
\]
As a function of the complex variable \(q\), \(B\) is holomorphic in \(|q|<1\) and has the Taylor expansion
\[
B(\beta)=\sum_{n=2}^{\infty}c_n q^n,\qquad c_n\in\mathbb Q, \tag{3.2}
\]
with the explicit finite-sum formula, for \(m=n-2\ge0\),
\[
c_{m+2}=8\sum_{\substack{j_1,\dots,j_4\ge0,\ l_1,\dots,l_4\ge0\\
j_1+\cdots+j_4+\sum_{r=1}^{4}(2j_r+1)l_r=m}}
\int_{-1}^{1}\prod_{r=1}^{4}P_{l_r}(x)\,dx. \tag{3.3}
\]
The first coefficients are
\[
\begin{aligned}
B(\beta)={}&16q^2+64q^3+192q^4+384q^5+704q^6+1152q^7
+\frac{8896}{5}q^8\\
&+\frac{12672}{5}q^9+\frac{124128}{35}q^{10}+O(q^{11}).
\end{aligned} \tag{3.4}
\]
Consequently, with the archived \(M_{\rm ADM}=4aS(\beta)\), the individual irreducible mass and the binding energy satisfy
\[
\begin{aligned}
M_{\rm irr}(\beta,a)=a\Big(&4q+8q^2+16q^3+16q^4+24q^5+32q^6
+\frac{152}{5}q^7+32q^8+\frac{404}{7}q^9+O(q^{10})\Big),\\
E_b(\beta,a):=2M_{\rm irr}-M_{\rm ADM}
=a\Big(&8q^2+16q^3+24q^4+32q^5+48q^6
+\frac{224}{5}q^7+56q^8+\frac{640}{7}q^9+O(q^{10})\Big),
\end{aligned} \tag{3.5}
\]
and
\[
\frac{E_b}{M_{\rm ADM}}=q+O(q^2)\longrightarrow0\qquad(\beta\to\infty). \tag{3.6}
\]

*Proof.* From \(\operatorname{csch}((l+\tfrac12)\beta)
=2q^{l+1/2}/(1-q^{2l+1})=2\sum_{j=0}^{\infty}q^{l+1/2+j(2l+1)}\) for \(0<q<1\),
\[
\sum_{l=0}^{\infty}\operatorname{csch}((l+\tfrac12)\beta)P_l(x)
=2\sqrt q\sum_{j=0}^{\infty}q^j\sum_{l=0}^{\infty}(q^{2j+1})^lP_l(x)
=2\sqrt q\sum_{j=0}^{\infty}q^jD_j(x,q),
\]
where the last equality is the Legendre generating function with \(t=q^{2j+1}\). Inserting into (2.1) gives (3.1) because \((2\sqrt q)^4=16q^2\) and \(\frac12\cdot16q^2=8q^2\).

For \(|q|=r<1\), write \(q^{2j+1}=z\); for \(x=\cos\theta\),
\[
1-2zx+z^2=(1-ze^{i\theta})(1-ze^{-i\theta}),
\]
so \(|1-2zx+z^2|\ge(1-r^{2j+1})^2\ge(1-r)^2\). Thus \(|q^jD_j(x,q)|\le r^j/(1-r)\) and the series in (3.1) converges uniformly for \(|q|\le r<1\), \(x\in[-1,1]\). Each \(D_j\) is analytic in \(|q|<1\); hence \(B\) is holomorphic in \(|q|<1\), and its Taylor coefficients at \(q=0\) are given by expanding \(D_j=\sum_{l\ge0}q^{l(2j+1)}P_l(x)\) and integrating termwise; this yields (3.3). Expanding the fourth power to order \(q^8\) and integrating polynomials gives (3.4) (checked symbolically in `verify.py`). Finally, \(B=16q^2(1+4q+12q^2+\cdots)\) gives \(\sqrt B=4q(1+2q+4q^2+\cdots)\) and hence the first formula in (3.5); subtracting the archived far series \(S=2q+2q^2+4q^3+2q^4+\cdots\) (from (2.7)) times \(4a\) gives the second. The ratio statement follows from the leading terms. \(\square\)

## 4. Near-contact asymptotics

We prove a rigorous leading asymptotic with an explicit error order and the exact constant \(J_4\).

**Lemma 4.1 (complete elliptic integral).** For \(0<\sigma\le1\),
\[
I(\sigma):=\int_0^\infty\frac{ds}{\sqrt{\sinh^2s+\sigma^2}}
=\int_0^\infty\frac{dt}{\sqrt{(t^2+\sigma^2)(t^2+1)}}
=K\!\left(\sqrt{1-\sigma^2}\right), \tag{4.1}
\]
where \(K(k)=\int_0^{\pi/2}(1-k^2\sin^2\theta)^{-1/2}d\theta\). Moreover \(I(\sigma)\le C\log(4/\sigma)\) for a universal \(C\).

*Proof.* Substitute \(t=\sinh s\), so \(ds=dt/\sqrt{1+t^2}\), giving the first equality. Then substitute \(t=\sigma\tan\theta\), \(0\le\theta<\pi/2\); the integrand becomes
\[
\frac{\sec\theta\,d\theta}{\sqrt{1+\sigma^2\tan^2\theta}}
=\frac{d\theta}{\sqrt{\cos^2\theta+\sigma^2\sin^2\theta}}
=\frac{d\theta}{\sqrt{1-(1-\sigma^2)\sin^2\theta}},
\]
which is \(K(\sqrt{1-\sigma^2})\). The bound follows from \(K(\sqrt{1-\sigma^2})\le\int_0^1dt/\sqrt{t^2+\sigma^2}+1\le\log(2/\sigma+2)+1\le C\log(4/\sigma)\). \(\square\)

**Lemma 4.2 (midpoint comparison).** Put \(g_\sigma(s):=(\sinh^2s+\sigma^2)^{-1/2}\). For every \(\beta>0\) and \(0<\sigma\le1\),
\[
\left|\beta\sum_{k=0}^{\infty}g_\sigma\!\big((k+\tfrac12)\beta\big)-I(\sigma)\right|
\le \frac{\beta}{\sigma}, \tag{4.2}
\]
and for \(0<\beta\le1\),
\[
\sum_{k=0}^{\infty}g_\sigma\!\big((k+\tfrac12)\beta\big)
\le \frac{C}{\beta}\log\frac{4}{\sigma} \tag{4.3}
\]
for a universal constant \(C\).

*Proof.* Since \(g_\sigma\) is strictly decreasing on \([0,\infty)\), for each finite \(N\) the midpoint sum is squeezed between the lower and upper Riemann sums:
\[
\beta\sum_{k=1}^{N}g_\sigma(k\beta)
\le \beta\sum_{k=0}^{N-1}g_\sigma\!\big((k+\tfrac12)\beta\big)
\le \beta\sum_{k=0}^{N-1}g_\sigma(k\beta),
\]
while the integral \(\int_0^{N\beta}g_\sigma\) also lies between the same two Riemann sums. Their difference is
\(\beta[g_\sigma(0)-g_\sigma(N\beta)]\le\beta g_\sigma(0)=\beta/\sigma\); letting \(N\to\infty\) gives (4.2).

For (4.3), note \(g_\sigma(s)\le\min(1/\sigma,1/\sinh s)\le\min(1/\sigma,1/s)\), and for \(s\ge1\), \(1/\sinh s\le C_1e^{-s}\). Split the half-grid points \(s_k=(k+\tfrac12)\beta\) into \(s_k\ge1\) and \(s_k<1\). The tail \(s_k\ge1\) contributes \(O(e^{-1}/\beta)=O(1/\beta)\). If \(\sigma\le\beta/2\), then \(s_k\ge\beta/2\ge\sigma\) for all \(k\), and the finite part is
\[
\beta^{-1}\sum_{k\le 1/\beta}\frac{1}{k+\tfrac12}
\le \frac{C_2}{\beta}\left(1+\log\frac1\beta\right)
\le \frac{C_2}{\beta}\log\frac{4}{\sigma}.
\]
If \(\sigma>\beta/2\), split further \(s_k\le\sigma\) and \(\sigma<s_k<1\). For \(s_k\le\sigma\), each term is at most \(1/\sigma\) and there are at most \(\sigma/\beta+1<3\sigma/\beta\) such terms, contributing \(O(1/\beta)\). For \(\sigma<s_k<1\),
\[
\sum_{\sigma<s_k<1}\frac{1}{s_k}
\le \frac{C_3}{\beta}\left(1+\log\frac1\sigma\right)
\le \frac{C_3}{\beta}\log\frac{4}{\sigma},
\]
because \(\log(4/\sigma)\ge\log4\). Combining gives (4.3) after enlarging \(C\). \(\square\)

**Theorem 4.1 (near-contact throat area).** Define
\[
J_4:=4\int_0^1 u\,K(u)^4\,du
=\int_0^\pi K\!\left(\cos\frac{\eta}{2}\right)^4\sin\eta\,d\eta
=46.2215888842000430043746921069\ldots \tag{4.4}
\]
Then as \(\beta\to0^+\),
\[
A_{\rm th}(\beta,a)
=\frac{8\pi a^2J_4}{\beta^4}
+O\!\left(\frac{a^2}{\beta^3}\log^4\frac{2}{\beta}\right). \tag{4.5}
\]
Equivalently,
\[
B(\beta)=\frac{A_{\rm th}}{16\pi a^2}
=\frac{J_4}{2\beta^4}
+O\!\left(\frac{1}{\beta^3}\log^4\frac{2}{\beta}\right). \tag{4.6}
\]
Consequently,
\[
\begin{aligned}
M_{\rm irr}(\beta,a)&=\frac{a\sqrt{J_4/2}}{\beta^2}
\left(1+O\!\left(\beta\log^4\frac{2}{\beta}\right)\right),\\
S_{\rm th}(\beta,a)&=\frac{2\pi a^2J_4}{\beta^4}
\left(1+O\!\left(\beta\log^4\frac{2}{\beta}\right)\right),\\
E_b(\beta,a)&=\frac{2a\sqrt{J_4/2}}{\beta^2}
\left(1+O\!\left(\beta\log^4\frac{2}{\beta}\right)\right),
\end{aligned} \tag{4.7}
\]
and
\[
\frac{M_{\rm ADM}}{2M_{\rm irr}}
=O\!\left(\beta\log\frac1\beta\right)\longrightarrow0,
\qquad
\frac{E_b}{M_{\rm ADM}}
\sim\frac{\sqrt{J_4/2}}{2\,\beta\log(1/\beta)}\longrightarrow+\infty
\quad(\beta\to0^+). \tag{4.8}
\]

*Proof.* Put \(\sigma=\sin(\eta/2)\in[0,1]\). By (1.3),
\[
\Phi(\beta,\eta)=\sqrt{2a}\sum_{k=0}^{\infty}
g_\sigma\!\big((k+\tfrac12)\beta\big)
=\frac{\sqrt{2a}}{\beta}M_\beta(\sigma),
\quad
M_\beta(\sigma):=\beta\sum_{k=0}^{\infty}g_\sigma\!\big((k+\tfrac12)\beta\big).
\]
By Lemma 4.2, for \(\sigma>0\),
\[
\left|\Phi(\beta,\eta)-\frac{\sqrt{2a}}{\beta}I(\sigma)\right|
\le\frac{\sqrt{2a}}{\sigma}. \tag{4.9}
\]
Also by (4.3) and \(\sigma=\sin(\eta/2)\ge\eta/\pi\),
\[
0\le \Phi(\beta,\eta)\le \frac{C\sqrt a}{\beta}\log\frac{4}{\sigma}
\le \frac{C'\sqrt a}{\beta}\log\frac{4}{\eta},\qquad
0<\eta\le\pi. \tag{4.10}
\]
Let \(\Phi_0(\beta,\eta):=\frac{\sqrt{2a}}{\beta}I(\sigma)\). Then
\[
A_{\rm th}=2\pi\int_0^\pi\Phi^4\sin\eta\,d\eta,\qquad
2\pi\int_0^\pi\Phi_0^4\sin\eta\,d\eta
=2\pi\frac{4a^2}{\beta^4}J_4
=\frac{8\pi a^2J_4}{\beta^4},
\]
where we used \(\int_0^\pi I(\sin(\eta/2))^4\sin\eta\,d\eta=J_4\) (Lemma 4.1 with \(\sigma=\sin(\eta/2)\), \(\sqrt{1-\sigma^2}=\cos(\eta/2)\)). It remains to bound the difference. On \([0,\beta]\), using (4.10) for both \(\Phi\) and \(\Phi_0\) (Lemma 4.1 gives the same bound for \(I\)) and \(\sin\eta\le\eta\),
\[
\int_0^\beta|\Phi^4-\Phi_0^4|\sin\eta\,d\eta
\le \frac{C a^2}{\beta^4}\int_0^\beta\eta\log^4\frac{4}{\eta}\,d\eta
\le \frac{C' a^2}{\beta^2}\log^4\frac{2}{\beta}.
\]
On \([\beta,\pi]\), (4.9), \(\sigma\ge\eta/\pi\), and (4.10) with \(\eta\ge\beta\) give
\[
|\Phi-\Phi_0|\le\frac{C\sqrt a}{\eta},\qquad
\max(\Phi,\Phi_0)\le\frac{C\sqrt a}{\beta}\log\frac{4}{\beta}.
\]
Using \(|u^4-v^4|\le4\max(u,v)^3|u-v|\) and \(\sin\eta\le1\),
\[
\int_\beta^\pi|\Phi^4-\Phi_0^4|\sin\eta\,d\eta
\le \frac{C a^2}{\beta^3}\log^3\frac{4}{\beta}
\int_\beta^\pi\frac{d\eta}{\eta}
\le \frac{C' a^2}{\beta^3}\log^4\frac{2}{\beta}.
\]
Adding the two regions yields (4.5). Formula (4.6) is its division by \(16\pi a^2\).

For (4.7), take square roots in \(B=J_4/(2\beta^4)(1+O(\beta\log^4(2/\beta)))\) to get \(M_{\rm irr}=a\sqrt B\); multiply \(A_{\rm th}\) by \(1/4\) for \(S_{\rm th}\). To get \(E_b\), use the archived \(M_{\rm ADM}=4aS(\beta)=\frac{4a}{\beta}(\log(1/\beta)+\gamma+\log2+O(\beta^2))=O(a\beta^{-1}\log(1/\beta))\) near contact (archived Theorem 5.2 and Corollary 5.1 of m6). Thus
\[
\frac{M_{\rm ADM}}{2M_{\rm irr}}
=O\!\left(\frac{a\beta^{-1}\log(1/\beta)}
{a\beta^{-2}}\right)
=O\!\left(\beta\log\frac1\beta\right)\to0,
\]
so \(E_b=2M_{\rm irr}(1-O(\beta\log(1/\beta)))\). Since \(O(\beta\log(1/\beta))\) is smaller than the \(O(\beta\log^4(2/\beta))\) error already present in \(M_{\rm irr}\), (4.7) for \(E_b\) follows. Finally \(E_b/M_{\rm ADM}\sim 2M_{\rm irr}/M_{\rm ADM}\sim\sqrt{J_4/2}/(2\beta\log(1/\beta))\to\infty\). \(\square\)

## 5. Scope, limitations, and separation of inputs

**Archived inputs (not re-proved here).**
From `results/two_black_hole_merger_findings/swarm_smy5jvgwv_m6/report.md`:
the bispherical definition of the equal-mass Misner data (1.1), the minimality of \(u=\pm\beta\), the exact ADM mass \(M_{\rm ADM}=4aS(\beta)\), the near-contact expansion of \(S\) and \(M_{\rm ADM}\), the far-series of \(S\) (equation (6.1) there), and the monotonicity/scope ledger. We also read `swarm_smy5jvgwv_m6/sources.md` for the verified classical references (Misner 1960; Łęski 2005; Anninos et al. 1994). We do not re-prove those archived results, and we did not modify `results/` or any other member's directory. The static Israel–Khan/Bach–Weyl archive `results/gr_findings/d1_two_rod/report.md` concerns a different (static Weyl) family and is not used in any formula here.

**Classical tools (L).** The explicit Misner bispherical/image data and the formula \(M_{\rm ADM}=4aS\) are classical inputs, cited with provenance in `sources.md` (via the archived m6 verification). The proof uses only standard elementary tools, proved or explicitly displayed here: the Legendre generating function, the Legendre orthogonality relation, the elementary substitution reducing \(I(\sigma)\) to the complete elliptic integral \(K\), AM–GM and the divisor pairing in (2.8), Cauchy–Schwarz, and the monotone Riemann-sum comparison in Lemma 4.2. No literature-priority claim is made.

**New material (P+C) in this directory.**
1. The exact paired sine representation (1.3) and Legendre representation (1.4) on a Misner throat.
2. The exact area formulas (2.1)–(2.2) and the \(q\)-series (3.1)–(3.4) with explicit rational coefficients.
3. The exact Lambert-series identity \(Q(\beta)=4\sum_N N(\sum_{d\mid N,\ d\ \mathrm{odd}}d^{-2})q^N\), the coefficientwise strict inequality \(Q>2S\), and the sharp area–mass inequality \(A_{\rm th}>4\pi M_{\rm ADM}^2\), i.e. \(M_{\rm ADM}<2M_{\rm irr}\) and \(E_b>0\), with the sharp constant \(1/2\).
4. Strict monotonicity of the throat area/irreducible mass in \(\beta\).
5. Complete far-separation expansions (3.4)–(3.6) of \(A_{\rm th}\), \(M_{\rm irr}\) and \(E_b\), and the rigorous near-contact leading asymptotic (4.5)–(4.8) with the exact elliptic-moment constant \(J_4\) and explicit logarithmic error bounds.

**What is not claimed.** We do not solve or claim the dynamical merger or any numerical-relativity evolution; the slice is time-symmetric and momentarily static. We do not compute a common apparent/outermost horizon, nor do we assert the standard Riemannian Penrose inequality for an outer minimizing hull; the inequality proved here is a direct area–mass inequality for the two individual minimal throats themselves (near contact they need not be outermost). We do not claim an elementary closed form for \(J_4\) or for all \(c_n\); \(J_4\) is an explicitly defined elliptic-integral moment evaluated numerically for orientation. The near-contact result is a rigorous leading asymptotic with error, not an all-order power series (the error contains \(\log^4(1/\beta)\) terms from the boundary layer \(\eta\lesssim\beta\)). No literature-priority claim is made.

## 6. Verification and reproducibility

`verify.py` (Python 3, sympy and mpmath, no network) prints all checks and ends with `ALL CHECKS PASSED`; the saved deterministic output is `verify_output.txt`. It checks:
- the exact symbolic Taylor coefficients \(c_2,\ldots,c_{10}\) of (3.4) by expanding \(D_j\) in Legendre polynomials and integrating;
- the symbolic square-root expansion (3.5) and the binding-energy series;
- the divisor-pairing inequality (2.8) for \(N\le200\) and the algebraic constants in the Cauchy–Schwarz step;
- high-precision equality of the direct and Legendre evaluations of \(\Phi\), and direct quadrature of \(B\) against the exact series and the truncated \(q\)-series at several \(\beta\);
- the strict inequalities \(Q>2S\), \(B>Q^2\), \(B>4S^2\) and \(E_b>0\) at representative \(\beta\);
- strict decrease of \(B(\beta)\);
- the elliptic moment \(J_4\) to high precision and the near-contact asymptotic (4.6) at \(\beta=0.2,0.1\), including monotone decay of the relative error.

Byte-identical reruns were checked locally.
