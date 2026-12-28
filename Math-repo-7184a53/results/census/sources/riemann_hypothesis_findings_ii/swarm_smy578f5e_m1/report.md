# Two-dimensional Riesz fractional Laplacian of \(\log|\xi|\) in the complex \(s\)-plane

**Status.** The Riemann Hypothesis (RH) is open and is neither assumed nor proved here. Every statement in Sections 1--6 is unconditional. RH occurs only in the explicitly labelled equivalence in Corollary 1.5. This report settles the two-dimensional problem left open in the scope section of the accepted report `smy55x32g/m1` ("A two-dimensional fractional Laplacian in the \(s\)-plane is not treated here") and supplies the exact two-dimensional counterpart of the local Riesz-singularity formula of archived Part IV.

## 0. What is classical, archived, and new

**Classical input.** The completed zeta function
\[
 \xi(s)=\frac12 s(s-1)\pi^{-s/2}\Gamma\!\left(\frac{s}{2}\right)\zeta(s)
\]
is entire of order one, satisfies \(\xi(1-s)=\xi(s)\), \(\xi(0)=\xi(1)=\tfrac12\), and its zeros are exactly the nontrivial zeros of \(\zeta\), none real and all in \(0<\Re s<1\). We use the classical paired Hadamard product, Riemann--von Mangoldt zero counting, Euler--Maclaurin/Stirling bounds, Jensen's formula, and the standard Marchaud representation of the Riesz fractional Laplacian \((-\Delta)^{\beta/2}\) in \(\mathbb R^2\).

**Archived / already accepted material (not re-proved).** The paired Hadamard product and the tail estimate \(N(T)=O(T\log T)\) were proved in `smy55x32g/m1`, Lemmas 2.1 and 2.3. The one-dimensional Riesz derivative convention and the sharp Sobolev threshold \(\alpha p=n\) for logarithmic singularities are in archived Part IV (`results/riemann_hypothesis_findings.tex`, Part IV, Lemma 1, Proposition 3, Theorem 6). RH as a zero-set reformulation is treated there.

**New results of this report.** All of the following are proved here with explicit constants:
1. the two-dimensional Riesz log-kernel identity
   \[
   D_R^\beta\log|s-a|=-A_\beta|s-a|^{-\beta},\qquad
   A_\beta=\frac{2^{\beta-1}\Gamma(\beta/2)}{\Gamma(1-\beta/2)},\quad 0<\beta<2;
   \]
2. the exact distributional zero-sum identity for \(\log|\xi|\) modulo constants for every \(0<\beta<2\) (Theorem 1.1);
3. the pointwise principal-value representation and explicit truncation rate for \(1<\beta<2\) (Theorem 1.2), together with the sharp failure of the pointwise representation at every \(s\notin\mathcal Z\) for \(0<\beta\le1\) (Theorem 1.3);
4. the exact local singular expansion at a zero and the sharp \(L^p\) threshold \(\beta p=2\) for \(0<\beta<2\) (Theorem 1.4), and the resulting RH equivalence for the fractional Laplacian (Corollary 1.5).

**Not claimed.** See Section 8.

---

## 1. Definitions and main results

Identify \(s=\sigma+it\in\mathbb C\) with \(x=(\sigma,t)\in\mathbb R^2\); write \(|s|\) for the Euclidean norm and \(d^2s\) for planar Lebesgue measure. Let
\[
 \mathcal Z=\{\rho\in\mathbb C:\xi(\rho)=0\}
\]
be the multiset of nontrivial zeros counted with multiplicity, and put
\[
 F(s):=\log|\xi(s)|\in[-\infty,\infty),\qquad s\in\mathbb C.
\]
All sums over \(\rho\in\mathcal Z\) count multiplicity.

For \(f\in L^1_{\rm loc}(\mathbb R^2)\) of polynomial growth we write
\[
 \widehat f(\eta)=\int_{\mathbb R^2} f(x)e^{-ix\cdot\eta}\,dx,
 \qquad \widehat{D_R^\beta f}(\eta)=|\eta|^\beta\widehat f(\eta),
 \qquad 0<\beta<2.
\]
Thus \(D_R^\beta=(-\Delta)^{\beta/2}\) in the standard notation where the parameter \(\beta\) is the differential order. On smooth compactly supported functions,
\[
 D_R^\beta\phi(x)
 =C_{2,\beta}\operatorname{p.v.}\!\int_{\mathbb R^2}
   \frac{\phi(x)-\phi(y)}{|x-y|^{2+\beta}}\,dy,
 \tag{1.1}
\]
where
\[
 C_{2,\beta}
 =\frac{\beta\,2^{\beta-1}\Gamma\!\left(1+\frac{\beta}{2}\right)}
        {\pi\,\Gamma\!\left(1-\frac{\beta}{2}\right)}
 >0 .
 \tag{1.2}
\]
We also set
\[
 A_\beta:=\frac{2^{\beta-1}\Gamma(\beta/2)}{\Gamma(1-\beta/2)}>0 .
 \tag{1.3}
\]
Using \(\Gamma(1+\beta/2)=(\beta/2)\Gamma(\beta/2)\), one has the identity
\[
 A_\beta=\frac{2\pi}{\beta^2}\,C_{2,\beta}\qquad(0<\beta<2).
 \tag{1.4}
\]

For a compactly supported \(\phi\in C_c^\infty(\mathbb R^2)\) with \(\int\phi=0\), put
\[
 \mathcal D_0(\mathbb R^2)
 :=\left\{\phi\in C_c^\infty(\mathbb R^2):\int_{\mathbb R^2}\phi=0\right\}.
\]

### Theorem 1.1 (Distributional identity modulo constants; \(0<\beta<2\))

Let \(0<\beta<2\). For every \(\phi\in\mathcal D_0(\mathbb R^2)\),
\[
 \int_{\mathbb R^2}F(s)\,D_R^\beta\phi(s)\,d^2s
 =-A_\beta\sum_{\rho\in\mathcal Z}
   \int_{\mathbb R^2}|s-\rho|^{-\beta}\phi(s)\,d^2s .
 \tag{1.5}
\]
The left integral converges absolutely; the right series converges absolutely. Consequently, in the sense of distributions modulo constants,
\[
 D_R^\beta\log|\xi(s)|
 \equiv -A_\beta\sum_{\rho\in\mathcal Z}|s-\rho|^{-\beta}
 \pmod{\mathbb C}.
 \tag{1.6}
\]
For \(1<\beta<2\), the same formula holds for every \(\phi\in C_c^\infty(\mathbb R^2)\) (no zero-mean restriction), and the right side is a locally integrable function; hence (1.6) holds in \(\mathscr D'(\mathbb R^2)\).

The explicit truncation bound for the right side of (1.5) is given in formula (3.12) below.

### Theorem 1.2 (Pointwise representation and truncation; \(1<\beta<2\))

Let \(1<\beta<2\) and \(s_0\in\mathbb C\setminus\mathcal Z\). Then the symmetric principal value
\[
 D_R^\beta F(s_0)
 :=C_{2,\beta}\lim_{\varepsilon\downarrow0}
   \int_{\mathbb R^2\setminus B(s_0,\varepsilon)}
   \frac{F(s_0)-F(y)}{|s_0-y|^{2+\beta}}\,d^2y
 \tag{1.7}
\]
exists and
\[
 \boxed{\;
 D_R^\beta F(s_0)
 =-A_\beta\sum_{\rho\in\mathcal Z}|s_0-\rho|^{-\beta}.
 \;}
 \tag{1.8}
\]
Moreover, for every \(R>0\) and \(T\ge\max\{2,2R\}\), uniformly for \(|s|\le R\),
\[
 \left|
 A_\beta\!\sum_{\substack{\rho\in\mathcal Z\\ |\Im\rho|>T}}
        |s-\rho|^{-\beta}
 \right|
 \le
 A_\beta\,2^\beta C_Z\,\frac{\beta^2}{(\beta-1)^2}\,
 T^{1-\beta}\log(e+T),
 \tag{1.9}
\]
where \(C_Z\) is any constant in the zero count (2.9); \(C_Z=10^4\) is admissible (Lemma 2.3). Thus the symmetric truncations of (1.8) converge uniformly on compact subsets of \(\mathbb C\setminus\mathcal Z\), with the displayed explicit rate.

### Theorem 1.3 (Sharpness: no pointwise representation for \(0<\beta\le1\))

Let \(0<\beta\le1\) and \(s_0\in\mathbb C\setminus\mathcal Z\). Then:
1. the positive series \(\sum_{\rho\in\mathcal Z}|s_0-\rho|^{-\beta}\) diverges to \(+\infty\); more precisely, for large \(T\),
   \[
   \sum_{\substack{\rho\in\mathcal Z\\ T\le|\Im\rho|\le2T}}
      |s_0-\rho|^{-\beta}
   \ge c_\beta\,T^{1-\beta}\log T
   \tag{1.10}
   \]
   with \(c_\beta>0\); in particular the growth is at least \((\log T)^2\) at \(\beta=1\);
2. the ball-cutoff Marchaud integral diverges to \(-\infty\):
   \[
   \lim_{R\to\infty}
   C_{2,\beta}\int_{|y-s_0|<R}
   \frac{F(s_0)-F(y)}{|s_0-y|^{2+\beta}}\,d^2y=-\infty .
   \tag{1.11}
   \]
Consequently, the pointwise identity (1.8) fails at every \(s_0\notin\mathcal Z\) for \(0<\beta\le1\). At \(\beta=1\) the two divergence scales in (1.10) and (1.11) are both logarithmic (of order \((\log R)^2\) and \(\log R\) per dyadic shell, respectively).

### Theorem 1.4 (Local singular expansion and sharp \(L^p\) threshold; \(0<\beta<2\))

Let \(0<\beta<2\), let \(\rho\in\mathcal Z\) have multiplicity \(m\ge1\), and let
\(\chi\in C_c^\infty(\mathbb R^2)\) equal \(1\) on a neighbourhood of \(\rho\).
Then, near \(\rho\),
\[
 D_R^\beta\bigl(\chi(s)\log|\xi(s)|\bigr)
 =-m\,A_\beta\,|s-\rho|^{-\beta}+R_{\rho,\chi}(s),
 \qquad R_{\rho,\chi}\in C^\infty\quad\text{near }\rho .
 \tag{1.12}
\]
Consequently, for \(1<p<\infty\),
\[
 D_R^\beta\bigl(\chi\log|\xi|\bigr)\in L^p_{\rm loc}\text{ near }\rho
 \quad\Longleftrightarrow\quad
 \beta p<2.
 \tag{1.13}
\]
At the endpoint \(\beta p=2\), the singularity is logarithmic; for
\(\beta p<2\) the whole distribution \(D_R^\beta(\chi\log|\xi|)\) lies in
\(L^p_{\rm loc}(\mathbb R^2)\) for every \(\chi\in C_c^\infty(\mathbb R^2)\), so no local \(L^p\) statement below the threshold can detect zeros.

### Corollary 1.5 (RH as a two-dimensional fractional-Laplacian zero-set equivalence)

Let \(\Omega:=\{\,s\in\mathbb C:\tfrac12<\Re s<1\,\}\), let \(0<\beta<2\), \(1<p<\infty\) with \(\beta p\ge2\). The following are equivalent:
1. RH holds (every nontrivial zero of \(\zeta\) lies on \(\Re s=\tfrac12\));
2. for every relatively compact open \(V\Subset\Omega\) and every \(\chi\in C_c^\infty(\Omega)\) with \(\chi\equiv1\) on \(V\),
   \[
   D_R^\beta\bigl(\chi\log|\xi(\cdot)|\bigr)\big|_{V}\in L^p(V).
   \tag{1.14}
   \]
RH is used here only as a labelled zero-set reformulation; nothing here proves or assumes it.

---

## 2. Elementary preliminaries

### Lemma 2.1 (two-dimensional log-kernel identity)

Let \(0<\beta<2\) and \(a\in\mathbb C\). Then:
1. for every \(s\ne a\), the symmetric principal value (1.1) of \(\log|\cdot-a|\) exists and
   \[
   D_R^\beta\log|\cdot-a|(s)=-A_\beta|s-a|^{-\beta};
   \tag{2.1}
   \]
2. as distributions on \(\mathbb R^2\),
   \[
   D_R^\beta\log|\cdot-a|=-A_\beta|\cdot-a|^{-\beta}\in\mathscr D'(\mathbb R^2).
   \tag{2.2}
   \]
The right side is locally integrable for \(0<\beta<2\).

**Proof.** Translation reduces to \(a=0\), and dilation to \(s=e_1=(1,0)\). Indeed, with
\(y=ru\) and \(s=re_1\),
\[
 \int_{\mathbb R^2}\frac{\log r-\log|y|}{|re_1-y|^{2+\beta}}\,dy
 =r^{-\beta}\int_{\mathbb R^2}\frac{-\log|u|}{|e_1-u|^{2+\beta}}\,du .
 \]
To evaluate the last integral, put \(u=e_1+\lambda e^{i\varphi}\), \(\lambda\ge0\). The Jacobian is \(\lambda\,d\lambda\,d\varphi\), so
\[
 J(\beta):=\int_{\mathbb R^2}\frac{-\log|u|}{|e_1-u|^{2+\beta}}\,du
 =\int_0^\infty \lambda^{-1-\beta}K(\lambda)\,d\lambda ,
\]
where
\[
 K(\lambda)=\int_0^{2\pi}-\log|1+\lambda e^{i\varphi}|\,d\varphi .
\]
For \(0<\lambda<1\), \(u\mapsto\log|u|\) is harmonic in the disc \(|u-e_1|\le\lambda\) (the singularity at \(0\) is outside), so the mean-value property gives \(K(\lambda)=0\). For \(\lambda>1\),
\[
 \frac1{2\pi}\int_0^{2\pi}\log|1+\lambda e^{i\varphi}|\,d\varphi
 =\log\lambda
\]
by Jensen's formula (or by expanding \(\log(1+\lambda e^{i\varphi})=\log(\lambda e^{i\varphi})+\log(1+\lambda^{-1}e^{-i\varphi})\)), hence \(K(\lambda)=-2\pi\log\lambda\). At \(\lambda=1\), \(K(1)=0\). Therefore
\[
 J(\beta)=-2\pi\int_1^\infty \lambda^{-1-\beta}\log\lambda\,d\lambda
 =-\frac{2\pi}{\beta^2}.
 \tag{2.3}
\]
Multiplying by \(C_{2,\beta}\) and using (1.4) gives
\[
 C_{2,\beta}r^{-\beta}J(\beta)
 =-A_\beta r^{-\beta},
\]
which proves (2.1) for \(s\ne0\). For \(\beta\ge1\) the iterated polar integral above is the symmetric principal value (the angular mean on every circle of radius \(<1\) vanishes, and the remaining integral is absolutely convergent).

For the distributional identity, both sides of (2.2) are locally integrable and agree off \(\{0\}\). Their difference is a distribution supported at \(0\). Under the dilation \(x\mapsto\lambda x\),
\[
 D_R^\beta\left(\log|\lambda\cdot|\right)(x)
 =|\lambda|^\beta\left(D_R^\beta\log|\cdot|\right)(\lambda x),
\qquad
 |\lambda x|^{-\beta}=|\lambda|^{-\beta}|x|^{-\beta},
\]
so both sides are homogeneous of the same degree; the difference \(T\) satisfies \(T(\lambda x)=|\lambda|^{-\beta}T(x)\). A distribution supported at \(0\) of homogeneity \(-\beta\) must be a multiple of \(\delta_0\) only when \(\beta=2\); since \(0<\beta<2\), \(T=0\). \(\square\)

### Lemma 2.2 (Hadamard product, zeros, growth)

1. The zeros of \(\xi\) are exactly the nontrivial zeros of \(\zeta\), they lie in \(0<\Re\rho<1\), none is real, and with zeros counted in pairs \(\{\rho,1-\rho\}\),
   \[
   \xi(s)=\xi(0)\prod_{\{\rho,1-\rho\}}
   \left(1-\frac{s}{\rho}\right)
   \left(1-\frac{s}{1-\rho}\right),
   \qquad \xi(0)=\frac12,
   \tag{2.4}
   \]
   the product converging absolutely and locally uniformly (classical; proved in `smy55x32g/m1`, Lemma 2.1).
2. Near a zero \(\rho\) of multiplicity \(m\),
   \[
   F(s)=m\log|s-\rho|+G_\rho(s),
   \qquad G_\rho\in C^\infty\quad\text{near }\rho .
   \tag{2.5}
   \]
3. There is \(C_*<\infty\) (explicit in terms of \(C_Z\) below) such that for all \(s\in\mathbb C\),
   \[
   |F(s)|\le C_*(1+|s|)\log^2(e+|s|)
     +C_*\sum_{\substack{\rho\in\mathcal Z\\ |s-\rho|\le2}}
        \bigl|\log|s-\rho|\bigr| .
   \tag{2.6}
   \]
   In particular \(F\in L^1_{\rm loc}(\mathbb R^2)\), and for every measurable \(g\) with
   \[
   |g(s)|\le C_g(1+|s|)^{-p},\qquad p>3,
   \tag{2.7}
   \]
   one has \(\int_{\mathbb R^2}|F(s)\,g(s)|\,d^2s<\infty\).

**Proof of (2.5)--(2.6).** Formula (2.5) is the local factorization of the entire function \(\xi\) at a zero. For (2.6), write
\[
 Q_\rho(s):=\left(1-\frac{s}{\rho}\right)
              \left(1-\frac{s}{1-\rho}\right),
 \qquad L_\rho(s):=\log|Q_\rho(s)| .
\]
For \(0<\Re\rho<1\) and \(\gamma_\rho:=\Im\rho\ne0\),
\[
 |\rho(1-\rho)|\ge \gamma_\rho^2 ,
\]
and
\[
 Q_\rho(s)=1+\frac{s^2-s}{\rho(1-\rho)} .
 \tag{2.8}
\]
Fix \(s\) and put \(r=|s|\), \(T=2r+2\). Split pairs according to \(|\gamma_\rho|\le T\) and \(|\gamma_\rho|>T\). For \(|\gamma_\rho|>T\) one has \(|Q_\rho(s)-1|\le(r^2+r)/\gamma_\rho^2<1/2\), so \(|L_\rho(s)|\le2|Q_\rho(s)-1|\le C(1+r^2)/\gamma_\rho^2\). Summing over \(|\gamma_\rho|>T\) and using the zero-count tail (2.9) with \(\mu=2\) gives \(O(r\log(e+r))\). For \(|\gamma_\rho|\le T\), the number of pairs is \(O(r\log(e+r))\); away from zeros within distance \(1\), each \(|L_\rho(s)|\) is bounded by \(C\log(e+r)\), and the terms with \(|s-\rho|\le2\) are majorised by the logarithmic sum in (2.6). The remaining finitely many small zeros are absorbed into \(C_*\). This yields (2.6) (see also the zero bound just below). \(\square\)

### Lemma 2.3 (zero count and explicit tails)

Let \(N(T):=\#\{\rho\in\mathcal Z:|\Im\rho|\le T\}\). There is an absolute constant \(C_Z\) such that for \(T\ge2\)
\[
 N(T)\le C_Z\,T\log(e+T).
 \tag{2.9}
\]
One may take \(C_Z=10^4\). Consequently, for every \(\mu>1\) and \(T\ge2\),
\[
 S_\mu(T):=\sum_{\substack{\rho\in\mathcal Z\\|\Im\rho|>T}}
 |\gamma_\rho|^{-\mu}
 \le C_Z\,\frac{\mu^2}{(\mu-1)^2}\,
 T^{1-\mu}\log(e+T).
 \tag{2.10}
\]
Moreover, for every \(s\) fixed and \(R>0\),
\[
 \sum_{\rho\in\mathcal Z}\frac{1}{1+|\rho|^2}<\infty,\qquad
 \sum_{\rho\in\mathcal Z}|\rho|^{-2}<\infty\text{ (with multiplicity).}
 \tag{2.11}
\]

**Proof of the explicit zero count.** For completeness, here is a crude elementary derivation of \(C_Z=10^4\). By the functional equation \(|\xi(s)|=|\xi(1-s)|\) it suffices to consider \(\sigma=\Re s\ge1/2\). Euler--Maclaurin with \(N=\max\{2,\lceil|t|\rceil+2\}\) gives, for \(s\ne1\),
\[
 \zeta(s)=\sum_{n\le N}n^{-s}+\frac{N^{1-s}}{s-1}
          -s\int_N^\infty \{u\}u^{-s-1}\,du .
\]
For \(\sigma\ge1/2\) and \(|s-1|\ge1/2\) this yields \(|\zeta(s)|\le10(1+|t|)\); near the pole (\(|s-1|<1/2\)) the same formula gives \(|(s-1)\zeta(s)|\le4\). Hence
\[
 |s(s-1)\zeta(s)|\le 40(1+|s|)^3\qquad(\Re s\ge\tfrac12).
\]
Using \(|\Gamma(s/2)|\le\Gamma(\Re(s/2))\) for \(\Re(s/2)>0\) and the elementary bound \(\Gamma(x)\le4\exp(x\log x)\) for \(x\ge1/4\) (with \(x\log x\le0\) absorbed for \(x\le1\)), together with \(\pi^{-\sigma/2}\le1\), gives
\[
 |\xi(s)|\le\exp\!\bigl(100(1+|s|)\log(2+|s|)\bigr)
 \qquad(\Re s\ge\tfrac12).
\]
For \(\Re s<1/2\), use \(\xi(s)=\xi(1-s)\) and \(|1-s|\le1+|s|\); this gives the same majorant with constant \(400\) instead of \(100\). Set \(M(R)=\max_{|s|=R}|\xi(s)|\). Jensen's formula at \(s=0\), where \(\xi(0)=1/2\), gives
\[
 \sum_{|\rho|\le R}\log\frac{R}{|\rho|}
 =\frac1{2\pi}\int_0^{2\pi}\log|\xi(Re^{i\theta})|\,d\theta-\log|\xi(0)|
 \le\log M(R)+\log2 .
\]
Since every zero has \(|\Re\rho|<1\), \(N_{\rm abs}(R/2)\log2\le\log M(R)+\log2\), whence \(N_{\rm abs}(R)\le C_1 R\log(e+R)\). As \(|\rho|\le1+|\Im\rho|\), \(N(T)\le N_{\rm abs}(T+1)\) and one obtains \(N(T)\le10^4\,T\log(e+T)\) for all \(T\ge2\). (The bounds above are deliberately very non-optimal; the proof only needs an explicit admissible value.)

For (2.10), Stieltjes integration by parts gives for \(R>T\)
\[
 \sum_{\substack{\rho\\ T<|\gamma_\rho|\le R}}|\gamma_\rho|^{-\mu}
 =R^{-\mu}N(R)-T^{-\mu}N(T)
  +\mu\int_T^R t^{-\mu-1}N(t)\,dt .
\]
Letting \(R\to\infty\) (the boundary term vanishes for \(\mu>1\)) and using (2.9),
\[
 S_\mu(T)\le \mu C_Z\int_T^\infty t^{-\mu}\log(e+t)\,dt
 \le C_Z\,\frac{\mu^2}{(\mu-1)^2}T^{1-\mu}\log(e+T),
\]
where the last inequality follows by one integration by parts. Formula (2.11) is the case \(T=0\) of the same estimate. \(\square\)

### Lemma 2.4 (decay of fractional Laplacians of compactly supported tests)

Let \(0<\beta<2\) and \(\phi\in C_c^\infty(\mathbb R^2)\). Then there is \(C_\phi<\infty\) such that for all \(x\in\mathbb R^2\),
\[
 |D_R^\beta\phi(x)|\le C_\phi(1+|x|)^{-2-\beta}.
 \tag{2.12}
\]
If in addition \(\int\phi=0\), then
\[
 |D_R^\beta\phi(x)|\le C_\phi(1+|x|)^{-3-\beta}.
 \tag{2.13}
\]
Also \(\int_{\mathbb R^2}D_R^\beta\phi=0\).

**Proof.** Outside the support of \(\phi\), formula (1.1) reads
\[
 D_R^\beta\phi(x)=-C_{2,\beta}\int_{\mathbb R^2}
 \frac{\phi(y)}{|x-y|^{2+\beta}}\,dy .
\]
The bound (2.12) follows immediately from \(|\phi(y)|\) compactly supported. If \(\int\phi=0\), rewrite
\[
 D_R^\beta\phi(x)=-C_{2,\beta}\int\phi(y)
 \bigl(|x-y|^{-2-\beta}-|x|^{-2-\beta}\bigr)\,dy
\]
and use the mean-value bound
\[
 \bigl||x-y|^{-2-\beta}-|x|^{-2-\beta}\bigr|
 \le C_\beta |y||x-y|^{-3-\beta}\qquad(|x|\ge2\sup|y|),
\]
which gives (2.13). Inside a large ball containing the support, \(D_R^\beta\phi\) is bounded (for \(\phi\in C_c^\infty\) it is \(C^\infty\); alternatively use the Marchaud formula), and the constant can be enlarged to cover that ball. Finally \(\int D_R^\beta\phi=\widehat{D_R^\beta\phi}(0)=|0|^\beta\widehat\phi(0)=0\). \(\square\)

---

## 3. Proof of the distributional identity (Theorem 1.1)

Let \(0<\beta<2\), and first let \(\phi\in\mathcal D_0(\mathbb R^2)\). By Lemma 2.4 the function \(g:=D_R^\beta\phi\) satisfies
\[
 |g(s)|\le C_\phi(1+|s|)^{-3-\beta}.
\]
Since \(3+\beta>3\), Lemma 2.2(3) implies \(Fg\in L^1(\mathbb R^2)\), so
\[
 T_\beta(\phi):=\int_{\mathbb R^2}F(s)\,D_R^\beta\phi(s)\,d^2s
 \tag{3.1}
\]
is well-defined and continuous in \(\phi\in\mathcal D_0\).

Likewise, for each \(\rho\ne0\),
\[
 |s-\rho|^{-\beta}\in L^1_{\rm loc}(\mathbb R^2)
\]
because \(\beta<2\). To sum over \(\rho\), let \(R_\phi:=\sup\{|s|:s\in\operatorname{supp}\phi\}\) and \(T\ge4R_\phi+4\). For \(|\rho|>T\) and \(s\in\operatorname{supp}\phi\), the mean-value theorem gives
\[
 \bigl||s-\rho|^{-\beta}-|\rho|^{-\beta}\bigr|
 \le \beta\,2^{\beta+1}R_\phi|\rho|^{-\beta-1}.
\]
Since \(\int\phi=0\),
\[
 \left|\int_{\mathbb R^2}|s-\rho|^{-\beta}\phi(s)\,d^2s\right|
 \le \beta\,2^{\beta+1}R_\phi\|\phi\|_1|\rho|^{-\beta-1}.
 \tag{3.2}
\]
By (2.10) with \(\mu=\beta+1>1\), the sum over \(|\gamma_\rho|>T\) is bounded by
\[
 \beta\,2^{\beta+1}R_\phi\|\phi\|_1
 C_Z\frac{(\beta+1)^2}{\beta^2}\,T^{-\beta}\log(e+T),
 \tag{3.3}
\]
so the right side of (1.5) converges absolutely.

Now use the paired Hadamard product. For a pair \(\{\rho,1-\rho\}\) (with \(\gamma_\rho>0\) for definiteness), set
\[
 L_\rho(s):=\log|Q_\rho(s)|
 =\log|s-\rho|+\log|s-(1-\rho)|
  -\log|\rho|-\log|1-\rho|.
 \tag{3.4}
\]
By Lemma 2.1,
\[
 D_R^\beta L_\rho
 =-A_\beta\bigl(|s-\rho|^{-\beta}+|s-(1-\rho)|^{-\beta}\bigr)
 \quad\text{in }\mathscr D'(\mathbb R^2),
 \tag{3.5}
\]
because the two constant terms in (3.4) are annihilated by \(D_R^\beta\). Since \(L_\rho\) has at most logarithmic growth and \(g\) decays as in (2.13), self-adjointness is justified by truncating and dominated convergence; hence
\[
 \int_{\mathbb R^2}L_\rho(s)\,g(s)\,d^2s
 =-A_\beta\int_{\mathbb R^2}
 \bigl(|s-\rho|^{-\beta}+|s-(1-\rho)|^{-\beta}\bigr)\phi(s)\,d^2s .
 \tag{3.6}
\]

We claim that the sum of the left sides over pairs is absolutely convergent. For \(|\gamma_\rho|\ge4\), split the plane into
\[
 E_1=\left\{|s|\le\frac{\gamma}{4}\right\},\qquad
 E_2=\left\{|s|\ge2\gamma\right\},\qquad
 E_3=\left\{\frac{\gamma}{4}<|s|<2\gamma\right\},
\]
with \(\gamma=|\Im\rho|\). On \(E_1\), relation (2.8) and \(|\rho(1-\rho)|\ge\gamma^2\) give \(|L_\rho(s)|\le C(1+|s|^2)\gamma^{-2}\). Using \(|g(s)|\le C_\phi(1+|s|)^{-3-\beta}\),
\[
 \int_{E_1}|L_\rho g|\le
 C\frac1{\gamma^2}\int_0^{\gamma/4}(1+r^2)(1+r)^{-3-\beta}r\,dr
 \le C_\phi\bigl(\gamma^{-1-\beta}+\gamma^{-2}\bigr)\log(2+\gamma).
\]
On \(E_2\), (3.4) gives \(|L_\rho(s)|\le C\log(2+|s|)\), so
\[
 \int_{E_2}|L_\rho g|
 \le C\int_{2\gamma}^\infty \log(2+r)(1+r)^{-3-\beta}r\,dr
 \le C_\phi\gamma^{-1-\beta}\log(2+\gamma).
\]
On \(E_3\), \(|g(s)|\le C_\phi\gamma^{-3-\beta}\), and the integral of \(|L_\rho|\) over a disc of radius \(2\gamma\) is \(O(\gamma^2\log\gamma)\), hence
\[
 \int_{E_3}|L_\rho g|\le C_\phi\gamma^{-1-\beta}\log(2+\gamma).
\]
Combining and summing over pairs with (2.10) (in exponent \(1+\beta>1\), with an extra logarithm which is still summable) yields
\[
 \sum_{\{\rho,1-\rho\}}\int_{\mathbb R^2}|L_\rho(s)\,g(s)|\,d^2s<\infty.
 \tag{3.7}
\]
By Tonelli and the locally uniform paired Hadamard product (2.4), the sum
\(\log|\xi(0)|+\sum_{\{\rho,1-\rho\}}L_\rho(s)\) converges to \(F(s)\) a.e., and
\[
 \int_{\mathbb R^2}F(s)g(s)\,d^2s
 =\log|\xi(0)|\int g
  +\sum_{\{\rho,1-\rho\}}\int L_\rho g .
\]
The constant term vanishes because \(\int g=\int D_R^\beta\phi=0\). Inserting (3.6) and using that each pair covers the two zeros \(\rho,1-\rho\), we obtain (1.5). This proves Theorem 1.1 for \(\phi\in\mathcal D_0\).

Now assume \(1<\beta<2\) and let \(\phi\in C_c^\infty(\mathbb R^2)\) be arbitrary. By (2.12), \(g=D_R^\beta\phi\) decays as \((1+|s|)^{-2-\beta}\), and \(2+\beta>3\), so again \(Fg\in L^1\). The right side of (1.5) converges because the leading term in the expansion is \((\int\phi)|\rho|^{-\beta}\) and \(\sum|\gamma_\rho|^{-\beta}<\infty\) for \(\beta>1\) by (2.10) with \(\mu=\beta>1\). The same paired-tail estimate as above, now with \(|g(s)|\le C_\phi(1+|s|)^{-2-\beta}\), gives on \(E_1,E_2,E_3\) the bound
\[
 \int_{\mathbb R^2}|L_\rho(s)g(s)|\,d^2s
 \le C_\phi\gamma^{-\beta}\log(2+\gamma)
\]
for \(|\gamma_\rho|\) large, which is summable for \(\beta>1\) (again by (2.10) with \(\mu=\beta\)). Thus (1.5) extends to all compactly supported smooth \(\phi\). Moreover the right side of (1.5) is the distribution generated by the locally integrable function
\[
 S_\beta(s):=-A_\beta\sum_{\rho\in\mathcal Z}|s-\rho|^{-\beta},
\]
because the series converges locally uniformly off \(\mathcal Z\) and each term is locally integrable near a zero for \(\beta<2\). This completes the proof of Theorem 1.1. \(\square\)

### 3.1. Explicit distributional truncation bound

For later reference we record the truncation estimate implicit in (3.2)--(3.3). For \(\phi\in\mathcal D_0\) with support in \(\{|s|\le R_\phi\}\) and \(\|\phi\|_1<\infty\), for every \(T\ge4R_\phi+4\),
\[
 \left|
 \sum_{\substack{\rho\in\mathcal Z\\|\gamma_\rho|>T}}
 \int_{\mathbb R^2}|s-\rho|^{-\beta}\phi(s)\,d^2s
 \right|
 \le
 \beta\,2^{\beta+1}R_\phi\|\phi\|_1
 C_Z\,\frac{(\beta+1)^2}{\beta^2}\,
 T^{-\beta}\log(e+T).
 \tag{3.12}
\]
This is the exact distributional truncation constant corresponding to the pair sum in (1.5).

---

## 4. Pointwise representation for \(1<\beta<2\) (Theorem 1.2)

Fix \(1<\beta<2\) and \(s_0\in\mathbb C\setminus\mathcal Z\). Near \(s_0\), \(F\) is real analytic, so
\[
 F(y)=F(s_0)+\nabla F(s_0)\cdot(y-s_0)+O(|y-s_0|^2).
\]
In the symmetric principal value the linear term integrates to zero over concentric balls (oddness), while the quadratic term is bounded by \(C|y-s_0|^2\), giving an integrand \(O(|y-s_0|^{-\beta})\) and measure \(O(r\,dr)\), hence integrable since \(\beta<2\). Near zeros \(\rho\ne s_0\), \(|s_0-y|\) is bounded below and \(\log|y-\rho|\) is integrable in two dimensions. Far away, using (2.6),
\[
 |F(s_0)-F(y)|\le C_{s_0}+C(1+|y|)\log^2(e+|y|)
 \qquad(\operatorname{dist}(y,\mathcal Z)\ge1),
\]
and the singular contributions near zeros are locally integrable; hence the tail is bounded by
\[
 C\int_{|y|>R}|y|^{-2-\beta}(1+|y|)\log^2(e+|y|)\,d^2y
 \le C\int_R^\infty r^{-\beta}\log^2(e+r)\,dr<\infty
\]
exactly when \(\beta>1\). Thus the symmetric principal value (1.7) exists.

Moreover the resulting function \(P_\beta(s_0)\) is continuous on \(\mathbb C\setminus\mathcal Z\): on each compact \(K\subset\mathbb C\setminus\mathcal Z\), \(F\) is smooth on a fixed neighbourhood of \(K\), the local quadratic remainder is uniform, and the far tail is dominated uniformly by the integrable majorant above. By splitting (1.1) into a small ball and its complement and using the corresponding bounds, one checks
\[
 \int_{\mathbb R^2}P_\beta(s)\phi(s)\,d^2s
 =\int_{\mathbb R^2}F(s)D_R^\beta\phi(s)\,d^2s
 \qquad(\phi\in C_c^\infty(\mathbb R^2)).
\]
Thus \(P_\beta\) represents the distribution \(D_R^\beta F\) of Theorem 1.1.

On the other hand, for \(1<\beta<2\) the series
\[
 S_\beta(s):=-A_\beta\sum_{\rho\in\mathcal Z}|s-\rho|^{-\beta}
\]
converges locally uniformly on \(\mathbb C\setminus\mathcal Z\), by the tail estimate (2.10) with \(\mu=\beta>1\); hence \(S_\beta\) is also continuous on \(\mathbb C\setminus\mathcal Z\). Since \(P_\beta=S_\beta\) a.e. by Theorem 1.1 and both are continuous, they agree everywhere on \(\mathbb C\setminus\mathcal Z\). This proves (1.8).

Finally, for \(|s|\le R\) and \(T\ge\max\{2,2R\}\), if \(|\gamma_\rho|>T\) then
\[
 |s-\rho|\ge |\Im\rho|-|\Im s|\ge |\gamma_\rho|-R\ge \frac12|\gamma_\rho|.
\]
Therefore
\[
 \sum_{\substack{\rho\in\mathcal Z\\|\gamma_\rho|>T}}|s-\rho|^{-\beta}
 \le 2^\beta\sum_{\substack{\rho\in\mathcal Z\\|\gamma_\rho|>T}}
 |\gamma_\rho|^{-\beta}
 \le 2^\beta C_Z\frac{\beta^2}{(\beta-1)^2}T^{1-\beta}\log(e+T),
\]
which is (1.9). \(\square\)

---

## 5. Sharpness for \(0<\beta\le1\) (Theorem 1.3)

### 5.1. Divergence of the pointwise zero series

Fix \(s_0\notin\mathcal Z\) and \(0<\beta\le1\). The Riemann--von Mangoldt asymptotic (which gives both signs)
\[
 N(T)=\frac{T}{\pi}\log\frac{T}{2\pi}+O(\log T)
\]
implies that for \(T\ge T_0\), \(N(2T)-N(T)\ge c_0 T\log T\) with \(c_0>0\). For \(T\) large, every zero with \(T\le|\Im\rho|\le2T\) satisfies
\[
 |s_0-\rho|\le |s_0|+|\rho|\le C_0 T
\]
(with \(C_0\) depending only on \(s_0\)), hence
\[
 \sum_{\substack{\rho\in\mathcal Z\\T\le|\Im\rho|\le2T}}
 |s_0-\rho|^{-\beta}
 \ge (N(2T)-N(T))(C_0T)^{-\beta}
 \ge c_\beta T^{1-\beta}\log T .
\]
This gives (1.10). For \(\beta<1\) the right side grows like \(T^{1-\beta}\log T\); for \(\beta=1\) the shells give at least \(\log T\) each, and summing over dyadic shells gives a lower bound of order \((\log T)^2\). Thus the pointwise series diverges to \(+\infty\).

### 5.2. Divergence of the ball-cutoff Marchaud integral

We use Jensen's formula in the form
\[
 \frac1{2\pi}\int_0^{2\pi}F(Re^{i\theta})\,d\theta
 =\log|\xi(0)|+\sum_{|\rho|\le R}\log\frac{R}{|\rho|}.
 \tag{5.1}
\]
Again from the classical zero-counting asymptotic, for large \(R\),
\[
 N_{\rm abs}(R):=\#\{\rho:|\rho|\le R\}\ge c_1 R\log R
\]
with \(c_1>0\) (zeros lie in the strip \(|\Re\rho|<1\), so zeros with
\(|\Im\rho|\le R-1\) are counted by \(N_{\rm abs}(R)\)). Integration by parts gives
\[
 \sum_{|\rho|\le R}\log\frac{R}{|\rho|}
 =\int_0^R\frac{N_{\rm abs}(t)}{t}\,dt
 \ge c_2 R\log R
\]
for \(R\ge R_0\). Hence
\[
 \frac1{2\pi}\int_0^{2\pi}F(Re^{i\theta})\,d\theta\ge c_3 R\log R
 \qquad(R\ge R_0).
 \tag{5.2}
\]
Fix \(s_0\notin\mathcal Z\). For \(R\ge R_0\) large put
\[
 A_R:=\{R\le|y-s_0|\le2R\},\qquad
 A_R':=\{R+|s_0|\le|y|\le2R-|s_0|\}\subset A_R .
\]
For \(y\in A_R\), write \(r=|y|\). Using (5.2),
\[
 \int_{A_R'}F(y)\,d^2y
 =\int_{R+|s_0|}^{2R-|s_0|}
  \left(\int_0^{2\pi}F(re^{i\theta})\,d\theta\right)r\,dr
 \ge c_4\int_R^{2R}r^2\log r\,dr
 \ge c_5 R^3\log R .
\]
On \(A_R'\) one has \(|y-s_0|\le2R\), while \(|F(y)|\) on the complement
\(A_R\setminus A_R'\) is bounded by \(C R\log^2 R\) (the complement has area
\(O(|s_0|R)\); logarithmic zeros contribute an integrable amount). Therefore
\[
 \int_{A_R}F(y)|y-s_0|^{-2-\beta}\,d^2y
 \ge (2R)^{-2-\beta}c_5 R^3\log R
     -C|s_0|R\cdot R\log^2 R\cdot R^{-2-\beta}
 \ge c_6 R^{1-\beta}\log R
\]
for \(R\) sufficiently large. Also
\[
 |F(s_0)|\int_{A_R}|y-s_0|^{-2-\beta}\,d^2y
 \le C R^{-\beta}.
\]
Consequently the contribution of \(A_R\) to the ball-cutoff integral is
\[
 \int_{A_R}\frac{F(s_0)-F(y)}{|s_0-y|^{2+\beta}}\,d^2y
 \le C R^{-\beta}-c_6 R^{1-\beta}\log R
 \le -\frac{c_6}{2}R^{1-\beta}\log R
 \tag{5.3}
\]
for all large \(R\). Summing (5.3) over dyadic annuli \(R=2^kR_1\), the total is \(-\infty\) for \(0<\beta\le1\). Multiplying by \(C_{2,\beta}>0\) proves (1.11). \(\square\)

---

## 6. Local singularity and \(L^p\) threshold (Theorem 1.4, Corollary 1.5)

Let \(\rho\in\mathcal Z\) have multiplicity \(m\), and let \(\chi\in C_c^\infty(\mathbb R^2)\) equal \(1\) near \(\rho\). Choose \(\chi\) supported in a small disc containing no other zero. In that disc,
\[
 \log|\xi(s)|=m\log|s-\rho|+G_\rho(s),\qquad G_\rho\in C^\infty.
\]
Then
\[
 \chi(s)\log|\xi(s)|
 =m\,\chi(s)\log|s-\rho|+\chi(s)G_\rho(s).
\]
Now
\[
 \chi\log|s-\rho|
 =\log|s-\rho|+(\chi-1)\log|s-\rho|.
\]
The second summand is smooth on all of \(\mathbb R^2\) (it is \(0\) near \(\rho\) and smooth where \(\chi\ne1\)) and has at most logarithmic growth at infinity. Since the symbol \(|\eta|^\beta\) is smooth away from \(\eta=0\), the operator \(D_R^\beta\) is pseudolocal and maps this smooth function to a \(C^\infty\) function; hence Lemma 2.1 gives, in a neighbourhood of \(\rho\),
\[
 D_R^\beta\bigl(\chi\log|\xi|\bigr)
 =-m A_\beta|s-\rho|^{-\beta}+\text{a }C^\infty\text{ function}.
\]
This proves (1.12).

For the \(L^p\) assertion, since the remainder is bounded near \(\rho\),
\[
 |s-\rho|^{-\beta}\in L^p_{\rm loc}\text{ near }\rho
 \quad\Longleftrightarrow\quad
 \int_0^\varepsilon r^{-\beta p}r\,dr<\infty
 \quad\Longleftrightarrow\quad
 \beta p<2 .
 \tag{6.1}
\]
At \(\beta p=2\) the integral is \(\int_0^\varepsilon r^{-1}dr=\infty\) logarithmically. The coefficient \(-m A_\beta\ne0\) and bounded remainders cannot cancel the singularity because if both the singular term and the sum belonged to \(L^p\), then their difference would too. This proves (1.13).

If \(\beta p<2\), then for every \(\chi\in C_c^\infty(\mathbb R^2)\), the support of \(\chi\) contains at most finitely many zeros; near each zero the singular part is in \(L^p\) by (6.1), and away from zeros \(D_R^\beta(\chi\log|\xi|)\) is smooth (indeed, the singularity is at finitely many points and is locally \(L^p\)). Hence \(D_R^\beta(\chi\log|\xi|)\in L^p_{\rm loc}(\mathbb R^2)\), unconditionally, whenever \(\beta p<2\). Thus the endpoint \(\beta p=2\) is sharp and the local \(L^p\) test is blind below it.

### Proof of Corollary 1.5

Assume RH. Then \(\xi\) has no zeros in \(\Omega=\{\tfrac12<\Re s<1\}\): all nontrivial zeros lie on \(\Re s=\tfrac12\), and the trivial zeros of \(\zeta\) are cancelled in \(\xi\). Thus \(\log|\xi|\) is real analytic on \(\Omega\); for any \(V\Subset\Omega\) and cutoff \(\chi\equiv1\) on \(V\) supported in a slightly larger neighbourhood of \(\bar V\subset\Omega\), \(\chi\log|\xi|\in C_c^\infty(\Omega)\), so \(D_R^\beta(\chi\log|\xi|)\in C^\infty\), hence in \(L^p(V)\).

Conversely, if (1.14) holds for all \(V\), suppose RH fails. Then some nontrivial zero \(\rho\) has \(\Re\rho\ne\tfrac12\). By the functional equation \(\xi(1-s)=\xi(s)\), either \(\rho\) or \(1-\rho\) lies in \(\Omega\); call it \(\rho_0\). Choose \(V\Subset\Omega\) containing \(\rho_0\) and a cutoff \(\chi\equiv1\) near \(\rho_0\). By (1.12)--(1.13), since \(\beta p\ge2\), \(D_R^\beta(\chi\log|\xi|)\notin L^p_{\rm loc}\) near \(\rho_0\), contradiction. \(\square\)

**Remark 6.1 (Pole and trivial-zero contributions; why \(\xi\) is clean).**
At \(s=1\), \(\zeta(s)=1/(s-1)+O(1)\), so \(\log|\zeta(s)|=-\log|s-1|+O(1)\) and
\(D_R^\beta\log|\zeta|=+A_\beta|s-1|^{-\beta}+\)(smooth) near \(s=1\). At each simple trivial zero \(s=-2n\) (\(n\ge1\)) one has \(\log|\zeta(s)|=\log|s+2n|+O(1)\), contributing \(-A_\beta|s+2n|^{-\beta}\). In the completed function \(\xi\), the factor \(\tfrac12s(s-1)\pi^{-s/2}\Gamma(s/2)\) cancels the pole \(s=1\), the trivial zeros \(-2n\), and is nonvanishing at \(s=0,1\); indeed \(\xi(0)=\xi(1)=\tfrac12\). Hence no pole or trivial-zero term appears in Theorems 1.1--1.4. For \(\zeta\) itself, in the strip \(\Omega\) these factors are smooth and nonzero, so the local singular expansion (1.12) for zeros is unchanged; the explicit pole/trivial-zero terms above would simply be added to the zero sum.

---

## 7. Numerical verification

The deterministic script `verify.py` in this directory checks, using explicit quadrature and the first 80 tabulated zero ordinates:

1. the algebraic identity \(A_\beta=(2\pi/\beta^2)C_{2,\beta}\), positivity of the constants, \(A_1=1\), and \(A_\beta/(2-\beta)\to1\);
2. the angular Jensen identity used in Lemma 2.1 and the radial integral \(\int_1^\infty \lambda^{-1-\beta}\log\lambda\,d\lambda=\beta^{-2}\);
3. the pointwise PV Marchaud identity (2.1) for the two-zero model \(P(s)=(s-\rho)(s-(1-\rho))\) at \(\beta=0.5,1.0,1.5\) (direct 2D quadrature agrees with the zero sum to about \(10^{-5}\));
4. the paired Hadamard product (2.4) against mpmath's \(\xi\) at \(s=0.6+0.3i\), and the elementary growth majorant \(F\le10(1+r)\log(2+r)\);
5. the explicit truncation estimate (1.9) on actual zeros at \(\beta=1.5\);
6. convergence of the distributional mean-zero pairing (3.2) at \(\beta=1/2\), where the pointwise zero series diverges;
7. the local \(L^p\) threshold integrals below, at, and above \(\beta p=2\).

The saved output ends in `ALL CHECKS PASSED`. Numerical agreement is corroboration only, not part of the proof.

---

## 8. Scope, limitations, and what is not claimed

- **No proof of RH.** RH is never assumed or proved. Corollary 1.5 is a zero-set equivalence only.
- **Sharpness of the pointwise threshold.** For \(1<\beta<2\), the symmetric principal value (1.7) is the natural pointwise fractional Laplacian; for \(0<\beta\le1\) we prove both the zero sum and the ball-cutoff Marchaud integral diverge at every \(s_0\notin\mathcal Z\). We do not claim a pointwise renormalized identity in that range; only the distributional identity modulo constants of Theorem 1.1 survives, tested against zero-mean functions.
- **Endpoint \(\beta=2\).** We stop at \(0<\beta<2\), because \(|s-\rho|^{-\beta}\) ceases to be locally integrable at \(\beta=2\). The endpoint is the classical Poincaré--Lelong identity \(D_R^2\log|\xi|=-2\pi\sum_\rho m_\rho\delta_\rho\) (since \(D_R^2=-\Delta\) and \(\Delta\log|s-\rho|=2\pi\delta_\rho\)); the limit \( -A_\beta|s-\rho|^{-\beta}\) as \(\beta\to2^-\) is consistent with this, but the \(\beta=2\) delta identity is not used or needed here.
- **No canonical constant at \(\beta\le1\).** On zero-mean tests the additive constant is immaterial; we do not fix a canonical renormalized constant for the divergent zero sum in that range.
- **Constants.** \(C_{2,\beta}\), \(A_\beta\), and the truncation constants in (1.9), (3.12) are explicit; \(C_Z\) is explicitly admissible as \(10^4\), though not optimized. No numerical optimality is claimed.
- **Literature priority.** No priority claim is made for any classical ingredient or for the new formulas.

---

## References to prior project material and sources

See `sources.md` in this directory.
