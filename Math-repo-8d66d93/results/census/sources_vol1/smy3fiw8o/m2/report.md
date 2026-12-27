# Fractional moments of the Riemann zeta function and of its zero set: sharp abscissae, Marchaud–Mellin identities, and radial-moment blindness

**Member:** m2, swarm `smy3fiw8o`  
**Status:** self-contained investigation. The Riemann Hypothesis (RH) is an **open hypothesis** throughout and is never asserted or proved here. All numbered results below are proved unconditionally unless a statement explicitly says “assuming RH”.

---

## 0. Conventions, definitions, and warnings

### 0.1 The completed xi-function and its zeros

Let
\[
\xi(s):=\frac12 s(s-1)\pi^{-s/2}\Gamma\!\left(\frac{s}{2}\right)\zeta(s)
=(s-1)\pi^{-s/2}\Gamma\!\left(1+\frac{s}{2}\right)\zeta(s).
\]
The second form removes the apparent pole at \(s=0\); \(\xi\) is entire of order \(1\), real on \(\mathbb R\), and satisfies \(\xi(s)=\xi(1-s)\) and \(\xi(0)=\xi(1)=\frac12\). Its zeros are exactly the nontrivial zeros of \(\zeta\),
\[
\rho=\beta+i\gamma,\qquad 0<\beta<1,
\]
counted with multiplicity. We write \(\mathcal Z_\xi\) for the multiset of all such zeros, symmetric under conjugation \(\rho\mapsto\bar\rho\) and under \(\rho\mapsto 1-\rho\). We write \(|\rho|=(\beta^2+\gamma^2)^{1/2}\) and use the principal logarithm
\[
\Log\rho=\log|\rho|+i\arg\rho,\qquad \arg\rho\in(-\pi/2,\pi/2),
\]
which is legitimate because \(\Re\rho>0\).

For a zero multiset we use
\[
N(T):=\#\{\rho\in\mathcal Z_\xi:0<\gamma\le T\},\qquad
N_{\mathrm{all}}(T):=\#\{\rho\in\mathcal Z_\xi:|\gamma|\le T\},
\]
and
\[
N_\rho(R):=\#\{\rho\in\mathcal Z_\xi:|\rho|\le R\}.
\]
All quantities in this report are dimensionless mathematical quantities; no physical units or dimensional parameters are introduced. All fractional orders \(\alpha,\beta\) are dimensionless real numbers unless explicitly stated. Complex powers are defined by the principal logarithm fixed above; for complex \(w\) and \(\rho\), \(\rho^{-w}=\exp(-w\Log\rho)\).

### 0.2 Three distinct notions of fractional moment

We distinguish explicitly:

1. **Radial zero moments.** For \(\alpha\in\mathbb C\) with \(\Re\alpha>1\),
   \[
   A(\alpha):=\sum_{\rho\in\mathcal Z_\xi}|\rho|^{-\alpha},\qquad
   A_{\mathbb C}(s):=\sum_{\rho\in\mathcal Z_\xi}|\rho|^{-s}
   =\int_0^\infty r^{-s}\,dN_\rho(r)\quad(\Re s>1).
   \]
   For real \(\alpha>0\), \(A(\alpha)\) is the radial fractional moment of the zero set; it depends only on the multiset of moduli \(\{|\rho|\}\). For \(\alpha\le 1\) the series diverges (Section 2).

2. **Complex fractional zero moments.** For \(\Re w>1\),
   \[
   F(w):=\sum_{\rho\in\mathcal Z_\xi}\rho^{-w}
   =\sum_{\rho\in\mathcal Z_\xi}e^{-w\Log\rho}.
   \]
   This retains the arguments of the zeros.

3. **Fractional Sobolev (Besicovitch) moments of \(\zeta\) on vertical lines.** Let
   \[
   \|f\|_{B^2}^2:=\lim_{T\to\infty}\frac{1}{2T}\int_{-T}^T |f(t)|^2\,dt
   \]
   whenever the limit exists, and let \(B^2\) be the Besicovitch space obtained by completing trigonometric polynomials in this mean-square norm. Let \(|D_t|^\alpha\) (\(\alpha\ge0\)) be the multiplier
   \[
   |D_t|^\alpha e^{-it\lambda}=|\lambda|^\alpha e^{-it\lambda},\qquad \lambda\in\mathbb R,
   \]
   with \(|D_t|^0=\mathrm{Id}\). (Thus \(|D_t|=(-\Delta_t)^{1/2}\) in the Fourier convention \(\widehat f(\tau)=\int e^{-it\tau}f(t)\,dt\).) For real \(\beta\ge0\) and \(\sigma>1/2\) we define
   \[
   V_\beta(\sigma):=\sum_{n=2}^{\infty}(\log n)^\beta n^{-2\sigma}.
   \]
   These are the squared \(B^2\)-norms of fractional derivatives of \(\zeta(\sigma+\cdot)\); they are exponentially more regular than the mere mean square, but their abscissa is independent of the fractional order (Section 3).

4. **Nonlinear \(L^p\) moments.** For \(p>0\),
   \[
   M_p(\sigma,T):=\frac1{2T}\int_{-T}^T|\zeta(\sigma+it)|^p\,dt .
   \]
   Only the rigorously elementary facts for \(p\le2\) and the necessary implication for \(p>2\) are stated in Section 3.4; no unproved critical-line moment asymptotics is used.

### 0.3 Fractional derivatives used below

On the half-line \(x>1\), for \(\beta>0\) with \(m=\lfloor\beta\rfloor\), define the Weyl–Marchaud derivative of a sufficiently smooth \(g\) by
\[
D_+^\beta g(x):=
\frac{1}{\Gamma(-\beta)}
\int_0^\infty
\frac{g(x+u)-\sum_{k=0}^{m}\dfrac{g^{(k)}(x)}{k!}u^k}{u^{1+\beta}}\,du
\qquad(\beta\notin\mathbb N),
\]
where \(\Gamma(-\beta)\) is defined by analytic continuation. For integer \(m\ge1\),
\[
D_+^m g(x):=(-1)^m g^{(m)}(x).
\]
The sign is fixed by the eigenfunction identity \(D_+^\beta e^{-\lambda x}=\lambda^\beta e^{-\lambda x}\) (\(\lambda>0\)), which follows by the standard Gamma integral; this is verified explicitly in Lemma 3.4 below. The symbol is \(|\xi|^\beta\) on whole-line functions; no complex branch ambiguity is used here because all powers \(|\rho|^{-\alpha}\), \((\log n)^\beta\) are taken with nonnegative real bases.

### 0.4 Admissible zero models

A (possibly infinite) multiset \(\mathcal Z\subset\{z\in\mathbb C:0<\Re z<1\}\) is called **admissible** if:

- (A1) it is invariant under \(z\mapsto\bar z\) and under \(z\mapsto1-z\);
- (A2) it has no finite accumulation point and \(\inf_{z\in\mathcal Z}|z|>0\);
- (A3) \(N_{\mathcal Z}(R):=\#\{z\in\mathcal Z:|z|\le R\}=O(R\log R)\) as \(R\to\infty\).

The actual multiset \(\mathcal Z_\xi\) is admissible: (A1) is classical, (A2) follows from discreteness of zeros and the existence of a first zero, and (A3) follows from Lemma 1.1 below.

### 0.5 Relation to the survey and to previous project inputs

The operator conventions (in particular the Fourier symbol \(|\xi|^{2s}\) of \((-\Delta)^s\), the Marchaud normalization, and the warning that the same word “fractional” labels different operators) are those of the project survey `results/fractional_calculus_survey.tex`. No theorem or construction of the survey or of the prior accepted project reports is re-targeted: the object here is the fractional moment calculus of the zeta zero multiset and of vertical-line moments, not Li coefficients/Jensen polynomials, not fractional heat flows on \(\xi\), not prime-counting smoothing, not Weil test-function spaces, and not Mellin transforms of the theta kernel.

---

## 1. Classical input lemmas

We isolate the standard theorems used. They are classical external tools, not claims of this report; precise references are in `references.md`.

**Lemma 1.1 (Riemann–von Mangoldt zero count).**
\[
N(T)=\frac{T}{2\pi}\log\frac{T}{2\pi}-\frac{T}{2\pi}+O(\log T),
\qquad
N_{\mathrm{all}}(T)=\frac{T}{\pi}\log\frac{T}{2\pi e}+O(\log T).
\]
Consequently,
\[
N_\rho(R)=\frac{R}{\pi}\log\frac{R}{2\pi e}+O(\log R)\qquad(R\to\infty).
\]

*Proof of the consequence.* Since \(0<\beta<1\),
\[
|\gamma|\le R-1\implies |\rho|\le\sqrt{\beta^2+\gamma^2}\le\sqrt{1+(R-1)^2}\le R,
\]
and \(|\rho|\le R\implies|\gamma|\le R\). Hence
\(N_{\mathrm{all}}(R-1)\le N_\rho(R)\le N_{\mathrm{all}}(R)\).
The difference \(N_{\mathrm{all}}(R)-N_{\mathrm{all}}(R-1)=O(\log R)\) by the displayed formula. Thus \(N_\rho(R)=N_{\mathrm{all}}(R)+O(\log R)\). \(\square\)

**Lemma 1.2 (Hardy–Littlewood mean square).** For every fixed \(\sigma>1/2\),
\[
\lim_{T\to\infty}\frac1{2T}\int_{-T}^T|\zeta(\sigma+it)|^2\,dt=\zeta(2\sigma).
\]
For \(\sigma\le1/2\) the normalized mean square is unbounded as \(T\to\infty\) (in particular it grows like \(\log T\) at \(\sigma=1/2\)).

**Lemma 1.3 (Convexity bound).** For fixed \(0<\sigma_0\le x\le1\) and every \(\varepsilon>0\),
\[
\zeta(x+iT)=O_{\sigma_0,\varepsilon}\!\left(T^{(1-x)/2+\varepsilon}\right)\qquad(T\to\infty).
\]
For \(x>1\), \(\zeta(x+iT)\) is bounded uniformly in \(T\).

**Lemma 1.4 (Hadamard product).** There is a constant \(B\in\mathbb C\) such that
\[
\xi(s)=\xi(0)e^{Bs}\prod_{\rho\in\mathcal Z_\xi}
\left(1-\frac{s}{\rho}\right)e^{s/\rho},
\]
the product converging absolutely and locally uniformly (after symmetric pairing). In particular \(\sum_\rho|\rho|^{-2}<\infty\), and for every integer \(m\ge2\),
\[
\sum_{\rho\in\mathcal Z_\xi}\rho^{-m}
=-\frac{1}{(m-1)!}\,(\log\xi)^{(m)}(0).
\tag{1.1}
\]

**Lemma 1.5 (Perron/Mellin inversion).** If \(A_{\mathbb C}(s)=\sum_{\rho}|\rho|^{-s}\) converges absolutely for \(\Re s>1\), then for every \(R>0\) that is not equal to a modulus \(|\rho|\),
\[
N_\rho(R)=\lim_{T\to\infty}\frac{1}{2\pi i}
\int_{c-iT}^{c+iT}A_{\mathbb C}(s)\frac{R^s}{s}\,ds
\qquad(c>1).
\tag{1.2}
\]
This is the standard Perron formula applied to the measure \(dN_\rho\).

---

## 2. Fractional moments over the zero set: exact abscissae, heat trace, truncation tails

### 2.1 Convergence abscissa and first singularity at \(\alpha=1\)

**Theorem 2.1 (sharp abscissa for zero moments).**
Let \(\alpha\in\mathbb R\) and \(w\in\mathbb C\) with \(\Re w>0\) initially.

1. The radial moment series
   \[
   A(\alpha)=\sum_{\rho\in\mathcal Z_\xi}|\rho|^{-\alpha}
   \]
   converges absolutely if and only if \(\alpha>1\). For \(\alpha\le1\) it diverges to \(+\infty\).
2. The complex moment series
   \[
   F(w)=\sum_{\rho\in\mathcal Z_\xi}\rho^{-w}
   \]
   converges absolutely if and only if \(\Re w>1\); on every half-plane \(\Re w\ge u_0>1\) it converges uniformly and defines an analytic function of \(w\).
3. The analytic radial transform \(A_{\mathbb C}(s)=\sum_\rho|\rho|^{-s}\) is holomorphic in \(\Re s>1\), and its abscissa of absolute convergence is \(s=1\).

*Proof.* For (1), apply Stieltjes integration by parts with \(dN_\rho\). For \(\alpha>0\),
\[
A(\alpha)=\int_{r_0}^{\infty}r^{-\alpha}\,dN_\rho(r)
=\alpha\int_{r_0}^{\infty}r^{-\alpha-1}N_\rho(r)\,dr
\]
(the boundary term at \(\infty\) vanishes because \(N_\rho(r)=O(r\log r)\) and \(\alpha>0\); the lower endpoint is finite because only finitely many zeros have \(|\rho|\le r_0\)). By Lemma 1.1 the integrand is comparable to
\[
\alpha\int^\infty r^{-\alpha}\log r\,dr,
\]
which converges exactly when \(\alpha>1\). For \(\alpha\le0\) terms do not tend to \(0\), and for \(0<\alpha\le1\) the integral and hence the series diverge.

For (2), \(|\rho^{-w}|=|\rho|^{-\Re w}\), so absolute convergence is exactly part (1) with \(\alpha=\Re w\). Uniform convergence on half-planes \(\Re w\ge u_0>1\) follows from the Weierstrass M-test with \(\sum|\rho|^{-u_0}<\infty\). Part (3) is the same statement for the radial series. \(\square\)

**Corollary 2.2 (second-order pole at the abscissa).** As \(\alpha\downarrow1\),
\[
A(\alpha)=\frac{1}{\pi(\alpha-1)^2}
-\frac{\log(2\pi)}{\pi(\alpha-1)}+O(1),
\tag{2.1}
\]
and in particular
\[
\lim_{\alpha\downarrow1}(\alpha-1)^2A(\alpha)=\frac1\pi.
\tag{2.2}
\]
*Proof.* Insert \(N_\rho(r)=\frac{r}{\pi}\log\frac{r}{2\pi e}+O(\log r)\) into
\(A(\alpha)=\alpha\int_{r_0}^\infty r^{-\alpha-1}N_\rho(r)\,dr\). The main term is, up to an \(O(1)\) change from the lower limit,
\[
\frac{\alpha}{\pi}\int_1^\infty r^{-\alpha}\left(\log r-\log(2\pi)-1\right)\,dr
=\frac{\alpha}{\pi}\left(\frac{1}{(\alpha-1)^2}
-\frac{\log(2\pi)+1}{\alpha-1}\right).
\]
The error term contributes \(O\bigl(\alpha\int_{r_0}^\infty r^{-\alpha-1}\log r\,dr\bigr)=O(1)\).
Writing \(\alpha=1+\varepsilon\) with \(\varepsilon=\alpha-1>0\), the main term is
\[
\frac{(1+\varepsilon)}{\pi}\left(\frac1{\varepsilon^2}-\frac{\log(2\pi)+1}{\varepsilon}\right)
=\frac1{\pi\varepsilon^2}-\frac{\log(2\pi)}{\pi\varepsilon}-\frac{\log(2\pi)+1}{\pi},
\]
which gives (2.1). \(\square\)

**Remark 2.3.** Corollary 2.2 is the exact Tauberian singularity corresponding to the \(T\log T\) zero-counting law; the double pole at \(\alpha=1\) is not removable by any symmetry argument. It already shows that no single threshold “\(A(\alpha)<\infty\)” can encode RH: its truth depends only on the universal zero density, not on the horizontal distribution of the zeros.

### 2.2 Heat trace and the Mellin representation

For \(t>0\) set
\[
H(t):=\sum_{\rho\in\mathcal Z_\xi}e^{-t|\rho|^2}.
\tag{2.3}
\]
Because \(N_\rho(R)=O(R\log R)\), the sum converges absolutely for every \(t>0\).

**Theorem 2.4 (Mellin–heat-trace identity and small-time heat trace).**

1. For every \(\alpha>1\),
   \[
   A(\alpha)=\frac{1}{\Gamma(\alpha/2)}
   \int_0^\infty t^{\alpha/2-1}H(t)\,dt.
   \tag{2.4}
   \]
   Conversely, the right side diverges for \(\alpha\le1\).
2. As \(t\downarrow0\),
   \[
   H(t)=\frac{1}{4\sqrt{\pi t}}
   \left(\log\frac1t-\gamma-2\log(4\pi)\right)
   +O\!\left(\log\frac1t\right),
   \tag{2.5}
   \]
   where \(\gamma\) is Euler's constant.
   In particular \(H(t)\sim \frac{1}{4\sqrt{\pi}}t^{-1/2}\log(1/t)\).

*Proof.* (1) For \(\alpha>1\), Tonelli's theorem applied to the nonnegative double sum gives
\[
\int_0^\infty t^{\alpha/2-1}H(t)\,dt
=\sum_\rho\int_0^\infty t^{\alpha/2-1}e^{-t|\rho|^2}\,dt
=\sum_\rho \Gamma(\alpha/2)|\rho|^{-\alpha},
\]
which is finite by Theorem 2.1. If \(\alpha\le1\), the inner integrals on the right still exist for each \(\rho\), but the resulting sum diverges; by Tonelli the left side is \(+\infty\).

(2) By Stieltjes integration by parts,
\[
H(t)=\int_0^\infty e^{-tr^2}\,dN_\rho(r)
=2t\int_0^\infty r e^{-tr^2}N_\rho(r)\,dr.
\]
Insert \(N_\rho(r)=\frac{r}{\pi}(\log r-\log(2\pi)-1)+O(\log r)\). Using
\[
\int_0^\infty r^2e^{-tr^2}\log r\,dr
=\frac{\sqrt\pi}{8t^{3/2}}(\psi(3/2)-\log t),
\qquad
\int_0^\infty r^2e^{-tr^2}\,dr=\frac{\sqrt\pi}{4t^{3/2}},
\]
\(\psi(3/2)=-\gamma-2\log2+2\), and estimating the error term by \(O(\log(1/t))\), we obtain
\[
H(t)=\frac{2t}{\pi}\left[
\frac{\sqrt\pi}{8t^{3/2}}\bigl(\psi(3/2)-\log t\bigr)
-\bigl(\log(2\pi)+1\bigr)\frac{\sqrt\pi}{4t^{3/2}}
\right]+O\!\left(\log\frac1t\right)
\]
\[
=\frac{1}{4\sqrt{\pi t}}\left[\log\frac1t-\gamma-2\log(4\pi)\right]
+O\!\left(\log\frac1t\right).
\]
\(\square\)

**Remark 2.5.** Inserting the leading part \(H(t)\sim(4\sqrt\pi)^{-1}t^{-1/2}\log(1/t)\) into (2.4) and using \(\Gamma(\alpha/2)\to\Gamma(1/2)=\sqrt\pi\) gives \(\int_0 t^{(\alpha-1)/2-1}\log(1/t)\,dt=4/(\alpha-1)^2\), hence \(1/(\pi(\alpha-1)^2)\), in agreement with (2.2). Thus the double pole in the zero-moment function and the logarithmic blow-up of the heat trace are exactly dual under Mellin transform.

### 2.3 Finite truncation tails

**Theorem 2.6 (exact tail formula and size).** Fix \(\alpha>1\). For every \(T>0\) that is not a modulus of a zero,
\[
A(\alpha)-\sum_{\substack{\rho\in\mathcal Z_\xi\\|\rho|\le T}}|\rho|^{-\alpha}
=-T^{-\alpha}N_\rho(T)+\alpha\int_T^\infty r^{-\alpha-1}N_\rho(r)\,dr.
\tag{2.6}
\]
Consequently, as \(T\to\infty\),
\[
A(\alpha)-\sum_{|\rho|\le T}|\rho|^{-\alpha}
=\frac{1}{\pi(\alpha-1)}T^{1-\alpha}\log T
+O_\alpha(T^{1-\alpha}).
\tag{2.7}
\]
In particular the truncation error depends only on the zero-counting asymptotic, not on the truth of RH.

*Proof.* Stieltjes integration by parts on \((T,\infty)\). For the asymptotics, substitute \(N_\rho(r)=\frac r\pi\log r+O(\log r)\); using
\(\int_T^\infty r^{-\alpha}\log r\,dr
=T^{1-\alpha}\left(\frac{\log T}{\alpha-1}+\frac{1}{(\alpha-1)^2}\right)\),
the boundary term \(-T^{-\alpha}N_\rho(T)\) combines to give the coefficient \(1/[\pi(\alpha-1)]\), while the \(O(\log r)\) part gives \(O(T^{-\alpha}\log T)\) and the constants in \(\log(r/(2\pi e))\) give \(O(T^{1-\alpha})\). \(\square\)

### 2.4 Exact integer complex-moment identities

**Proposition 2.7.** For every integer \(m\ge2\),
\[
F(m)=\sum_{\rho\in\mathcal Z_\xi}\rho^{-m}
=-\frac{1}{(m-1)!}\,(\log\xi)^{(m)}(0).
\tag{2.8}
\]
In particular,
\[
\sum_{\rho\in\mathcal Z_\xi}\frac1{\rho^2}
=-(\log\xi)''(0)
=\left(\frac{\xi'(0)}{\xi(0)}\right)^2-\frac{\xi''(0)}{\xi(0)}
=\frac{\xi'(0)^2-\xi(0)\xi''(0)}{\xi(0)^2};
\tag{2.9}
\]
the series converges absolutely for every \(m\ge2\).

*Proof.* From Lemma 1.4,
\[
\log\xi(s)=\log\xi(0)+Bs+\sum_\rho\left(\log(1-s/\rho)+s/\rho\right)
\]
near \(s=0\). The nearest nonzero zero is at distance \(>0\) from \(0\), and for \(m\ge2\) the differentiated summands are bounded by \(O(|\rho|^{-m})\) with \(\sum_\rho|\rho|^{-m}<\infty\) by Lemma 1.1. Termwise differentiation is therefore justified and gives
\[
(\log\xi)^{(m)}(0)=\sum_\rho
\left.\frac{d^m}{ds^m}\log(1-s/\rho)\right|_{s=0}
=-(m-1)!\sum_\rho\rho^{-m}.
\]
\(\square\)

Proposition 2.7 supplies an exact check of the principal value of a fractional moment at integer order against derivatives of the completed xi-function; it does **not** extend to noninteger \(w\) by simply differentiating \(\log\xi\) at \(0\) because the Dirichlet-type series \(F(w)\) has abscissa \(1\).

---

## 3. Fractional Sobolev moments of \(\zeta\) on vertical lines

### 3.1 Bohr–Besicovitch expansion for \(\sigma>1/2\)

**Lemma 3.1 (Bohr coefficients).** For every fixed \(\sigma>1/2\) and every integer \(n\ge1\),
\[
\lim_{T\to\infty}\frac1{2T}\int_{-T}^T\zeta(\sigma+it)e^{it\log n}\,dt=n^{-\sigma}.
\tag{3.1}
\]

*Proof.* For \(n=1\) the formula is the mean value of \(\zeta(\sigma+it)\). For general \(n\), put
\[
F_n(s):=\zeta(s)n^{s-\sigma}.
\]
On the vertical line \(s=\sigma+it\) one has \(n^{s-\sigma}=n^{it}\), so
\[
\frac1{2T}\int_{-T}^T\zeta(\sigma+it)e^{it\log n}\,dt
=\frac{1}{2Ti}\int_{\sigma-iT}^{\sigma+iT}F_n(s)\,ds .
\]
If \(\sigma>1\), the absolutely convergent Dirichlet series for \(\zeta\) gives (3.1) directly by orthogonality of \(e^{it\log m}\). Assume \(1/2<\sigma<1\) and let \(c=2\). Shift the contour to \(\Re s=c\). The rectangle \((\sigma,c)\times(-T,T)\) contains precisely the pole \(s=1\) of \(\zeta\), where
\(\operatorname{Res}_{s=1}F_n(s)=n^{1-\sigma}\). The horizontal integrals satisfy, uniformly for \(x\in[\sigma,c]\),
\[
|\zeta(x\pm iT)|\le C_\varepsilon T^{(1-x)/2+\varepsilon}
\le C_\varepsilon T^{(1-\sigma)/2+\varepsilon}
\]
by Lemma 1.3 (for \(x\ge1\), use boundedness), while \(n^{x\pm iT-\sigma}=O(n^{c-\sigma})\). Hence each horizontal integral is
\(O(T^{(1-\sigma)/2+\varepsilon})\), and after division by \(2T\) it tends to \(0\) since \((1-\sigma)/2<1\). On the right vertical line,
\[
\frac{1}{2Ti}\int_{c-iT}^{c+iT}F_n(s)\,ds
=\frac1{2T}\int_{-T}^T n^{-\sigma}\sum_{m=1}^{\infty}\left(\frac{n}{m}\right)^{c+it}dt
\longrightarrow n^{-\sigma}.
\]
Indeed, the term \(m=n\) contributes \(n^{-\sigma}\) times \(1\). For \(m\ne n\) write
\[
J_m(T):=\frac1{2T}\int_{-T}^T e^{it\log(n/m)}\,dt
=\frac{\sin\!\bigl(T\log(n/m)\bigr)}{T\log(n/m)},
\qquad
|J_m(T)|\le \min\!\left(1,\frac1{T|\log(n/m)|}\right).
\]
We show that the sum over \(m\ne n\) tends to \(0\) for fixed \(n\) as \(T\to\infty\). Split it into three ranges.

(i) \(|m-n|\le n/T\): for \(T>2n\) this interval contains no integer \(m\ne n\), so this part is zero (for arbitrary \(T\) it is trivially \(O_n(1/T)\)); when nonempty, each term has \(|J_m(T)|\le1\) and \((n/m)^c=O_n(1)\).

(ii) \(n/T<|m-n|\le n/2\): here \(n/m\in[2/3,2]\), so \((n/m)^c=O(1)\), and
\(|\log(n/m)|\ge c_0|m-n|/n\) for a constant \(c_0>0\) depending only on the range. Thus this part is
\[
O\!\left(\frac{n}{T}\sum_{\substack{n/T<|m-n|\le n/2}}\frac1{|m-n|}\right)
=O\!\left(\frac{n\log T}{T}\right)\longrightarrow0.
\]

(iii) \(|m-n|>n/2\): for fixed \(n\) the sum
\[
\sum_{|m-n|>n/2}\frac{(n/m)^c}{|\log(n/m)|}
\]
converges: for \(m>3n/2\) (equivalently \(m>n+n/2\)) it is bounded by a constant times
\(n^c\sum_{m>3n/2}m^{-c}\), while \(m<n/2\) contains only finitely many terms and \(|\log(n/m)|\ge\log2\). Hence this part is \(O_n(1/T)\).

All three parts tend to \(0\); therefore the right vertical average tends to \(n^{-\sigma}\). The pole contribution \(n^{1-\sigma}/T\to0\). Thus (3.1) follows. \(\square\)

**Theorem 3.2 (fractional Sobolev/Besicovitch moments: exact identity and \(\alpha\)-independent abscissa).** Let \(\sigma>1/2\).

1. \(\zeta(\sigma+\cdot)\in B^2\) and
   \[
   \zeta(\sigma+it)=\sum_{n=1}^{\infty}n^{-\sigma}e^{-it\log n}
   \quad\text{in }B^2,
   \tag{3.2}
   \]
   with
   \[
   \|\zeta(\sigma+\cdot)\|_{B^2}^2=\zeta(2\sigma).
   \tag{3.3}
   \]
2. For every \(\alpha\ge0\), the fractional derivative \(|D_t|^\alpha\zeta(\sigma+\cdot)\) belongs to \(B^2\) and
   \[
   \|\,|D_t|^\alpha\zeta(\sigma+\cdot)\,\|_{B^2}^2
   =\begin{cases}
   V_{2\alpha}(\sigma)=\displaystyle\sum_{n=2}^{\infty}(\log n)^{2\alpha}n^{-2\sigma},
      &\alpha>0,\\[2ex]
   \zeta(2\sigma),&\alpha=0.
   \end{cases}
   \tag{3.4}
   \]
3. For every fixed \(\alpha\ge0\), the series \(V_{2\alpha}(\sigma)\) converges if and only if \(\sigma>1/2\). At \(\sigma=1/2\), \(V_{2\alpha}(1/2)=+\infty\) for every \(\alpha\ge0\).

*Proof.* (1) Let \(S_N(t):=\sum_{n\le N}n^{-\sigma}e^{-it\log n}\). The frequencies \(\log n\) are distinct, so
\[
\frac1{2T}\int_{-T}^T|S_N(t)|^2dt=\sum_{n\le N}n^{-2\sigma}.
\]
Moreover by Lemma 3.1 and finiteness of the sum,
\[
\lim_{T\to\infty}\frac1{2T}\int_{-T}^T
\zeta(\sigma+it)\overline{S_N(t)}\,dt
=\sum_{n\le N}n^{-2\sigma}.
\]
Using Lemma 1.2 with \(M=\zeta(2\sigma)\),
\[
\limsup_{T\to\infty}\frac1{2T}\int_{-T}^T
|\zeta(\sigma+it)-S_N(t)|^2dt
=M-2\sum_{n\le N}n^{-2\sigma}+\sum_{n\le N}n^{-2\sigma}
=\sum_{n>N}n^{-2\sigma}\longrightarrow0.
\]
This proves (3.2) and the norm identity (3.3).

(2) Fix \(\alpha\ge0\). For finite trigonometric polynomials, \(|D_t|^\alpha\) is the Fourier multiplier \(|\lambda|^\alpha\). If \(\alpha>0\),
\[
\|\,|D_t|^\alpha S_N\,\|_{B^2}^2
=\sum_{n\le N}(\log n)^{2\alpha}n^{-2\sigma}.
\]
The right side converges as \(N\to\infty\) precisely when \(2\sigma>1\): if \(2\sigma>1\), choose \(\eta>0\) with \(2\sigma-\eta>1\) and use \(\log^{2\alpha}n=O_\eta(n^\eta)\); if \(2\sigma\le1\), the series diverges by the integral test (for \(2\sigma=1\), \(\int^\infty x^{-1}\log^{2\alpha}x\,dx=\infty\); for \(2\sigma<1\), the terms do not tend to zero). Hence for \(\sigma>1/2\) the functions \(|D_t|^\alpha S_N\) form a Cauchy sequence in \(B^2\), and we define \(|D_t|^\alpha\zeta\) as its limit; the norm identity (3.4) follows. For \(\alpha=0\) this is (3.3). Part (3) is the convergence criterion just proved. \(\square\)

**Corollary 3.3 (fractional order does not shift the abscissa).** For every fixed \(\alpha\ge0\), the fractional Sobolev moment \(|D_t|^\alpha\zeta(\sigma+\cdot)\) is finite precisely on the same half-plane \(\sigma>1/2\), independently of \(\alpha\). In particular, no amount of fractional differentiation in the vertical variable can move the convergence threshold beyond \(\Re s=1/2\).

### 3.2 Marchaud representation of the moments

Let \(g(x):=\zeta(x)-1=\sum_{n=2}^\infty n^{-x}\) for \(x>1\). Recall \(D_+^\beta\) from Section 0.3.

**Lemma 3.4 (eigenfunction identity).** For \(\beta>0\), \(\lambda>0\),
\[
D_+^\beta e^{-\lambda x}=\lambda^\beta e^{-\lambda x}.
\tag{3.5}
\]
*Proof.* For \(\beta\in(0,1)\),
\[
\int_0^\infty (e^{-\lambda u}-1)u^{-1-\beta}\,du
=-\frac{\Gamma(1-\beta)}{\beta}\lambda^\beta
=\Gamma(-\beta)\lambda^\beta ,
\]
using \(\Gamma(-\beta)=-\Gamma(1-\beta)/\beta\). Multiplying by \(\Gamma(-\beta)^{-1}\) proves (3.5). For noninteger \(\beta>1\), the Taylor-subtracted version gives the same identity by differentiating the convergent integral representation; for integer \(m\), \(D_+^m e^{-\lambda x}=(-1)^m(-\lambda)^m e^{-\lambda x}=\lambda^m e^{-\lambda x}\). \(\square\)

**Theorem 3.5 (Marchaud formula for fractional Sobolev moments).**
Let \(\sigma>1/2\) and write \(x=2\sigma>1\).

1. For \(0<\beta<1\),
   \[
   V_\beta(\sigma)
   =\frac{\beta}{\Gamma(1-\beta)}
   \int_0^\infty
   \frac{\zeta(2\sigma)-\zeta(2\sigma+u)}{u^{1+\beta}}\,du.
   \tag{3.6}
   \]
2. For every integer \(m\ge1\),
   \[
   V_m(\sigma)=(-1)^m\zeta^{(m)}(2\sigma).
   \tag{3.7}
   \]
3. More generally, for noninteger \(\beta>0\) with \(m=\lfloor\beta\rfloor\) and \(x=2\sigma>1\),
   \[
   V_\beta(\sigma)
   =D_+^\beta\bigl(\zeta(\cdot)-1\bigr)(x)
   =\frac{1}{\Gamma(-\beta)}
   \int_0^\infty
   \frac{\zeta(x+u)-\zeta(x)-\sum_{k=1}^{m}\frac{\zeta^{(k)}(x)}{k!}u^k}
        {u^{1+\beta}}\,du .
   \tag{3.8}
   \]
   (For \(m=0\) the finite sum is empty.)

*Proof.* For (1), observe that
\[
\zeta(x)-\zeta(x+u)=\sum_{n=2}^\infty n^{-x}(1-n^{-u}).
\]
All terms are nonnegative for \(u>0\), and interchanging sum with integral is justified because
\[
\sum_{n=2}^\infty n^{-x}\int_0^\infty(1-n^{-u})u^{-1-\beta}du
=\sum_{n=2}^\infty n^{-x}\frac{\Gamma(1-\beta)}{\beta}(\log n)^\beta
=\frac{\Gamma(1-\beta)}{\beta}V_\beta(\sigma)<\infty
\]
(\(x=2\sigma>1\) makes \(V_\beta\) finite for every fixed \(\beta\)). The same integral identity \(\int_0^\infty(1-e^{-\lambda u})u^{-1-\beta}du=\Gamma(1-\beta)\lambda^\beta/\beta\) gives (3.6). Part (2) is immediate from \(-\zeta'(x)=\sum_{n\ge2}(\log n)n^{-x}\) and repeated differentiation. Part (3) follows from the Taylor-subtracted integral representation, again using termwise integration justified by absolute convergence for \(x>1\). \(\square\)

**Remark 3.6.** Formula (3.6) is an exact Marchaud identity with no boundary term at \(u=0\) because the first difference vanishes linearly; (3.8) records the higher-order boundary subtraction explicitly. This is one of the exact fractional-calculus representations of zeta moments; unlike heuristic “fractional derivative of \(\zeta\)” statements, it holds only in the half-plane \(2\sigma>1\) because the Dirichlet series for \(\zeta-1\) converges there.

### 3.3 What the fractional Sobolev moments cannot do

**Proposition 3.7 (no-go for zero-free/RH certification from \(|D_t|^\alpha\)-moments).**

1. For every \(\alpha\ge0\) and every \(\sigma>1/2\), the exact value of
   \(\|\,|D_t|^\alpha\zeta(\sigma+\cdot)\,\|_{B^2}^2\) is given unconditionally by (3.4). Hence no statement of the form “these fractional Sobolev moments are finite” (or have a specified norm) can be equivalent to RH: all such statements hold unconditionally on \(\sigma>1/2\).
2. If RH fails, then there is a zero \(\rho_0=\beta_0+i\gamma_0\) with \(\beta_0>1/2\) (by the symmetry \(\rho\mapsto1-\rho\)). At \(\sigma=\beta_0\), all fractional Sobolev moments \(\|\,|D_t|^\alpha\zeta(\beta_0+\cdot)\,\|_{B^2}\) are finite for every \(\alpha\ge0\), although \(\zeta(\beta_0+i\gamma_0)=0\). Thus smoothness in this fractional Sobolev sense does not imply zero-freeness on the vertical line.

*Proof.* Part 1 is Theorem 3.2. For part 2, finiteness at \(\sigma=\beta_0>1/2\) follows from part 3 of Theorem 3.2; the vanishing is the definition of \(\rho_0\). \(\square\)

### 3.4 Nonlinear \(L^p\) moments: exact elementary facts

For \(p>0\), recall \(M_p(\sigma,T)=\frac1{2T}\int_{-T}^T|\zeta(\sigma+it)|^pdt\).

**Proposition 3.8.**

1. If \(0<p\le2\) and \(\sigma>1/2\), then
   \[
   \limsup_{T\to\infty}M_p(\sigma,T)\le\zeta(2\sigma)^{p/2}<\infty.
   \tag{3.9}
   \]
2. If \(p\ge2\) and the normalized \(p\)-th moments are bounded as \(T\to\infty\) at some \(\sigma\), then necessarily \(\sigma\ge1/2\). At \(\sigma=1/2\), \(M_2(1/2,T)\to+\infty\); hence at \(\sigma\le1/2\) the \(p\)-moments are unbounded for every \(p\ge2\).
3. For \(\sigma>1\), all \(M_p(\sigma,T)\) are bounded (indeed \(|\zeta(\sigma+it)|\le\zeta(\sigma)\)).

*Proof.* (1) Hölder's inequality on \([-T,T]\) with exponents \(2/p\) and \(2/(2-p)\) gives
\[
M_p(\sigma,T)\le\left(\frac1{2T}\int_{-T}^T|\zeta(\sigma+it)|^2dt\right)^{p/2},
\]
then use Lemma 1.2. (2) Lyapunov's inequality for the probability measure \(dt/(2T)\) gives
\[
\left(\frac1{2T}\int|\zeta|^2\right)^{1/2}
\le\left(\frac1{2T}\int|\zeta|^p\right)^{1/p}.
\]
If the right side is bounded then the mean square is bounded, contradicting Lemma 1.2 when \(\sigma<1/2\) or \(\sigma=1/2\). (3) follows from \(|\zeta(\sigma+it)|\le\sum n^{-\sigma}=\zeta(\sigma)\). \(\square\)

**Remark 3.9.** Proposition 3.8 is deliberately elementary and does not invoke unproved critical-line moment asymptotics. For \(p>2\) and \(1/2<\sigma\le1\), determining the exact boundedness threshold of \(M_p(\sigma,T)\) is a separate, harder mean-value problem; it is not needed for any result of this report (see Open Points).

---

## 4. What zero moments can and cannot force about the critical line

### 4.1 Radial fractional moments are blind to RH: an explicit theorem

**Theorem 4.1 (radial-moment blindness; finite quartet).** Fix \(a\in(0,1/2)\) and \(\gamma>1/2\). Define
\[
r_+:=\sqrt{\left(\tfrac12+a\right)^2+\gamma^2},\qquad
r_-:=\sqrt{\left(\tfrac12-a\right)^2+\gamma^2},
\]
\[
\gamma_+:=\sqrt{r_+^2-\tfrac14}=\sqrt{a^2+\gamma^2+a}>0,\qquad
\gamma_-:=\sqrt{r_-^2-\tfrac14}=\sqrt{a^2+\gamma^2-a}>0.
\]
Let
\[
\mathcal Z_{\mathrm{off}}(a,\gamma)
:=\left\{\tfrac12+a\pm i\gamma,\ \tfrac12-a\pm i\gamma\right\},
\]
\[
\mathcal Z_{\mathrm{cr}}(a,\gamma)
:=\left\{\tfrac12\pm i\gamma_+,\ \tfrac12\pm i\gamma_-\right\}.
\]
Then:

1. Both multisets have four elements and are invariant under conjugation and under \(z\mapsto1-z\).
2. Every element of \(\mathcal Z_{\mathrm{cr}}\) lies on \(\Re z=1/2\), while every element of \(\mathcal Z_{\mathrm{off}}\) has real part \(\frac12\pm a\ne\frac12\).
3. For every \(\alpha\in\mathbb C\),
   \[
   \sum_{\rho\in\mathcal Z_{\mathrm{off}}}|\rho|^{-\alpha}
   =2r_+^{-\alpha}+2r_-^{-\alpha}
   =\sum_{\rho\in\mathcal Z_{\mathrm{cr}}}|\rho|^{-\alpha}.
   \tag{4.1}
   \]
   In particular the two zero models have identical radial fractional moments of **every** order.

*Proof.* Multiplicities of moduli: in \(\mathcal Z_{\mathrm{off}}\), the two points \(\frac12+a\pm i\gamma\) both have modulus \(r_+\), and the two points \(\frac12-a\pm i\gamma\) both have modulus \(r_-\). In \(\mathcal Z_{\mathrm{cr}}\), the two points \(\frac12\pm i\gamma_+\) have modulus
\(\sqrt{1/4+\gamma_+^2}=r_+\), and the two points \(\frac12\pm i\gamma_-\) have modulus \(r_-\). Hence (4.1). Symmetries and real parts are immediate from the definitions. \(\square\)

**Corollary 4.2 (infinite radial blindness with zero counting).** There exist two infinite admissible zero multisets \(\mathcal Z_{\mathrm{cr}}^\infty,\mathcal Z_{\mathrm{off}}^\infty\) such that:

- every point of \(\mathcal Z_{\mathrm{cr}}^\infty\) lies on \(\Re z=1/2\);
- no point of \(\mathcal Z_{\mathrm{off}}^\infty\) lies on \(\Re z=1/2\);
- for every \(\alpha\in\mathbb R\),
  \[
  \sum_{\rho\in\mathcal Z_{\mathrm{cr}}^\infty}|\rho|^{-\alpha}
  =
  \sum_{\rho\in\mathcal Z_{\mathrm{off}}^\infty}|\rho|^{-\alpha},
  \tag{4.2}
  \]
  both sides being finite and equal for \(\alpha>1\), and \(+\infty\) for \(\alpha\le1\).

*Proof.* Choose \(a=\frac14\) and \(\gamma_k:=10k\) for \(k\ge1\), and let
\[
\mathcal Z_{\mathrm{cr}}^\infty:=\bigcup_{k=1}^\infty\mathcal Z_{\mathrm{cr}}\!\left(\tfrac14,10k\right),\qquad
\mathcal Z_{\mathrm{off}}^\infty:=\bigcup_{k=1}^\infty\mathcal Z_{\mathrm{off}}\!\left(\tfrac14,10k\right).
\]
All points have \(0<\Re z<1\), the symmetry properties are preserved by union, and the moduli grow linearly in \(k\), so both multisets have no finite accumulation point, are bounded away from \(0\), and satisfy \(N(R)=O(R)\) (hence (A3)). By Theorem 4.1, term-by-term the multiset of moduli of \(\mathcal Z_{\mathrm{cr}}^\infty\) equals that of \(\mathcal Z_{\mathrm{off}}^\infty\), with identical multiplicities; hence (4.2). For \(\alpha>1\) the sum is finite by Theorem 2.1 applied to the \(O(R)\) counting function; for \(\alpha\le1\), it diverges because there are four points with modulus \(\asymp k\) at each level \(k\). \(\square\)

**Remark 4.3.** The same construction can be combined with any common “background” zero multiset invariant under the symmetries, so the two models can even be arranged to share any prescribed counting asymptotic \(N(R)\sim \frac{R}{\pi}\log R\). Adding common zeros preserves equality of all radial moments. Thus even the exact Riemann–von Mangoldt density plus all radial fractional moments does not distinguish a critical-line model from a model with all zeros off the critical line.

**Remark 4.4 (radial Mellin inversion cannot help).** By Lemma 1.5, the analytic transform \(A_{\mathbb C}(s)=\sum|\rho|^{-s}\) determines \(N_\rho(R)\), hence the multiset of moduli. Corollary 4.2 shows that the multiset of moduli does not determine the real parts of the zeros. Therefore complexifying the radial exponent gives no cure: radial moments, even all of them analytically continued, are blind to the horizontal coordinate.

### 4.2 Complex fractional moments do retain the phases

**Theorem 4.5 (complex fractional moments determine an admissible zero multiset).**
Let \(\mathcal Z_1,\mathcal Z_2\) be two admissible multisets (Section 0.4), and put
\[
F_j(w):=\sum_{\rho\in\mathcal Z_j}\rho^{-w}\qquad(\Re w>1).
\]
If \(F_1(w)=F_2(w)\) for every complex \(w\) with \(\Re w>1\), then \(\mathcal Z_1=\mathcal Z_2\) as multisets.

*Proof.* Let \(\mathcal Z:=\mathcal Z_1\sqcup\mathcal Z_2\) with signed multiplicity \(c_\rho=+1\) for points contributing to \(\mathcal Z_1\) and \(-1\) for \(\mathcal Z_2\) (combined if a point occurs in both). Then
\[
G(w):=\sum_{\rho}c_\rho\rho^{-w}=0\qquad(\Re w>1),
\tag{4.3}
\]
the series converging absolutely and locally uniformly. Write \(\Log\rho=t_\rho+i\theta_\rho\) with \(t_\rho=\log|\rho|\), \(\theta_\rho\in(-\pi/2,\pi/2)\). By (A2)–(A3) and finiteness in bounded discs, the distinct values \(t_\rho\) form an increasing sequence \(t_1<t_2<\cdots\to\infty\), and each level set \(\{|\rho|=e^{t_k}\}\) is finite.

We prove by induction on \(k\) that \(c_\rho=0\) for all \(\rho\) with \(t_\rho=t_k\). Suppose all levels below \(t_k\) have been removed. Multiply (4.3) by \(e^{t_k w}\):
\[
0=\sum_{t_\rho=t_k}c_\rho e^{-i\theta_\rho w}
+\sum_{t_\rho>t_k}c_\rho e^{-(t_\rho-t_k)w}e^{-i\theta_\rho w}.
\tag{4.4}
\]
More explicitly, for \(w=u+iv\),
\[
e^{t_k w}\rho^{-w}
=e^{-(t_\rho-t_k)(u+iv)}e^{-i\theta_\rho(u+iv)}
=e^{-(t_\rho-t_k)u+\theta_\rho v}e^{-i(t_\rho-t_k)v}e^{-i\theta_\rho u}.
\]
Fix a real \(v_0\) and put \(w=u+iv_0\). Let \(u\to\infty\). Every term with \(t_\rho>t_k\) tends to \(0\) exponentially (since \(|\theta_\rho|\le\pi/2\) keeps the factor \(e^{\theta_\rho v_0}\) bounded independently of \(\rho\)), and the sum over those terms is dominated, for \(u\ge u_1>1\), by the absolutely convergent series \(e^{t_k u_1}\sum_\rho|c_\rho|e^{-u_1 t_\rho}<\infty\). Hence, by dominated convergence,
\[
\lim_{u\to\infty}\sum_{t_\rho=t_k}
c_\rho e^{\theta_\rho v_0}e^{-i\theta_\rho u}=0.
\]
The left side is a finite almost periodic exponential polynomial in \(u\) with distinct frequencies \(\theta_\rho\). Its mean square over \([0,U]\) is
\(\sum_{t_\rho=t_k}|c_\rho|^2e^{2\theta_\rho v_0}\) (orthogonality of distinct frequencies). Since the function tends pointwise to \(0\), its mean square tends to \(0\); therefore all coefficients \(c_\rho e^{\theta_\rho v_0}\) vanish. Taking \(v_0=0\) gives \(c_\rho=0\) for all \(\rho\) with \(t_\rho=t_k\). This completes the induction, so \(G\equiv0\) and \(\mathcal Z_1=\mathcal Z_2\). \(\square\)

**Corollary 4.6 (logical status of RH in moment language).** For an admissible zero multiset (in particular for the actual zero multiset of \(\xi\)), the complete complex moment function
\(\{F(w):\Re w>1\}\) determines the multiset (Theorem 4.5). Consequently, RH is equivalent to the statement that this uniquely determined multiset is supported on the line \(\Re z=1/2\). This is an exact information-theoretic characterization, not a positive-definite or finite-check criterion, and it does not prove RH.

**Remark 4.7.** Comparing Theorem 4.1 with Theorem 4.5 isolates exactly what is lost by radial fractional moments: the argument \(\theta_\rho=\arg\rho\) (equivalently the imaginary part of \(\Log\rho\)). The radial series only knows \(\log|\rho|\).

### 4.3 Finite models, polynomials, and finite zero data

**Proposition 4.8 (finite polynomial models with identical radial moments).**
For a finite multiset \(\mathcal Z\) invariant under \(z\mapsto1-z\) and conjugation, define
\[
\xi_{\mathcal Z}(s):=\prod_{\{\rho,1-\rho\}}
\frac{(s-\rho)(s-(1-\rho))}{\rho(1-\rho)},
\tag{4.5}
\]
where the product runs over unordered pairs \(\{\rho,1-\rho\}\) (with multiplicity) and the denominator is nonzero because \(0<\Re\rho<1\). Then \(\xi_{\mathcal Z}\) is a real polynomial satisfying
\[
\xi_{\mathcal Z}(0)=1,\qquad \xi_{\mathcal Z}(1-s)=\xi_{\mathcal Z}(s),
\tag{4.6}
\]
and its zero multiset is exactly \(\mathcal Z\).

For \(\mathcal Z_{\mathrm{off}}(a,\gamma)\) and \(\mathcal Z_{\mathrm{cr}}(a,\gamma)\) of Theorem 4.1, centered at \(u=s-\frac12\), the corresponding quartics are proportional to
\[
\xi_{\mathcal Z_{\mathrm{off}}}\!\left(\tfrac12+u\right)
\propto u^4+2(\gamma^2-a^2)u^2+(a^2+\gamma^2)^2,
\tag{4.7}
\]
\[
\xi_{\mathcal Z_{\mathrm{cr}}}\!\left(\tfrac12+u\right)
\propto u^4+2(\gamma^2+a^2)u^2+(a^2+\gamma^2)^2-a^2.
\tag{4.8}
\]
They are not scalar multiples of each other when \(a\ne0\), although their zero sets have identical radial fractional moments for every order.

*Proof.* For a pair \(\{\rho,1-\rho\}\),
\[
(s-\rho)(s-(1-\rho))=s^2-s+\rho(1-\rho),
\]
which is invariant under \(s\mapsto1-s\) and equals \(\rho(1-\rho)\) at \(s=0\). Multiplying over pairs gives (4.6). Reality follows from conjugation invariance. For the quartic formulas, set \(u=s-\frac12\). For \(\mathcal Z_{\mathrm{off}}\), the zeros in the \(u\)-plane are \(\pm a\pm i\gamma\), so the monic quartic is
\[
\bigl(u^2-(a+i\gamma)^2\bigr)\bigl(u^2-(a-i\gamma)^2\bigr)
=(u^2-a^2+\gamma^2)^2+4a^2\gamma^2
=u^4+2(\gamma^2-a^2)u^2+(a^2+\gamma^2)^2.
\]
For \(\mathcal Z_{\mathrm{cr}}\), the zeros are \(\pm i\gamma_\pm\), and \(\gamma_\pm^2=a^2+\gamma^2\pm a\), so the monic quartic is
\[
(u^2+\gamma_+^2)(u^2+\gamma_-^2)
=u^4+\bigl(\gamma_+^2+\gamma_-^2\bigr)u^2+\gamma_+^2\gamma_-^2
=u^4+2(a^2+\gamma^2)u^2+(a^2+\gamma^2)^2-a^2.
\]
The \(u^2\)-coefficients differ by \(4a^2\). \(\square\)

**Corollary 4.9 (finite zero data plus zero-counting law cannot certify RH).** Let \(E\subset\{0<\Re z<1\}\) be any finite symmetric set and let \(B\) be any admissible background multiset. Then there are two admissible multisets containing \(E\) (in the symmetric sense) and both having the same zero-counting asymptotic as \(B\), one all of whose extra zeros lie on \(\Re z=1/2\) and one having extra zeros off the line. In particular no finite list of zero locations, even combined with the Riemann–von Mangoldt asymptotic, forces RH.

*Proof.* Adjoin to \(E\cup B\) a finite quartet \(\mathcal Z_{\mathrm{cr}}(a,\gamma)\) in the first model and \(\mathcal Z_{\mathrm{off}}(a,\gamma)\) in the second, with \(a,\gamma\) chosen so both quartets lie outside the convex hull of \(E\cup B\) and so that adding them does not change the asymptotic counting function. Both are admissible and agree on \(E\); the first has all added zeros on the critical line, the second has none. (If one wants the two models to have identical *radial* moments as well, use all of Corollary 4.2 as the added block.) \(\square\)

---

## 5. Counterexamples and no-go statements for finite fractional data

### 5.1 All radial fractional moments do not force RH

Theorem 4.1 and Corollary 4.2 give a counterexample of the strongest possible kind: even the entire family \(\{A(\alpha):\alpha>1\}\) (and its analytic continuation \(A_{\mathbb C}(s)\)) agrees for a critical-line zero model and a fully off-line admissible zero model. This refutes any claim that “fractional moment sums over zeros determine/force the critical-line property” if only radial powers \(|\rho|^{-\alpha}\) are used.

### 5.2 Fractional Sobolev moments of \(\zeta\) do not force RH or zero-freeness

Proposition 3.7 gives the exact counterexample: on any line \(\sigma>1/2\), all fractional Sobolev moments are finite; if a zero exists with \(\beta>1/2\) (as must happen if RH fails), this happens on the very line containing that zero. Conversely, the identities (3.4), (3.6) hold unconditionally and involve only \(\zeta(2\sigma)\) and its derivatives/Marchaud integrals, not the horizontal coordinates of zeros.

### 5.3 Finite truncations of zero sums

Theorem 2.6 gives the exact truncation error. For any fixed \(T\) and any \(\alpha>1\),
\[
A(\alpha)-\sum_{|\rho|\le T}|\rho|^{-\alpha}
=\frac{T^{1-\alpha}\log T}{\pi(\alpha-1)}+O_\alpha(T^{1-\alpha}),
\]
with the same leading term for every admissible zero multiset having the Riemann–von Mangoldt density. Therefore knowing finitely many zeros (or computing the finite zero sum to any finite \(T\)) gives no information of the type “all remaining zeros lie on the critical line”: the tail is governed by the universal counting law.

### 5.4 What is genuinely positive in the fractional-moment direction

The exact positive content established here is:

- the sharp abscissae \(\alpha=1\) for zero moments and \(\sigma=1/2\) for fractional Sobolev moments, with exact double-pole singularity (2.1) and exact truncation tail (2.7);
- the exact Mellin–heat-trace identity (2.4) and small-time asymptotics (2.5);
- the exact Marchaud representation (3.6), (3.8) and derivative identities (3.7);
- the exact integer complex-moment identities (2.8);
- the structural separation: radial moments never determine the critical-line property (Theorem 4.1), whereas the full complex moment function determines the zero multiset (Theorem 4.5);
- the no-go statements of Propositions 3.7 and Corollaries 4.2, 4.9.

Nothing here proves or is equivalent to RH as a finite/positive criterion; RH remains open.

---

## 6. Numerical verification (corroboration only)

The script `verify_fractional_moments.py` in this directory numerically checks several exact identities; its saved output is `verification_output.txt`. Numerical checks are corroboration, not proofs. The script:

1. checks the quartet identity (4.1) for \(a=1/4,\gamma=20\) and several exponents;
2. checks that the complex second moment \(F(2)\) differs for the critical and off-line quartets, illustrating Theorem 4.5 vs Theorem 4.1;
3. checks the Marchaud identity (3.6) for \(\beta=1/2,\sigma=3/4\) by direct Dirichlet sum plus integral tail vs. numerical quadrature of the Marchaud integral;
4. checks the integer derivative identity \(V_1(\sigma)=-\zeta'(2\sigma)\);
5. checks the exact complex moment identity (2.8) at \(m=2\) using the first \(100\) pairs of zeros and the zero-counting tail estimate;
6. checks the Mellin–heat-trace identity (2.4) on the finite quartet model by direct quadrature;
7. checks the slow convergence of the Hardy–Littlewood mean square and of the Bohr coefficient (3.1) at \(\sigma=3/4\) for a finite \(T\).

Representative output is reproduced/read from `verification_output.txt`; the residuals are of the expected truncation sizes and are not used as proofs.

---

## 7. Open points and honest assessment

1. **RH is untouched.** No theorem above claims RH. The exact identities are consequences of the classical zero count, Hardy–Littlewood mean square, and the completed Hadamard product, combined with fractional-calculus operator identities.

2. **Nonlinear fractional \(L^p\) moments.** Proposition 3.8 settles \(0<p\le2\) and the necessity for \(p>2\), but the exact boundedness abscissa of \(M_p(\sigma,T)\) for \(p>2\) and \(1/2<\sigma\le1\) is a separate classical mean-value question not needed here; we do not claim it.

3. **Finite complex fractional moments.** We proved that all complex moments \(F(w)\) (\(\Re w>1\)) determine the zero multiset (Theorem 4.5), while all radial moments do not (Theorem 4.1). We did not construct an explicit pair of admissible models matching a prescribed finite list \(F(w_1),\dots,F(w_N)\); dimension counting suggests such pairs exist, but we leave a rigorous construction open. The radial counterexample is stronger for the radial notion actually natural for fractional moments \(|\rho|^{-\alpha}\).

4. **No positivity criterion.** The complex moment function \(F(w)\) is an analytic (Dirichlet-type) transform of the zero measure; no claim is made that its positivity, complete monotonicity, or any fractional transform of it is equivalent to RH. The survey's warning against formal fractional calculus is respected: all operators are defined by explicit Fourier/multiplier or Marchaud formulas with stated domains.

5. **Literature status.** Web search returned HTTP 402 during this run (as in several prior project runs), so no systematic literature-priority check was possible. Classical results are cited as standard background in `references.md`; all numbered results of this report are independently proved here and should be read as results of this investigation, not as claims of first publication.

---

## Appendix A. Summary table of exponents

| Object | Definition | Convergence / finiteness threshold | Exact boundary behavior |
|---|---|---|---|
| Radial zero moments \(A(\alpha)\) | \(\sum_\rho|\rho|^{-\alpha}\) | absolute iff \(\alpha>1\), all zeros counted | \((\alpha-1)^2A(\alpha)\to1/\pi\) |
| Complex zero moments \(F(w)\) | \(\sum_\rho\rho^{-w}\) | absolute iff \(\Re w>1\) | abscissa at \(\Re w=1\) |
| Heat trace \(H(t)\) | \(\sum_\rho e^{-t|\rho|^2}\) | finite all \(t>0\) | \(H(t)\sim(4\sqrt{\pi t})^{-1}\log(1/t)\) |
| Fractional Sobolev moments \(V_\beta(\sigma)\) | \(\sum_{n\ge2}(\log n)^\beta n^{-2\sigma}\) | finite iff \(\sigma>1/2\) for every fixed \(\beta\ge0\) | diverges at \(\sigma=1/2\) for all \(\beta\ge0\) |
| Nonlinear \(p\)-moments | \(\langle|\zeta(\sigma+it)|^p\rangle\) | finite for \(\sigma>1/2,0<p\le2\); boundedness for \(p\ge2\Rightarrow\sigma\ge1/2\) | \(p=2,\sigma=1/2\): diverges like \(\log T\) (classical) |

All thresholds are independent of fractional order where indicated; none is a finite criterion for RH.

---

## Appendix B. Notation index

- \(\xi\): completed zeta function; \(\rho=\beta+i\gamma\): nontrivial zero.
- \(N(T),N_{\mathrm{all}}(T),N_\rho(R)\): zero counting functions.
- \(A(\alpha),A_{\mathbb C}(s)\): radial zero moments / their analytic transform.
- \(F(w)\): complex fractional zero moments.
- \(H(t)\): zero heat trace.
- \(B^2\): Besicovitch mean-square space; \(|D_t|^\alpha\): fractional derivative with Fourier symbol \(|\tau|^\alpha\).
- \(V_\beta(\sigma)=\sum_{n\ge2}(\log n)^\beta n^{-2\sigma}\): fractional Sobolev moment.
- \(D_+^\beta\): Weyl–Marchaud derivative on the half-line (symbol \(\lambda^\beta\) on \(e^{-\lambda x}\)).
- \(M_p(\sigma,T)\): normalized nonlinear \(L^p\) moment.
