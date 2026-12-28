# Constructive estimates for fractional \(\Phi^4_d\): fractional Green functions, Wick-power thresholds, power counting, lattice variance, and Gaussian quadratic moments

**Member:** `m6` (direction `d4`) — swarm `smy4920nh`  
**Scope.** This report is a follow-up to swarm `smy45encj` and to the problem statement on interacting fractional Euclidean QFT and Osterwalder–Schrader (OS) reconstruction for fractional \(\Phi^4_3\).

All statements below are separated into three classes:
1. **Exact theorems/propositions for explicitly defined operators, Gaussian measures, finite lattices or finite-dimensional Gaussian integrals.**
2. **Standard perturbative power-counting statements** for the formal Euclidean Feynman integrals of fractional \(\Phi^4_d\), stated with their hypotheses and separated from nonperturbative existence.
3. **Remarks/obstructions** about the open continuum problem; no physical claims are made.

We do **not** claim a construction of a new interacting continuum measure, nor a proof of rotation invariance, uniqueness, mass gap, or any missing OS axiom for the Duch–Gubinelli–Rinaldi (DGR) accumulation points. Those remain open. What is proved here are quantitative estimates which explain several exact thresholds in the DGR window and sharpen the boundary between what is established and what is not.

---

## 0. Conventions and standing definitions

Let \(d\ge 1\), \(0<s\le 1\) (and usually \(s<d/2\)). Let
\[
L_s:=(-\Delta)^s
\]
be the **spectral** fractional Laplacian on \(\mathbb R^d\), i.e. the Fourier multiplier with symbol \(|\xi|^{2s}\), with the symmetric Fourier convention
\[
\widehat f(\xi)=\int_{\mathbb R^d}e^{-ix\cdot \xi}f(x)\,dx.
\]
For \(m>0\) define the massive fractional Green function
\[
G_{s,m}(x):=\frac{1}{(2\pi)^d}\int_{\mathbb R^d}\frac{e^{ix\cdot \xi}}{|\xi|^{2s}+m^2}\,d\xi,
\qquad C_{s,m}(f,g)=\langle f,G_{s,m}*g\rangle .
\tag{0.1}
\]
For \(m=0\) and \(0<s<d/2\), define \(G_{s,0}\) by the same formula with \(m=0\); as a distribution it equals the kernel of \((-\Delta)^{-s}\). The associated centered Gaussian generalized field \(\phi\) on \(\mathbb R^d\) has covariance
\[
\mathbb E_\mu[\phi(x)\phi(y)]=G_{s,m}(x-y),
\]
i.e. \(\phi\sim\mathcal N(0,((-\Delta)^s+m^2)^{-1})\). This is the covariance used in the free part of the DGR lattice action (with the lattice spectral fractional Laplacian, to which we return in Section 4).

On the flat torus \(\mathbb T^d_M=\mathbb R^d/(M\mathbb Z)^d\) and lattice \(\varepsilon\mathbb Z^d\), \(0<\varepsilon\), define
\[
G^{(\varepsilon,M)}_{s,m}(x,y)
=\frac{1}{2\varepsilon^d}\cdot \frac{1}{N}\sum_{k}
\frac{e^{ik\cdot(x-y)}}{\lambda_\varepsilon(k)^s+m^2},
\qquad N=(M/\varepsilon)^d,
\tag{0.2}
\]
where the sum runs over the Fourier modes \(k=2\pi n/M\), \(n\in(\mathbb Z/(M/\varepsilon)\mathbb Z)^d\), and
\(\lambda_\varepsilon(k)=\varepsilon^{-2}\Lambda(\varepsilon k)\),
\[
\Lambda(p):=4\sum_{j=1}^d\sin^2(p_j/2),\qquad p=\varepsilon k\in[-\pi,\pi]^d .
\tag{0.3}
\]
The factor \((2\varepsilon^d)^{-1}\) is exactly the one obtained from the quadratic part of the DGR action written in Section 4 (see (4.19) below).

We write
\[
\delta:=\;4s-d,\qquad s_n:=\frac{d(n-1)}{2n}\quad(n\ge1).
\tag{0.4}
\]
The condition \(\delta>0\), i.e. \(s>d/4\), is the subcriticality threshold of DGR and Brydges–Mitter–Scoppola; \(\delta=0\) is critical and \(\delta<0\) supercritical.

---

## 1. The fractional Green function: exact kernel, mass perturbation, and \(L^p\) thresholds

### Lemma 1.1 (massless Riesz kernel)
For \(0<s<d/2\),
\[
G_{s,0}(x)=c_{d,s}\,|x|^{2s-d},
\qquad
c_{d,s}=\frac{\Gamma(d/2-s)}{4^s\pi^{d/2}\Gamma(s)}>0 .
\tag{1.1}
\]

**Proof.** The standard Fourier transform of the Riesz kernel (see e.g. Stein) says that for \(0<\alpha<d\),
\[
\int_{\mathbb R^d}e^{-ix\cdot\xi}|x|^{-\alpha}\,dx
=\pi^{d/2}2^{d-\alpha}\frac{\Gamma((d-\alpha)/2)}{\Gamma(\alpha/2)}\,|\xi|^{\alpha-d}.
\tag{1.2}
\]
For completeness, (1.2) follows by inserting
\(|x|^{-\alpha}=\Gamma(\alpha/2)^{-1}\int_0^\infty t^{\alpha/2-1}e^{-t|x|^2}dt\),
using \(\int_{\mathbb R^d}e^{-t|x|^2-ix\cdot\xi}dx=(\pi/t)^{d/2}e^{-|\xi|^2/(4t)}\),
and substituting \(u=|\xi|^2/(4t)\). Putting \(\alpha=d-2s\) in (1.2) gives
\(\widehat{|x|^{2s-d}}(\xi)=2^{2s}\pi^{d/2}\Gamma(s)/\Gamma(d/2-s)\,|\xi|^{-2s}\).
Inverting the Fourier transform yields (1.1). \(\square\)

### Lemma 1.2 (mass perturbation)
Let \(0<s<d/2\). Then
\[
G_{s,m}-G_{s,0}
\]
is a bounded continuous function, with
\[
\|G_{s,m}-G_{s,0}\|_\infty
\le \frac{m^2}{(2\pi)^d}
\int_{\mathbb R^d}\frac{d\xi}{|\xi|^{2s}(|\xi|^{2s}+m^2)}
\tag{1.3}
\]
finite whenever
\[
\frac d4<s<\frac d2 .
\tag{1.4}
\]
In particular, in \(d=3\) this holds for every \(s\in(3/4,3/2)\), hence for the whole DGR window \(3/4<s\le1\).

**Proof.** The Fourier transform of \(G_{s,m}-G_{s,0}\) is
\[
\frac{1}{|\xi|^{2s}+m^2}-\frac1{|\xi|^{2s}}
=-\frac{m^2}{|\xi|^{2s}(|\xi|^{2s}+m^2)}.
\tag{1.5}
\]
At \(\xi\to0\) its modulus is \(\sim m^{-2}|\xi|^{-2s}\), integrable in \(d\) dimensions iff \(2s<d\).
At \(|\xi|\to\infty\) it behaves as \(m^2|\xi|^{-4s}\), integrable iff \(4s>d\).
Under (1.4) the right-hand side of (1.5) belongs to \(L^1(\mathbb R^d)\), so its inverse Fourier transform is bounded and continuous with the bound (1.3). \(\square\)

For \(0<s\le1\) one also has the useful positivity representation
\[
G_{s,m}(x)=\int_0^\infty e^{-m^2 t}p_t^{(s)}(x)\,dt\ge 0,
\qquad
\widehat{p_t^{(s)}}(\xi)=e^{-t|\xi|^{2s}},
\tag{1.6}
\]
because \(e^{-t|\xi|^{2s}}\) is the characteristic function of a symmetric \(2s\)-stable law for \(0<2s\le2\). Consequently
\[
0\le G_{s,m}(x)\le G_{s,0}(x)
\tag{1.7}
\]
for \(0<s\le1\) and \(m>0\).

### Lemma 1.3 (\(L^p\) local integrability)
Let \(0<s<d/2\).
1. For the massless kernel,
\[
G_{s,0}\in L^p_{\mathrm{loc}}(\mathbb R^d)
\quad\Longleftrightarrow\quad
1\le p<\frac{d}{d-2s}.
\tag{1.8}
\]
At \(p=d/(d-2s)\) the integral \(\int_{|x|<1}G_{s,0}(x)^p dx\) diverges logarithmically.
2. If additionally \(d/4<s<d/2\), the same criterion holds for \(G_{s,m}\) for every \(m>0\) (with the same critical \(p\)).
3. For \(p=2\):
\[
G_{s,0}\in L^2_{\mathrm{loc}}(\mathbb R^d)
\quad\Longleftrightarrow\quad s>\frac d4,
\tag{1.9}
\]
and at \(s=d/4\) one has \(\int_{|x|<1}G_{s,0}(x)^2dx=+\infty\) with logarithmic divergence.

**Proof.** By (1.1),
\[
\int_{|x|<1}|x|^{p(2s-d)}\,dx
=|S^{d-1}|\int_0^1 r^{p(2s-d)+d-1}\,dr,
\]
which is finite iff \(p(2s-d)+d>0\), i.e. \(p<d/(d-2s)\); at equality the exponent is \(-1\).
If \(d/4<s<d/2\), Lemma 1.2 writes \(G_{s,m}=G_{s,0}+R\) with \(R\) bounded. Since the positive singular part \(c_{d,s}|x|^{2s-d}\) dominates the bounded remainder near \(x=0\), integrability of \(|G_{s,m}|^p\) is the same as for \(G_{s,0}\).
For \(p=2\), \(2<d/(d-2s)\iff 2d-4s<d\iff s>d/4\). \(\square\)

### Proposition 1.4 (torus version)
Let \(d\ge1\), \(0<s\le1\), \(s<d/2\), \(m>0\), and \(M>0\). Define the continuum torus kernel
\[
G^{(M)}_{s,m}(x):=\frac1{M^d}\sum_{k\in\mathbb Z^d}
\frac{e^{2\pi i k\cdot x/M}}{|2\pi k/M|^{2s}+m^2}.
\tag{1.11}
\]
Then near \(x=0\),
\[
G^{(M)}_{s,m}(x)=c_{d,s}|x|^{2s-d}+O(1),
\tag{1.10}
\]
and consequently \(G^{(M)}_{s,m}\in L^2(\mathbb T_M^d)\) iff \(s>d/4\). More generally \(G^{(M)}_{s,m}\in L^p(\mathbb T_M^d)\) iff \(p<d/(d-2s)\).

**Proof (sketch of the standard torus Green-function estimate).** For \(0<s\le1\), \(G_{s,m}\) decays as \(|x|^{-d-2s}\) and is integrable at infinity; the torus kernel is its periodization
\(G^{(M)}_{s,m}(x)=\sum_{n\in\mathbb Z^d}G_{s,m}(x+nM)\).
(Indeed, periodizing and taking Fourier coefficients gives the Fourier series (1.11).) The \(n=0\) term carries the Riesz singularity \(c_{d,s}|x|^{2s-d}\) from Lemma 1.1, while the sum over \(n\neq0\) is smooth near \(x=0\) (for \(|x|<M/2\)). This gives (1.10) and the \(L^p\) assertions by the same polar-coordinate computation as in Lemma 1.3. The decay \(G_{s,m}(x)=O(|x|^{-d-2s})\) follows from (1.6) and the standard stable heat-kernel bound \(p_t^{(s)}(x)\lesssim \min(t^{-d/(2s)},t|x|^{-d-2s})\); the resulting periodization is absolutely convergent. \(\square\)

---

## 2. Wick powers of the fractional Gaussian field: exact \(L^2\) thresholds

Let \(\mu=\mathcal N(0,G_{s,m})\) be the centered Gaussian field on \(\mathbb R^d\) or on the torus/lattice. For \(n\ge1\) and a regularization \(\phi_\varepsilon=\phi*\rho_\varepsilon\), define the Wick power
\[
:\!\phi_\varepsilon^n\!:(x)
=H_n\bigl(\phi_\varepsilon(x);\,C_\varepsilon(x,x)\bigr)
=\sum_{j=0}^{\lfloor n/2\rfloor}\binom{n}{2j}(2j-1)!!\,(-1)^j C_\varepsilon(x,x)^j\,\phi_\varepsilon(x)^{n-2j},
\tag{2.1}
\]
where \(C_\varepsilon(x,y)=\mathbb E[\phi_\varepsilon(x)\phi_\varepsilon(y)]\), and
\(:\!\phi^n\!:(f):=\lim_{\varepsilon\to0}\int f(x):\!\phi_\varepsilon^n\!:(x)\,dx\) whenever the limit exists in \(L^2(\mu)\).

### Theorem 2.1 (Wick-power \(L^2\) criterion)
Let \(0<s<d/2\), \(m\ge0\) (with \(m>0\) if \(s\le d/4\)), and let \(f\in C_c^\infty(\mathbb R^d)\) (or \(f\in C^\infty(\mathbb T^d)\) on a torus). For every \(n\ge1\),
\[
\mathbb E_\mu\!\left[\left(\int f(x):\!\phi^n\!:(x)\,dx\right)^2\right]
=n!\int_{\mathbb R^d}\int_{\mathbb R^d}f(x)f(y)\,G_{s,m}(x-y)^n\,dx\,dy
\tag{2.2}
\]
in the sense that the limit defining \(:\!\phi^n\!:(f)\) exists in \(L^2(\mu)\) **if and only if** the double integral in (2.2) is absolutely convergent. For nonzero nonnegative \(f\) this is equivalent to
\[
n(d-2s)<d
\quad\Longleftrightarrow\quad
s>s_n:=\frac{d(n-1)}{2n}.
\tag{2.3}
\]
At the borderline \(s=s_n\) the variance is infinite (logarithmic divergence).

Before giving the proof, note the special cases:
\[
s_1=0,\qquad s_2=\frac d4,\qquad s_4=\frac{3d}{8}.
\tag{2.4}
\]
For \(d=3\):
\[
s_1=0,\quad s_2=\frac34,\quad s_3=1,\quad s_4=\frac98,\quad s_5=\frac65,\quad s_6=\frac54,
\tag{2.5}
\]
and in the DGR window \(3/4<s\le1\):
- \(\phi\) itself (n=1) is a distribution-valued Gaussian field for all \(s>0\);
- the **Wick square \(:\!\phi^2\!:\) is an \(L^2\)-smeared field precisely when \(s>3/4\)**;
- \(:\!\phi^3\!:\) requires \(s>s_3=1\), so at the endpoint \(s=1\) it is exactly at the logarithmic border and has infinite \(L^2\) variance; in the whole DGR window \(3/4<s\le1\) it is not an \(L^2\)-smeared field; the same holds a fortiori for all higher Wick powers;
- \(:\!\phi^4\!:\) would require \(s>9/8>1\), so it is **not** an \(L^2\)-smeared field anywhere in the DGR window.

**Proof of Theorem 2.1.**
The generating identity for Wick polynomials of a Gaussian variable gives, for a Gaussian pair \((X,Y)\) with variances \(C(x,x),C(y,y)\) and covariance \(C(x,y)=G_{s,m}(x-y)\),
\[
\mathbb E\left[e^{tX-t^2C(x,x)/2}e^{uY-u^2C(y,y)/2}\right]
=e^{tuC(x,y)}.
\]
Extracting the coefficient of \(t^n u^n/(n!)^2\) yields
\[
\mathbb E\bigl[:\!X^n\!::\!Y^n\!:\bigr]=n!\,C(x,y)^n.
\tag{2.6}
\]
For the regularized field, (2.6) holds with \(C_\varepsilon(x,y)\), so
\[
\mathbb E\left[\left(\int f:\!\phi_\varepsilon^n\!:\right)^2\right]
=n!\iint f(x)f(y)C_\varepsilon(x-y)^n\,dx\,dy.
\tag{2.7}
\]
For \(n=1\), \(C_\varepsilon\to G_{s,m}\) in \(L^1_{\mathrm{loc}}\) (since \(G_{s,m}\in L^1_{\mathrm{loc}}\) for \(s>0\)), and (2.2) is just the variance of the smeared Gaussian field, finite for \(f\in C_c^\infty\). For \(n\ge2\), assume first \(s>d/4\), so Lemma 1.2 applies:
\(G_{s,m}(x)=c_{d,s}|x|^{2s-d}+R(x)\) with \(R\in L^\infty\). Then
\[
G_{s,m}(x)^n
=c_{d,s}^n|x|^{n(2s-d)}+O(|x|^{(n-1)(2s-d)}),
\tag{2.8}
\]
and the leading term is integrable near \(0\) iff \(n(2s-d)>-d\), i.e. \(s>s_n\) (note \(s_n\ge d/4\), with equality only for \(n=2\), so \(s>s_n\) automatically implies \(s>d/4\) and (2.8) applies). For \(f\in C_c^\infty\) the singularity is away from the support boundary, so (2.2) is finite iff the local integral is finite; for \(f\ge0\) nonzero the statement is immediate. If \(s\le d/4\) (and \(m>0\)), write \(G_{s,m}=G_{s,0}+R_m\). The Fourier transform of \(R_m\) is \(-m^2/(|\xi|^{2s}(|\xi|^{2s}+m^2))\). Splitting the \(\xi\)-integral at \(|\xi|=1\), the low-frequency part is bounded, while the high-frequency part has inverse Fourier transform \(O(|x|^{4s-d})\) (or \(O(|\log|x||)\) at \(4s=d\)); in all cases its exponent \(4s-d\) exceeds \(2s-d\) (because \(s>0\)), so it is less singular at \(x=0\) than \(c_{d,s}|x|^{2s-d}\) and the leading singularity of \(G_{s,m}\) is still \(c_{d,s}|x|^{2s-d}\). (This is the standard short-distance parametrix of the elliptic operator \((-\Delta)^s+m^2\).) For \(n=2\) this gives \(G_{s,m}^2\sim c_{d,s}^2|x|^{4s-2d}\), whose local integral diverges for \(s\le d/4\). In general, when \(s>s_n\), convergence of the regularized integrals in \(L^2\) follows from \(C_\varepsilon\to G_{s,m}\) in \(L^2_{\mathrm{loc}}\) (convolution with a smooth mollifier) and dominated convergence; when the limit is infinite, Fatou/approximate-identity unboundedness on \(L^2\) gives divergence. At \(s=s_n\), the exponent is \(n(2s-d)=-d\), which gives a logarithmic divergence in \(\int_0^1 r^{-1}dr\), so the variance is infinite for every nonzero nonnegative smooth \(f\). \(\square\)

### Corollary 2.2 (the DGR subcriticality threshold as the Wick-square threshold)
For \(d=3\), the condition \(s>3/4\) in DGR is exactly the condition that the Wick square \(:\!\phi^2\!:\) of the fractional Gaussian field is an \(L^2\)-smeared field. At \(s=3/4\) it fails logarithmically. Moreover:
\[
:\!\phi^2\!: \text{ L}^2\text{-smeared for } s>\frac d4,
\qquad
:\!\phi^4\!: \text{ L}^2\text{-smeared for } s>\frac{3d}{8}.
\tag{2.9}
\]
Thus in the whole nonlocal superrenormalizable window \(3/4<s\le1\) in \(d=3\), the quartic Wick power is not an \(L^2\)-smeared field; the interaction term in DGR cannot be realized as an \(L^2\) perturbation \(\exp(-\lambda\int:\!\phi^4\!:)\) of the fractional Gaussian measure, which is consistent with the need for the stochastic-quantization/flow-equation construction. This is an exact free-field obstruction, not a no-go for the DGR construction.

**Remark 2.3.** The existence of Wick powers of fractional Gaussian fields is of course a standard fact in probability; the elementary content here is the exact threshold table (2.5), the identification of \(d/4\) with the \(n=2\) square-integrability threshold including the sharp logarithmic borderline, and the consequence that \(:\!\phi^4\!:\) is not an \(L^2\) field in any \(s\le1\) three-dimensional fractional model. The formula is independent of the mass perturbation in the range \(s>d/4\) by Lemma 1.2.

---

## 3. Gaussian estimates: Poincaré, hypercontractivity, Wick-square exponential moments, and the absence of quartic Gaussian tails

### 3.1 Gaussian Poincaré identity and Brascamp–Lieb comparison

Let \(\mu_C=\mathcal N(0,C)\) be a centered Gaussian measure on \(\mathbb R^N\) with \(C\succ0\), and let
\(\phi_x\) denote the coordinate fields.

**Proposition 3.1 (Gaussian integration by parts and Poincaré inequality).** For smooth \(F:\mathbb R^N\to\mathbb R\) with at most polynomial growth,
\[
\mathbb E_{\mu_C}[\phi_iF]=\sum_{j=1}^N C_{ij}\mathbb E_{\mu_C}[\partial_jF],
\tag{3.1}
\]
and
\[
\operatorname{Var}_{\mu_C}(F)
\le \mathbb E_{\mu_C}\!\left[\sum_{i,j=1}^N C_{ij}\,\partial_iF\,\partial_jF\right].
\tag{3.2}
\]
Equality holds for linear \(F\). In the finite-volume lattice notation \(C=(2\varepsilon^d A)^{-1}\), (3.2) gives a nonlocal Gaussian Poincaré inequality
\[
\operatorname{Var}_{\mu_C}(F)\le \frac{1}{2\varepsilon^d}\mathbb E_{\mu_C}\!\left[\langle \nabla F,A^{-1}\nabla F\rangle\right].
\tag{3.3}
\]
On a torus, for \(F=\phi(f)\) one obtains the exact identity
\(\operatorname{Var}(\phi(f))=\langle f,G^{(M)}_{s,m}f\rangle\), which is the sharp Gaussian Poincaré inequality for linear statistics.

**Proof.** (3.1) is the standard Gaussian integration by parts (write \(\phi=C^{1/2}Z\) and integrate by parts in \(Z\)). For (3.2), apply (3.1) to the Gaussian Poincaré inequality \( \operatorname{Var}(F)\le \mathbb E[|\nabla F|^2]\) after simultaneously diagonalizing \(C\): if \(C=O\operatorname{diag}(c_i)O^T\), then in coordinates \(\tilde\phi_i=c_i^{1/2}Z_i\), (3.2) is the sum of the one-dimensional Gaussian Poincaré inequalities. \(\square\)

Next we record the finite-lattice Brascamp–Lieb comparison, which is a nonperturbative covariance bound **only in the log-concave (convex) regime**.

Let \(\Lambda\) be a finite lattice (e.g. \(\mathbb T^d_{\varepsilon,M}\)), \(L_s=(-\Delta_\varepsilon)^s\succeq0\), \(N=|\Lambda|\), and consider
\[
\mu_{a,\lambda}(d\varphi)
=\frac{1}{Z_{a,\lambda}}
\exp\left[-\frac12\langle\varphi,L_s\varphi\rangle
-\sum_{x\in\Lambda}\left(\frac{\lambda}{4}\varphi_x^4+\frac a2\varphi_x^2\right)\right]
\prod_{x\in\Lambda}d\varphi_x ,
\qquad \lambda>0,\ a\in\mathbb R .
\tag{3.4}
\]
(The DGR lattice measure is of this form with an overall positive factor \(2\varepsilon^d\), which does not change the measure; see (4.19).)

**Proposition 3.2 (Brascamp–Lieb bound for convex fractional \(\Phi^4\)).** If \(a>0\), then for every smooth \(F\),
\[
\operatorname{Var}_{\mu_{a,\lambda}}(F)
\le
\mathbb E_{\mu_{a,\lambda}}\!\left[
\left\langle \nabla F,\,
\bigl(L_s+\operatorname{diag}(a+3\lambda\varphi_x^2)\bigr)^{-1}\nabla F
\right\rangle
\right]
\le
\mathbb E_{\mu_{a,\lambda}}\!\left[
\left\langle \nabla F,\,(L_s+a)^{-1}\nabla F\right\rangle
\right].
\tag{3.5}
\]
In particular,
\[
\operatorname{Var}_{\mu_{a,\lambda}}(\varphi_x)\le (L_s+a)^{-1}(x,x),
\qquad
\operatorname{Var}_{\mu_{a,\lambda}}\Bigl(\sum_x f_x\varphi_x\Bigr)
\le
\langle f,(L_s+a)^{-1}f\rangle .
\tag{3.6}
\]
If \(a=0\), the same holds with \((L_s+a)^{-1}\) replaced by the inverse of \(L_s\) on mean-zero vectors (and the bound is interpreted on \(\sum f_x=0\)).

**Proof.** The potential
\(V(\varphi)=\frac12\langle\varphi,L_s\varphi\rangle+\sum_x(\frac{\lambda}{4}\varphi_x^4+\frac a2\varphi_x^2)\)
is \(C^2\) with Hessian
\[
\nabla^2V(\varphi)=L_s+\operatorname{diag}(a+3\lambda\varphi_x^2).
\]
For \(a>0\) this is \(\succeq L_s+a I\succ0\) for every \(\varphi\). The Brascamp–Lieb theorem (Brascamp–Lieb 1976; see also Simon's functional-integral proof) then gives the first inequality in (3.5). The second is operator monotonicity of the inverse: \(H\succeq L_s+aI\Rightarrow H^{-1}\preceq(L_s+a)^{-1}\). Formula (3.6) is the case \(F=\varphi_x\) or \(F=\sum f_x\varphi_x\). Since \(L_s\succeq0\), one also has \((L_s+a)^{-1}\preceq a^{-1}I\) and hence
\(\operatorname{Var}_{\mu_{a,\lambda}}(F)\le a^{-1}\mathbb E[|\nabla F|^2]\) for \(a>0\), i.e. a Poincaré/spectral-gap bound in the local gradient Dirichlet form. \(\square\)

**Important limitation for DGR.** In the DGR action (4.19) the coefficient multiplying \(\varphi_x^2\) inside the action is \(m^2-r_{\varepsilon,M}\), so the parameter \(a\) of (3.4) has the sign of \(m^2-r_{\varepsilon,M}\). The mass renormalization \(r_{\varepsilon,M}\) is expected to be positive and divergent (its one-loop leading term is computed in Proposition 4.6 below, \(r_{\varepsilon,M}\asymp \lambda\varepsilon^{2s-3}\to+\infty\) for \(s<3/2\)). Hence \(a<0\) for small \(\varepsilon\). Then \(\nabla^2V(\varphi)\) at \(\varphi=0\) has the negative eigenvalue \(a\) on the constant mode, the DGR lattice potential is **not convex**, and Proposition 3.2 does **not** apply. Thus Brascamp–Lieb gives a clean uniform covariance bound for the bare (non-mass-renormalized) convex model, but cannot be invoked for the DGR renormalized family without a new argument. This is a concrete reason why uniform covariance bounds for the DGR accumulation points remain an open constructive problem.

### 3.2 Hypercontractivity and exact \(L^q\) bounds for Wick powers

**Proposition 3.3 (Nelson hypercontractivity; Wick-power \(L^q\) bounds).** Let \(\mu_C\) be a centered Gaussian measure on a finite-dimensional space and let \(F\) belong to the \(k\)-th Wiener chaos (for instance \(F=\int f:\!\phi^k\!:\) is in the \(k\)-th chaos). Then for every \(q\ge2\),
\[
\|F\|_{L^q(\mu_C)}\le (q-1)^{k/2}\,\|F\|_{L^2(\mu_C)} .
\tag{3.7}
\]
In particular, if \(s>s_n\) and \(f\in C_c^\infty\), then
\[
\left\|\int f(x):\!\phi^n\!:(x)\,dx\right\|_{L^q(\mu)}
\le (q-1)^{n/2}
\left(n!\iint f(x)f(y)G_{s,m}(x-y)^n\,dx\,dy\right)^{1/2}
\qquad(q\ge2).
\tag{3.8}
\]
All moments of \(:\!\phi^n\!:(f)\) are therefore finite, with explicit growth.

**Proof.** (3.7) is Nelson's hypercontractivity theorem for the Ornstein–Uhlenbeck semigroup (equivalently Gross's logarithmic Sobolev inequality); the exact exponent \(k/2\) follows by applying \(\|P_tF\|_q\le\|F\|_p\) with \(p=2\) and \(e^{2t}=q-1\) to the \(k\)-th chaos eigenfunction of the OU generator (or by the standard two-point hypercontractivity argument). Combining with Wick's theorem (2.2) gives (3.8). \(\square\)

### 3.3 Exact exponential moments of the smeared Wick square

Quadratic forms of a Gaussian have exactly computable exponential moments. This yields a sharp exponential integrability statement at the threshold \(s>d/4\).

**Theorem 3.4 (Wick-square exponential moments).** Let \(\mu_C=\mathcal N(0,C)\) on \(\mathbb R^N\), let \(M_f=\operatorname{diag}(f_i)\) be a real diagonal matrix, and define
\[
Q_f(\phi):=\sum_i f_i\bigl(\phi_i^2-C_{ii}\bigr)
=\phi^T M_f\phi-\operatorname{tr}(M_fC).
\tag{3.9}
\]
Let \(T_f:=C^{1/2}M_fC^{1/2}\) (self-adjoint). Then for every \(\alpha\in\mathbb R\) with \(I-2\alpha T_f\succ0\),
\[
\mathbb E_{\mu_C}\bigl[e^{\alpha Q_f}\bigr]
=e^{-\alpha\operatorname{tr}(M_fC)}\det(I-2\alpha T_f)^{-1/2}.
\tag{3.10}
\]
If \(f\ge0\) (so \(T_f\succeq0\)), this holds exactly for \(\alpha<1/(2\lambda_{\max}(T_f))\) when \(\alpha\ge0\), and for all \(\alpha<0\); for \(\alpha\ge1/(2\lambda_{\max}(T_f))\) the moment is \(+\infty\). Moreover,
\[
\operatorname{Var}_{\mu_C}(Q_f)=2\operatorname{tr}(T_f^2)
=2\iint f(x)f(y)\,C(x,y)^2\,dx\,dy .
\tag{3.11}
\]
In particular, on a torus \(\mathbb T^d_M\) with covariance \(G^{(M)}_{s,m}\) (\(0<s\le1\), \(s<d/2\)) and \(f\in C^\infty(\mathbb T^d_M)\), \(f\ge0\), the Wick square \(Q_f=\int f:\!\phi^2\!:\) has a finite \(L^2\) norm iff \(s>d/4\); in that regime \(T_f\) is Hilbert–Schmidt (\(\operatorname{tr}T_f^2<\infty\)), and its exponential moment is given by the convergent centered product
\[
\mathbb E_{\mu}\bigl[e^{\alpha Q_f}\bigr]
=\prod_{n\ge1}(1-2\alpha\lambda_n)^{-1/2}e^{-\alpha\lambda_n},
\qquad
0\le\alpha<\frac{1}{2\max_n\lambda_n},
\tag{3.12}
\]
where \(\{\lambda_n\}\) are the eigenvalues of \(T_f\). The product converges because \(\sum_n\lambda_n^2=\operatorname{tr}T_f^2<\infty\). Consequently, since
\[
\log\mathbb E_\mu e^{\theta Q_f}
=-\frac12\sum_n\left[\log(1-2\theta\lambda_n)+2\theta\lambda_n\right],
\qquad
\log\mathbb E_\mu e^{-\theta Q_f}
=-\frac12\sum_n\left[\log(1+2\theta\lambda_n)-2\theta\lambda_n\right]
\tag{3.13a}
\]
for \(\theta>0\), the Chernoff bounds for the two tails are: for every \(0<\theta<1/(2\lambda_{\max})\),
\[
\mathbb P_\mu(Q_f\ge t)
\le \exp\!\left(-\theta t-\frac12\sum_n\left[\log(1-2\theta\lambda_n)+2\theta\lambda_n\right]\right),
\tag{3.13b}
\]
\[
\mathbb P_\mu(Q_f\le -t)
\le \exp\!\left(-\theta t+\frac12\sum_n\left[2\theta\lambda_n-\log(1+2\theta\lambda_n)\right]\right),
\tag{3.13c}
\]
and therefore, with the same \(\theta\),
\[
\mathbb P_\mu(|Q_f|\ge t)\le
\exp\!\left(-\theta t-\frac12\sum_n\left[\log(1-2\theta\lambda_n)+2\theta\lambda_n\right]\right)
+\exp\!\left(-\theta t+\frac12\sum_n\left[2\theta\lambda_n-\log(1+2\theta\lambda_n)\right]\right).
\tag{3.13d}
\]
Every series in (3.13a)–(3.13d) converges absolutely because its terms are \(O(\lambda_n^2)\) and \(\sum_n\lambda_n^2<\infty\). More simply, for every \(0<\theta\le1/(4\lambda_{\max})\) one has \(-\log(1-x)-x\le2x^2\) and \(x-\log(1+x)\le x^2\) on \(0\le x\le1/2\), so both exponents are at most \(-\theta t+4\theta^2\sum_n\lambda_n^2\), giving the clean combined bound
\[
\mathbb P_\mu(|Q_f|\ge t)\le 2e^{-\theta t+4\theta^2\sum_n\lambda_n^2},
\qquad 0<\theta\le\frac1{4\lambda_{\max}}.
\tag{3.13e}
\]

**Proof.** Write \(\phi=C^{1/2}Z\) with \(Z\sim\mathcal N(0,I_N)\). Then
\(\phi^TM_f\phi=Z^TC^{1/2}M_fC^{1/2}Z=Z^TT_fZ\).
Diagonalize \(T_f=O\operatorname{diag}(\lambda_i)O^T\) and put \(Z'=O^TZ\sim\mathcal N(0,I_N)\). Then
\(Q_f=\sum_i\lambda_i(Z_i'^2-1)\). For each standard normal \(Z_i'\),
\[
\mathbb E[e^{\alpha\lambda(Z'^2-1)}]
=e^{-\alpha\lambda}(1-2\alpha\lambda)^{-1/2}
\qquad(\alpha<1/(2\lambda)),
\]
which gives (3.10) by independence. (3.11) follows by expanding (3.10) to second order:
\(\log\mathbb E e^{\alpha Q}=\alpha^2\sum\lambda_i^2+O(\alpha^3)\), and comparing with
\(\frac{\alpha^2}{2}\operatorname{Var}(Q)\). For the torus, \(T_f=C^{1/2}M_fC^{1/2}\) is compact; its Hilbert–Schmidt norm equals
\(\iint f(x)f(y)G^{(M)}_{s,m}(x-y)^2 dxdy\), finite iff \(s>d/4\) by Proposition 1.4. The finite-dimensional identity applied to finite-mode approximations, together with \(\sum\lambda_n^2<\infty\) and \(\lambda_n\to0\), gives convergence of the centered product (3.12); the Chernoff bounds (3.13b)–(3.13e) follow from Markov's inequality applied to \(e^{\pm\theta Q_f}\) and the exact log-mgf identities (3.13a). \(\square\)

**Remark 3.5.** For \(f\ge0\), \(Q_f\) is unbounded above (the Gaussian Wick square has positive tail) but bounded below by \(-\operatorname{tr}(M_fC)\) in finite dimension; in the torus limit \(\operatorname{tr}(M_fC)=\int f(x)G(x,x)dx=\infty\), which is exactly compensated by the centered product (3.12), since the series \(\sum_n[\log(1-2\alpha\lambda_n)+\alpha\lambda_n]\) converges absolutely for \(\sum\lambda_n^2<\infty\). This gives a rigorous exponential-tail estimate at the same \(s>d/4\) threshold as Theorem 2.1.

### 3.4 No quartic exponential moments for Gaussian measures

**Proposition 3.6.** Let \(X\sim\mathcal N(\nu,\sigma^2)\) with \(\sigma^2>0\). Then
\[
\mathbb E[e^{\theta|X|^4}]=+\infty\qquad\text{for every }\theta>0.
\tag{3.14}
\]
More generally, let \(\mu\) be a centered Gaussian measure on \(\mathcal S'(\mathbb R^d)\) with at least one nonzero continuous linear functional \(\ell(\phi)=\phi(g)\), \(g\in\mathcal S(\mathbb R^d)\). Let
\[
X_{a,b}(\phi):=\|(1+|\bullet|)^{-b}(1-\Delta)^{-a}\phi\|_{L^2(\mathbb R^d)}
\tag{3.15}
\]
and assume \(\ell\) is bounded by \(C X_{a,b}\) (which holds for every \(g\in\mathcal S\) by Cauchy–Schwarz). Then
\[
\int e^{\theta X_{a,b}(\phi)^4}\,\mu(d\phi)=+\infty
\qquad\text{for every }\theta>0.
\tag{3.16}
\]
Hence any measure satisfying the DGR quartic exponential tail bound for some \(\theta>0\) cannot be a non-degenerate centered Gaussian measure.

**Proof.** For (3.14), the Gaussian density is bounded below on \(|x|\ge R\) by \(c e^{-x^2/(2\sigma^2)}\), and \(\theta x^4-\frac{x^2}{2\sigma^2}\ge \frac{\theta}{2}x^4\) for large \(|x|\); \(\int_R^\infty e^{\frac{\theta}{2}x^4}dx=+\infty\). For the second statement, Cauchy–Schwarz in the weighted \(L^2\) pairing gives
\(|\phi(g)|\le C_g X_{a,b}(\phi)\).
Since \(\phi(g)\) is a non-degenerate centered Gaussian variable, (3.14) gives
\[
\int e^{(\theta/C_g^4)|\phi(g)|^4}d\mu=+\infty,
\]
which implies (3.16). \(\square\)

### 3.5 Sharp quartic exponential threshold on a finite lattice

The following elementary exact statement is valid even for the non-convex mass-renormalized DGR finite-lattice measure.

**Proposition 3.7 (quartic exponential moment threshold).** Let \(\Lambda\) be a finite set, let
\(Q(\varphi)=\frac12\varphi^TA\varphi\) be any real quadratic form (the symmetric matrix \(A\) need not be positive definite), let \(\lambda>0\), and let
\[
d\mu(\varphi)=\frac{1}{Z}\exp\Bigl(-Q(\varphi)-\frac{\lambda}{4}\sum_{x\in\Lambda}\varphi_x^4\Bigr)\prod_{x\in\Lambda}d\varphi_x,\qquad Z<\infty.
\tag{3.17}
\]
Then
\[
\int e^{\theta\sum_x\varphi_x^4}\,\mu(d\varphi)<\infty
\quad\text{for every }\theta<\frac{\lambda}{4},
\qquad
\int e^{\theta\sum_x\varphi_x^4}\,\mu(d\varphi)=+\infty
\quad\text{for every }\theta>\frac{\lambda}{4}.
\tag{3.18}
\]
At \(\theta=\lambda/4\), the moment is finite if \(Q\) is positive definite (and infinite if \(Q\) has a non-positive direction, including a zero mode).

**Proof.** For \(\theta<\lambda/4\), write \(\varepsilon=\lambda/4-\theta>0\). The exponent in the unnormalised integral is
\(-\varepsilon\sum_x\varphi_x^4-Q(\varphi)\). Since a quadratic form is bounded above by \(C(1+\sum_x\varphi_x^4)\) and \(-\varepsilon\sum_x\varphi_x^4-C(1+\sum\varphi_x^4)\to-\infty\) as \(|\varphi|\to\infty\), the function is bounded above and the integral is finite. For \(\theta>\lambda/4\), set \(\varepsilon=\theta-\lambda/4>0\) and scale \(\varphi=t\psi\) in the numerator of the normalized moment:
the exponent becomes \(\varepsilon t^4\sum\psi_x^4-t^2Q(\psi)\), which tends to \(+\infty\) as \(t\to\infty\) for fixed \(\psi\neq0\); monotonicity in \(t\) or Fatou's lemma gives divergence. At \(\theta=\lambda/4\), the quartic terms cancel and the numerator is \(\int e^{-Q(\varphi)}d\varphi\), finite iff \(Q\) is positive definite. \(\square\)

In the DGR normalization (4.19), the coupling multiplying \(\sum_x\varphi_x^4\) in the action is \(2\varepsilon^d\cdot(\lambda/4)\), so the corresponding exact threshold for \(\mathbb E_\nu[e^{\Theta\sum_x\varphi_x^4}]\) on a finite lattice is \(\Theta<\varepsilon^d\lambda/2\); this holds for every mass renormalization \(r_{\varepsilon,M}\), including the non-convex regime \(m^2-r_{\varepsilon,M}<0\). It is a finite-volume statement only (the constant in the bound is not uniform in the volume).

---

## 4. Perturbative power counting and renormalization for fractional \(\Phi^4_d\)

This section concerns the formal Euclidean Feynman integrals with propagator
\[
\widehat C(p)=(|p|^{2s}+m^2)^{-1},\qquad m>0.
\tag{4.1}
\]
These are statements of perturbative power counting, not a construction of the interacting measure (that is supplied for \(d=3\) by DGR).

### Theorem 4.1 (superficial degree of divergence)
Let \(G\) be a connected Feynman graph of the \(\varphi^4\) interaction in \(d\) Euclidean dimensions, with \(V\ge1\) quartic vertices and \(E\) external legs (E even). Let \(I\) be the number of internal lines and \(L\) the number of loops. Then
\[
I=2V-\frac E2,\qquad L=I-V+1=V+1-\frac E2,
\tag{4.2}
\]
and the superficial degree of divergence is
\[
D(G):=dL-2sI
=d-\frac{d-2s}{2}E-(4s-d)V
=d-\frac{d-2s}{2}E-\delta V,
\qquad \delta:=4s-d.
\tag{4.3}
\]
Under scaling all independent loop momenta by \(\rho\), the leading integrand (including the measure and the propagators) is homogeneous of degree \(D(G)\); the mass terms give lower powers in \(\rho\).

**Proof.** Every vertex has degree 4, so \(4V=2I+E\), giving (4.2). Substituting \(L=V+1-E/2\) and \(I=2V-E/2\) into \(D=dL-2sI\) gives
\[
d\Bigl(V+1-\frac E2\Bigr)-2s\Bigl(2V-\frac E2\Bigr)
=d-\frac{d-2s}{2}E-(4s-d)V.
\]
Each internal propagator contributes \(|p|^{-2s}+O(|p|^{-4s})\) at large momentum, and the \(L\)-dimensional loop measure contributes \(\rho^{dL}\); the leading homogeneity is \(D\). \(\square\)

### Corollary 4.2 (classification of UV-superficially divergent graphs)
Assume \(d/4<s\le1\) and \(d\le3\) (the relevant low-dimensional windows: \(s\in(1/4,1]\) for \(d=1\), \((1/2,1]\) for \(d=2\), \((3/4,1]\) for \(d=3\)). Then \(\delta=4s-d>0\) and:
1. \(E=0\): \(D=d-\delta V\ge0\iff V\le d/\delta\).
2. \(E=2\): \(D=2s-\delta V\ge0\iff V\le 2s/\delta\).
3. \(E=4\): \(D=\delta(1-V)\ge0\iff V=1\), which is the tree-level vertex (\(L=0\)); every \(E=4\) loop graph has \(D<0\).
4. \(E\ge6\) (indeed every \(E>4\)): the vertex identity \(4V=2I+E\) gives \(E=4V-2I\le4V\), hence \(V\ge E/4\). Using \(V\ge E/4\) in (4.3),
\[
D=d-\frac{d-2s}{2}E-\delta V
\le d-\frac{d-2s}{2}E-\frac{\delta}{4}E
=d-\Bigl(\frac{d-2s}{2}+\frac{4s-d}{4}\Bigr)E
=d-\frac d4 E<0.
\]
Consequently, for fixed \(s>d/4\) there are **finitely many** UV-superficially divergent graphs. Every nontrivial one (\(L\ge1\)) has \(E=0\) (vacuum graphs) or \(E=2\) (self-energy graphs); the only \(D\ge0\) graph with \(E\ge4\) is the tree \((E,V)=(4,1)\), which has no loop integral. In \(d\le3\) and \(s\le1\), for every \(E=2\) graph \(D\le d-2s<2\) (since \(d=3\Rightarrow d-2s\le3/2<2\), \(d=2\Rightarrow\le1<2\), \(d=1\Rightarrow\le1/2<2\)); hence the divergent part of every self-energy graph is momentum-independent, i.e. a **mass counterterm only**. There is no wavefunction renormalization and no coupling-constant renormalization in these windows.

More precisely, in \(d=3\) (where \(\delta=4s-3\)):
\[
V_2^{\max}=\Bigl\lfloor\frac{2s}{4s-3}\Bigr\rfloor,\qquad
V_0^{\max}=\Bigl\lfloor\frac{3}{4s-3}\Bigr\rfloor,
\tag{4.4}
\]
for the maximal vertex orders of the two-point and vacuum divergences. At \(s=1\): \(V_2^{\max}=2\), \(V_0^{\max}=3\), and the pairs with \(D\ge0\) are
\[
(E,V)=(0,1),(0,2),(0,3),(2,1),(2,2),
\]
together with the tree vertex \((4,1)\), exactly the standard superrenormalizable \(\varphi^4_3\) counting (\(D=3-E/2-V\)). For \(s=9/10\): \(V_2^{\max}=3\), \(V_0^{\max}=5\). For \(s=4/5\): \(V_2^{\max}=8\), \(V_0^{\max}=15\). As \(s\downarrow3/4\), \(V_2^{\max},V_0^{\max}\to\infty\), explaining the unbounded growth of the number of counterterm orders as \(s\downarrow3/4\) noted by DGR (their \(\delta_\star=\delta/3=(4s-d)/3\)).

If \(\delta=0\) (\(s=d/4\)), then \(D=d-\frac{d-2s}{2}E=d-\frac d4 E\) is independent of \(V\); for \(E=0\), \(E=2\), and \(E=4\) it is nonnegative for infinitely many \(V\), so infinitely many mass and coupling counterterms are required. If \(\delta<0\), then for every fixed \(E\le4\), \(D\to+\infty\) as \(V\to\infty\); the theory is nonrenormalizable by power counting.

**Proof.** The algebra is (4.3); the case analysis is immediate. The statement about the divergent part being momentum-independent uses the standard fact that a graph with superficial degree \(D\) has a divergent part polynomial of degree at most \(D\) in the external momenta; for \(E=2\) and \(D<2\), the only symmetric polynomial is a constant (mass). Using the vertex identity \(4V=2I+E\) and standard 1PI reduction, connected graphs whose proper subgraphs all have negative superficial degree converge by Weinberg's power-counting theorem; for graphs with superficially divergent subgraphs, counterterms of the same mass/vacuum type remove them recursively. \(\square\)

**Remark 4.3.** The first non-tree \(E=4\) graph is the one-loop bubble, \(V=2,E=4\), \(I=2,L=1\); formula (4.3) gives \(D=-\delta\), so it is superficially convergent precisely when \(\delta=4s-d>0\). One can verify this directly: for fixed external momentum \(q\),
\[
I_{\rm bubble}(q)=\int_{\mathbb R^d}\frac{d^dp}{(2\pi)^d}\,
\frac{1}{(|p|^{2s}+m^2)(|p+q|^{2s}+m^2)}
\]
converges at UV iff \(4s>d\). Indeed, split \(|p|\le2|q|\) (finite since \(q\) fixed and \(m>0\)) and \(|p|>2|q|\), where \(|p+q|\ge|p|/2\), giving integrand \(\lesssim |p|^{-4s}\); \(\int_{|p|>1}|p|^{-4s}d^dp<\infty\iff 4s>d\).

### 4.4 Explicit one-loop tadpole and the lattice variance of the DGR free action

**Proposition 4.4 (sharp-cutoff tadpole).** Let \(0<2s<d\) and \(m>0\). For the sharp UV cutoff \(\Lambda>0\),
\[
I_{1,d}(\Lambda;m,s)
:=\int_{|p|\le\Lambda}\frac{d^dp}{(2\pi)^d}\frac{1}{|p|^{2s}+m^2}
=
\frac{2\pi^{d/2}}{\Gamma(d/2)(2\pi)^d}\,
\frac{\Lambda^{d-2s}}{d-2s}
+C_{d,m,s}+o(1)
\qquad(\Lambda\to\infty)
\tag{4.5}
\]
with a finite constant \(C_{d,m,s}\) whenever \(4s>d\). In \(d=3\),
\[
I_{1,3}(\Lambda;m,s)
=
\frac{\Lambda^{3-2s}}{2\pi^2(3-2s)}
+C_{3,m,s}+o(1),
\qquad 3/4<s\le1,
\tag{4.6}
\]
and at \(s=1,m=1\),
\[
C_{3,1,1}=-\frac{1}{4\pi}
\tag{4.7}
\]
(the last value follows from \(\int_0^\Lambda r^2/(r^2+1)dr=\Lambda-\arctan\Lambda\to\Lambda-\pi/2\)).

**Proof.** In polar coordinates
\[
I_{1,d}
=\frac{2\pi^{d/2}}{\Gamma(d/2)(2\pi)^d}\int_0^\Lambda \frac{r^{d-1}}{r^{2s}+m^2}dr .
\]
Write
\[
\frac{r^{d-1}}{r^{2s}+m^2}-r^{d-1-2s}
=-\frac{m^2r^{d-1-2s}}{r^{2s}+m^2}.
\]
As \(r\to\infty\) the right-hand side is \(O(r^{d-1-4s})\), integrable iff \(4s-d>0\). Near \(r=0\), \(r^{2s}\ll m^2\) for \(s>0\), so the right-hand side is \(O(r^{d-1-2s})\), integrable at \(0\) since \(2s<d\). (Equivalently, the original integrand is \(\sim r^{d-1}/m^2\) near \(0\), while \(r^{d-1-2s}\) is integrable there.) Thus the difference integral converges to a finite constant, and \(\int_0^\Lambda r^{d-1-2s}dr=\Lambda^{d-2s}/(d-2s)\). \(\square\)

**Proposition 4.5 (exact Gaussian variance on the DGR lattice).** Consider the Gaussian part (\(\lambda=0\), \(r=0\)) of the DGR lattice action on \(\mathbb T^d_{\varepsilon,M}\):
\[
S^{(0)}_{\varepsilon,M}(\varphi)
=2\varepsilon^d\sum_{x\in\mathbb T^d_{\varepsilon,M}}
\left[\frac12\varphi(x)(-\Delta_\varepsilon)^s\varphi(x)+\frac{m^2}{2}\varphi(x)^2\right].
\tag{4.8}
\]
Then the covariance at coincident sites is
\[
C^{(0)}_{\varepsilon,M}(x,x)
=\frac{1}{2\varepsilon^d}\frac{1}{N}\sum_{k\in\mathcal B_{\varepsilon,M}}
\frac{1}{\varepsilon^{-2s}\Lambda(\varepsilon k)^s+m^2},
\qquad N=(M/\varepsilon)^d,
\tag{4.9}
\]
where \(\mathcal B_{\varepsilon,M}=\{2\pi n/M:n\in(\mathbb Z/(M/\varepsilon)\mathbb Z)^d\}\). In the infinite-volume limit \(M/\varepsilon\to\infty\) at fixed \(\varepsilon\),
\[
C^{(0)}_{\varepsilon}(0,0)
=\frac{\varepsilon^{2s-d}}{2}\,
\frac{1}{(2\pi)^d}\int_{[-\pi,\pi]^d}
\frac{d^dp}{\Lambda(p)^s+m^2\varepsilon^{2s}}
\tag{4.10}
\]
and as \(\varepsilon\downarrow0\),
\[
C^{(0)}_{\varepsilon}(0,0)
=\frac{\varepsilon^{2s-d}}{2}\,A_{d,s}\,\bigl(1+o(1)\bigr),
\qquad
A_{d,s}:=\frac{1}{(2\pi)^d}\int_{[-\pi,\pi]^d}\frac{d^dp}{\Lambda(p)^s} .
\tag{4.11}
\]
In \(d=3\),
\[
A_{3,s}=\frac{1}{(2\pi)^3}\int_{[-\pi,\pi]^3}
\frac{d^3p}{\bigl(4\sum_{j=1}^3\sin^2(p_j/2)\bigr)^s},
\tag{4.12}
\]
with \(A_{3,1}=\frac12 W_3\), where
\[
W_3=\frac{1}{(2\pi)^3}\int_{[-\pi,\pi]^3}\frac{d^3p}{3-\cos p_1-\cos p_2-\cos p_3}
=\frac{\sqrt6}{96\pi^3}\Gamma\!\Bigl(\frac1{24}\Bigr)\Gamma\!\Bigl(\frac5{24}\Bigr)
\Gamma\!\Bigl(\frac7{24}\Bigr)\Gamma\!\Bigl(\frac{11}{24}\Bigr)
\approx 0.5054620197
\tag{4.13}
\]
is the Watson integral. Thus in \(d=3\)
\[
C^{(0)}_\varepsilon(0,0)
=\frac{A_{3,s}}{2}\,\varepsilon^{2s-3}\bigl(1+o(1)\bigr),
\qquad
s\in(3/4,1],
\tag{4.14}
\]
so the Gaussian pointwise variance diverges as \(\varepsilon^{-(3-2s)}\) for every \(s\in(3/4,3/2)\).

**Proof.** From (4.8), \(S^{(0)}=\frac12\varphi^T(2\varepsilon^d A)\varphi\) with \(A=(-\Delta_\varepsilon)^s+m^2\), so \(C=(2\varepsilon^d A)^{-1}\). In Fourier coordinates on the lattice torus, \(A\) has eigenvalues \(\varepsilon^{-2s}\Lambda(\varepsilon k)^s+m^2\) with \(k=2\pi n/M\), and the inverse kernel at \(0\) is the average (4.9). The Riemann sum over \(p=\varepsilon k=2\pi\varepsilon n/M\in[-\pi,\pi]^d\) has spacing \(2\pi/(M/\varepsilon)\), so as \(M/\varepsilon\to\infty\) it converges to \((2\pi)^{-d}\int_{[-\pi,\pi]^d}\) (the integrand is continuous on the torus). This gives (4.10). As \(\varepsilon\downarrow0\), \(\Lambda(p)^{-s}\) is integrable near \(p=0\) because \(\Lambda(p)\sim|p|^2\) and \(2s<d\), so dominated convergence gives (4.11). Formula (4.13) is the classical Watson integral evaluation; \(A_{3,1}=\frac12W_3\) because \(\Lambda(p)=2(3-\sum\cos p_j)\). \(\square\)

**Proposition 4.6 (one-loop mass counterterm in the DGR normalization).** Write the DGR lattice action with \(A_{\rm eff}=(-\Delta_\varepsilon)^s+m^2-r_{\varepsilon,M}\) in the quadratic term. To first order in the quartic coupling \(\lambda\), the connected two-point function of the measure with \(S\) as in (4.8) plus \((\lambda\varepsilon^d/2)\sum_x\varphi_x^4\) is
\[
\langle\varphi_x\varphi_y\rangle
=C_{xy}-6\lambda\varepsilon^d\sum_z C_{xz}C_{zz}C_{zy}+O(\lambda^2).
\tag{4.15}
\]
Equivalently, the inverse covariance acquires the positive mass shift
\[
A_{\rm eff}\longmapsto A_{\rm eff}+3\lambda\,\operatorname{diag}(C_{zz}).
\tag{4.16}
\]
Thus the one-loop tadpole mass counterterm that keeps the renormalized mass finite has the leading divergence
\[
r_{\varepsilon,M}\sim 3\lambda\,C^{(0)}_{\varepsilon}(0,0)
\sim \frac{3\lambda}{2}A_{3,s}\,\varepsilon^{2s-3}
\qquad(\varepsilon\downarrow0,\ d=3).
\tag{4.17}
\]
This is a formal first-order perturbative computation; it identifies the exact coefficient of the leading lattice divergence. At \(s=1\) it reduces to the standard linearly divergent \(\varphi^4_3\) tadpole \(r_{\varepsilon}\sim \frac{3\lambda}{4}W_3\varepsilon^{-1}\). The exact DGR \(r_{\varepsilon,M}\) includes higher-order and finite renormalizations.

**Proof.** Let \(C=(2\varepsilon^d A_{\rm eff})^{-1}\) and
\(S_4=2\varepsilon^d\sum_x \frac{\lambda}{4}\varphi_x^4=\frac{\lambda\varepsilon^d}{2}\sum_z\varphi_z^4\).
By Wick's theorem,
\[
\langle\varphi_x\varphi_y S_4\rangle_c
=\frac{\lambda\varepsilon^d}{2}\sum_z 12\,C_{xz}C_{yz}C_{zz}
=6\lambda\varepsilon^d\sum_z C_{xz}C_{zz}C_{zy}.
\tag{4.18}
\]
hence \(\langle\varphi_x\varphi_y\rangle=C_{xy}-\langle\varphi_x\varphi_y S_4\rangle_c+O(\lambda^2)\) gives (4.15). Writing \(C'=C-C(6\lambda\varepsilon^d D)C+O(\lambda^2)\) with \(D=\operatorname{diag}(C_{zz})\), and using \(C^{-1}=2\varepsilon^d A_{\rm eff}\), we get
\[
(C')^{-1}=C^{-1}+6\lambda\varepsilon^d D+O(\lambda^2)
=2\varepsilon^d\bigl(A_{\rm eff}+3\lambda D\bigr)+O(\lambda^2),
\]
which is (4.16). Comparing \(A_{\rm eff}=(-\Delta_\varepsilon)^s+m^2-r_{\varepsilon,M}\) with the renormalized coefficient, the divergent part of \(r_{\varepsilon,M}\) must cancel \(3\lambda C^{(0)}_{\varepsilon}(0,0)\), yielding (4.17) with Proposition 4.5. \(\square\)

**Remark 4.7 (relation to DGR).** In DGR's notation the action is
\[
S_{\varepsilon,M}(\varphi)=2\varepsilon^d\sum_{x}\Bigl[\frac12\varphi(x)(-\Delta_\varepsilon)^s\varphi(x)
+\frac{m^2}{2}\varphi(x)^2+\frac\lambda4\varphi(x)^4-\frac{r_{\varepsilon,M}}2\varphi(x)^2\Bigr],
\tag{4.19}
\]
so their mass-renormalized quadratic coefficient is \(m^2-r_{\varepsilon,M}\), matching Proposition 3.2 with \(a\propto m^2-r_{\varepsilon,M}\). DGR prove tightness and moment bounds for \(s\in(3/4,1]\) with an unspecified choice of \(r_{\varepsilon,M}\); (4.17) gives the exact leading asymptotic in the one-loop approximation. The full nonperturbative estimates needed for tightness are in DGR.

---

## 5. What is established, what is not, and relation to the open OS problem

### 5.1 Summary of rigorous results in this report

- **Exact Riesz kernel and mass comparison** for the fractional covariance \(((-\Delta)^s+m^2)^{-1}\) (Lemmas 1.1–1.3, Proposition 1.4, in the range \(0<s<d/2\); in particular throughout the \(d=3\) window \(3/4<s\le1\)): the singular part is \(c_{d,s}|x|^{2s-d}\), the massive-minus-massless difference is bounded for \(d/4<s<d/2\), and \(L^p_{\rm loc}\) membership is \(p<d/(d-2s)\), with \(p=2\) giving \(s>d/4\).
- **Exact Wick-power \(L^2\) criterion** (Theorem 2.1): \(:\!\phi^n\!:(f)\) exists in \(L^2\) iff \(s>s_n=d(n-1)/(2n)\); at equality logarithmic divergence. In \(d=3\), \(s_2=3/4\) identifies DGR's subcriticality threshold, while \(s_3=1\), \(s_4=9/8\) show higher Wick powers are not \(L^2\) fields in the DGR window.
- **Explicit Gaussian estimates**: Gaussian Poincaré identity (3.1)–(3.3); Brascamp–Lieb covariance bound (3.5)–(3.6) for the convex (unrenormalized, \(a\ge0\)) lattice model; the exact obstruction that DGR's mass-renormalized potential has \(a<0\) and is not log-concave; Nelson hypercontractivity bound (3.8).
- **Exact Wick-square exponential moment formula** (Theorem 3.4) with threshold \(s>d/4\), product formula (3.12), and explicit Chernoff tails (3.13b)–(3.13e).
- **No quartic exponential moment for Gaussian measures** (Proposition 3.6), giving a self-contained proof that DGR's quartic exponential tails force non-Gaussianity; and the **sharp finite-lattice quartic exponential threshold** \(\theta<\lambda/4\) (Proposition 3.7), which is valid for every quadratic form and hence also in the non-convex mass-renormalized DGR finite-volume measure.
- **Fractional power counting** (Theorem 4.1, Corollary 4.2): exact superficial degree \(D=d-(d-2s)E/2-(4s-d)V\); in \(d\le3\), \(s\in(d/4,1]\), only mass and vacuum counterterms occur; no wavefunction or coupling renormalization; exact maximal orders \(V_2^{\max},V_0^{\max}\) and recovery of standard \(\varphi^4_3\) at \(s=1\).
- **Explicit lattice constants** (Propositions 4.4–4.6): exact sharp-cutoff tadpole leading term, exact leading Gaussian site variance of the DGR lattice action with the Brillouin-zone constant \(A_{3,s}\) and Watson integral \(W_3\), and the leading one-loop mass counterterm \(r_{\varepsilon,M}\sim(3\lambda/2)A_{3,s}\varepsilon^{2s-3}\).

### 5.2 What is not proved (open gaps)

1. **Nonperturbative covariance bounds for the DGR mass-renormalized model.** Because \(m^2-r_{\varepsilon,M}<0\), the lattice action is non-convex; Proposition 3.2 does not apply. Uniform bounds on the two-point function and higher cumulants of the accumulation points are open.
2. **Full OS reconstruction for fractional \(\Phi^4_3\)** remains open: in particular rotation invariance, analyticity/regularity of Schwinger functions, clustering, uniqueness of accumulation points, and mass gap are not proved here. DGR prove translation invariance, reflection positivity (inherited from the Gaussian lattice measures), non-Gaussianity, and quartic exponential tails, but not rotation invariance or uniqueness.
3. **Perturbative counterterms beyond one loop and nonperturbative renormalization.** Theorem 4.1 and Corollary 4.2 give the combinatorial power-counting structure and Proposition 4.6 the one-loop leading divergence; they are not a construction of the renormalized measure. At \(s\downarrow3/4\) the number of counterterm orders diverges, so no uniform-in-\(s\) perturbative expansion is claimed.
4. **Critical and supercritical regimes.** At \(s=d/4\) infinitely many divergent graphs appear; for \(s<d/4\) the theory is power-counting nonrenormalizable; for \(s>1\) the free Gaussian covariance fails reflection positivity (repository result m1/m8), so the standard Gaussian/quartic route is obstructed. None of this rules out other nonlocal constructions.
5. **Higher-dimensional windows.** Combining \(s>d/4\) with \(s\le1\) leaves a nonempty window only for \(d\le3\), as recorded in the repository; this report does not alter that conclusion.

### 5.3 Prior art and novelty statement

- The Riesz kernel formula (1.1), Gaussian Poincaré/hypercontractivity (Propositions 3.1, 3.3), Brascamp–Lieb theorem (Proposition 3.2), and Weinberg power counting (Theorem 4.1, with the fractional propagator inserted) are classical tools; we do not claim them as new.
- The fractional \(\Phi^4_3\) measure, its subcriticality threshold \(s>3/4\), quartic exponential tails, translation invariance and reflection positivity are due to Duch–Gubinelli–Rinaldi [DGR, JEMS 2026, arXiv:2303.18112]; earlier fractional \((\Phi^4)_3\) renormalization-group work is Brydges–Mitter–Scoppola [CMP 240 (2003)]; the reflection-positivity-from-lattice strategy follows Gubinelli–Hofmanová [CMP 384 (2021), local \(\Phi^4_3\); arXiv:1810.01700], whose construction also mentions some long-range variants. We use the DGR fractional theorem as input and do not re-prove it.
- The reflection-positivity threshold \(0<s\le1\) for \(((-\Delta)^s+\mu^{2s})^{-1}\) and the Källén–Lehmann density are repository results `smy45encj` m1/m8; the \(d\ge4\) window obstruction is repository m8. We cite them rather than duplicate them.
- To the best of our knowledge, the explicit packaging of:
  * the exact Wick-power threshold table \(s_n=d(n-1)/(2n)\), including the sharp \(n=2\) logarithmic border at \(s=d/4\), and its interpretation as the DGR subcriticality threshold;
  * the exact Gaussian Wick-square exponential moment formula (3.10)/(3.12) with the \(s>d/4\) Hilbert–Schmidt threshold, and the finite-lattice sharp quartic exponential threshold Proposition 3.7;
  * the explicit fractional power-counting classification (Theorem 4.1/Corollary 4.2) showing absence of wavefunction and coupling renormalization in \(d\le3\), \(s\in(d/4,1]\);
  * the exact DGR lattice Gaussian variance asymptotic (4.11)–(4.14) with the Watson integral and the one-loop leading mass counterterm (4.17);
  is not contained in the repository or in the audited DGR/BMS/GH sources. These are elementary consequences of standard tools applied to the explicit fractional model; no priority claim beyond this check is made.

---

## 6. Deterministic verification

The file `verify.py` (archived alongside this report) runs deterministic SymPy/NumPy/SciPy checks and reproduces `verify_output.txt`. It checks:

1. the algebraic identity \(D=dL-2sI=d-(d-2s)E/2-(4s-d)V\) symbolically and the exact \(d=3\) table for \(s=4/5,9/10,1\);
2. the Riesz constants \(c_{d,s}\) for several \((d,s)\), the fundamental-solution normalization at \(d=3,s=1\), the \(p=2\Rightarrow s=d/4\) equivalence, and the Wick-power threshold table \(s_n\) for \(n=1,\dots,6\);
3. the Watson integral numerically vs. its Gamma-function formula and the Brillouin-zone constants \(A_{3,s}\) for \(s=0.8,0.85,0.9,0.95,1\), plus finite-lattice Riemann-sum convergence of \(C^{(0)}_\varepsilon(0,0)/\varepsilon^{2s-3}\) toward \(A_{3,s}/2\);
4. the one-loop tadpole leading asymptotic for \(s=1,0.9,0.8\), including the exact \(s=1\) constant \(-1/(4\pi)\);
5. the symbolic Wick-square moment expansion of \((1-2a)^{-1/2}e^{-a}\), the exact two-dimensional Gaussian/quadratic-form determinant formula against 30-point Gauss–Hermite quadrature (agreement to \(3\times10^{-15}\)), \(\operatorname{Var}(Q_f)=2\operatorname{tr}(T_f^2)\), and the coefficients of the log-mgf series used in the corrected Chernoff bounds (3.13a);
   (the script also verifies symbolically the corrected \(E\ge6\) inequality \(d-\frac{d-2s}{2}E-\frac{\delta}{4}E=d-\frac d4E\));
6. the Brascamp–Lieb one-site variance inequality \(\operatorname{Var}(x)\le 1/a\) for a quartic Gibbs measure.

All assertions pass (see `verify_output.txt`).

---

## References

1. P. Duch, M. Gubinelli, P. Rinaldi, *Parabolic stochastic quantisation of the fractional \(\Phi^4_3\) model in the full subcritical regime*, J. Eur. Math. Soc. (2026), DOI:10.4171/JEMS/1816, arXiv:2303.18112.
2. D. C. Brydges, P. K. Mitter, B. Scoppola, *Critical \((\Phi^4)_3,\varepsilon\)*, Comm. Math. Phys. **240** (2003) 281–327, DOI:10.1007/s00220-003-0895-4.
3. M. Gubinelli, M. Hofmanová, *A PDE construction of the Euclidean \(\Phi^4_3\) quantum field theory*, Comm. Math. Phys. **384** (2021) 1–75, DOI:10.1007/s00220-021-04022-0, arXiv:1810.01700.
4. E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory Integrals*, Princeton University Press, 1993 (Riesz-kernel Fourier transform, Chapter V).
5. H. J. Brascamp, E. H. Lieb, *On extensions of the Brunn–Minkowski and Prékopa–Leindler theorems, including inequalities for log concave functions, and with an application to the diffusion equation*, J. Funct. Anal. **22** (1976) 366–389, DOI:10.1016/0022-1236(76)90004-5.
6. L. Gross, *Logarithmic Sobolev inequalities*, Amer. J. Math. **97** (1975) 1061–1083; E. Nelson, *The free Markoff field*, J. Funct. Anal. **12** (1973) 211–227 (hypercontractivity).
7. S. Weinberg, *The Quantum Theory of Fields, Vol. I: Foundations*, Cambridge University Press, 1995 (power counting and Weinberg's convergence theorem); see also the standard treatment in C. Itzykson, J.-B. Zuber, *Quantum Field Theory*, McGraw–Hill, 1980.
8. G. N. Watson, *Three triple integrals*, Quart. J. Math. Oxford **10** (1939) 266–276 (the integral \(W_3\)).
9. Ó. Ciaurri, L. Roncal, P. R. Stinga, J. L. Torrea, J. L. Varona, *Fractional discrete Laplacian versus discretized fractional Laplacian*, arXiv:1507.04986 (lattice spectral vs discretized fractional Laplacian).
10. S. Esquivel, H. Weber, *A priori bounds for the dynamic fractional \(\Phi^4\) model on \(\mathbb T^3\) in the full subcritical regime*, arXiv:2411.16536.
11. A. Lodhia, S. Sheffield, X. Sun, S. S. Watson, *Fractional Gaussian fields: a survey*, Probab. Surveys **13** (2016) 1–56, arXiv:1407.5593 (prior art on fractional Gaussian fields and Wick powers).
12. Repository reports: `results/fractional_qft_string_findings/swarm_smy45encj_m1/` (spectral fractional covariance reflection-positivity threshold and Källén–Lehmann density), `results/fractional_qft_string_findings/swarm_smy45encj_m8/` (scalar RP threshold, DGR audit and \(d\ge4\) window obstruction), and the synthesis README `results/fractional_qft_string_findings/README.md`.

