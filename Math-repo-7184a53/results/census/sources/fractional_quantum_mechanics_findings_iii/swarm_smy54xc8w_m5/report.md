# Higher-dimensional sharp exterior decay of the free fractional Klein--Gordon cosine kernel

**Member:** m5, swarm `smy54xc8w` (direction `d6`).
**Status:** one self-contained analytic theorem for the massive radial problem in every dimension \(d\ge 2\), with explicit leading constant and a deterministic numerical verification (`verify.py`, saved output in `verify_output.txt`).

No literature-priority claim is made. Classical, archived and new inputs are separated in `sources.md`.

---

## 0. Main theorem

Let \(d\ge2\). Consider the free fractional Klein--Gordon cosine propagator in \(\mathbb R^d\),

\[
c^{-2}\partial_t^2\psi+\kappa_*^{\,2-\alpha}(-\Delta)^{\alpha/2}\psi+\mu^2\psi=0,
\qquad 0<\alpha\le2,
\]

whose Fourier multiplier is

\[
\omega_\alpha(p)=c\sqrt{\kappa_*^{\,2-\alpha}|p|^\alpha+\mu^2}.
\]

Its distributional cosine kernel is

\[
K_{\alpha,t}^{(d)}(x)
 :=\frac{1}{(2\pi)^d}\int_{\mathbb R^d}
 e^{ip\cdot x}\cos\!\bigl(t\,\omega_\alpha(p)\bigr)\,dp,
 \tag{0.1}
\]

understood as an oscillatory/Abel-regularized integral.

Put

\[
\eta:=\frac{\mu}{\kappa_*}>0,\qquad
\sigma:=\frac{v}{c}>0,\qquad
\tau:=tc\kappa_*>0,
\]

and define the radial group-speed symbol and its supremum by

\[
\beta_\alpha(r):=\frac{\alpha}{2}\frac{r^{\alpha-1}}{\sqrt{r^\alpha+\eta^2}},
\qquad
B_\alpha(\eta):=\sup_{r>0}\beta_\alpha(r).
\tag{0.2}
\]

For \(1<\alpha<2\), \(B_\alpha(\eta)<\infty\). The subluminal exterior regime is
\(\sigma>B_\alpha(\eta)\); in the physical subluminal parameter domain \(B_\alpha(\eta)\le1\),
every ray \(x=t v n\) with \(|v|>c\) satisfies it strictly.

### Theorem 0.1 (sharp exterior asymptotics in dimensions \(d\ge2\))

Assume \(d\ge2\), \(1<\alpha<2\), \(\eta>0\), and
\(\sigma>B_\alpha(\eta)\). Let \(n\in S^{d-1}\) be arbitrary. Define

\[
F_{\alpha,\eta,\sigma}^{(d)}(\tau;n)
 :=\frac{1}{(2\pi)^d}\int_{\mathbb R^d}
 e^{i\tau\sigma\,n\cdot q}
 \cos\!\Bigl(\tau\sqrt{|q|^\alpha+\eta^2}\Bigr)\,dq ,
\tag{0.3}
\]

so that, by \(p=\kappa_*q\),

\[
K_{\alpha,t}^{(d)}(t v n)=\kappa_*^{\,d}\,
F_{\alpha,\eta,\sigma}^{(d)}
 \!\left(\tau;\frac{v}{|v|}\right).
\tag{0.4}
\]

Then the leading coefficient

\[
A_d(\alpha,\eta,\sigma)
 :=
 -\,\frac{2^{\alpha-1}\pi^{-d/2}\Gamma\!\bigl((d+\alpha)/2\bigr)}
 {\Gamma(-\alpha/2)\,\eta\,\sigma^{d+\alpha}}
 =
 \frac{\alpha\,2^{\alpha-2}\pi^{-d/2}\Gamma\!\bigl((d+\alpha)/2\bigr)}
 {\Gamma(1-\alpha/2)\,\eta\,\sigma^{d+\alpha}}
 >0
\tag{0.5}
\]

is independent of \(n\), and there exists a finite constant
\(C=C(d,\alpha,\eta,\sigma)>0\) such that, for all \(\tau\ge1\),

\[
F_{\alpha,\eta,\sigma}^{(d)}(\tau;n)
 =
 A_d(\alpha,\eta,\sigma)\,
 \frac{\sin(\eta\tau)}{\tau^{\,d+\alpha-1}}
 +R_d(\tau;n),
 \qquad
 |R_d(\tau;n)|\le \frac{C}{\tau^{\,d+2\alpha-2}} .
\tag{0.6}
\]

In particular the exterior tail is precisely algebraic of order
\(\tau^{-(d+\alpha-1)}\), oscillates at the mass frequency \(\eta\tau=\mu ct\), and has no angular dependence in its leading term.

### Corollary 0.2 (sharp limsup/liminf)

Under the hypotheses of Theorem 0.1,

\[
\limsup_{\tau\to\infty}
 \tau^{\,d+\alpha-1}\bigl|F_{\alpha,\eta,\sigma}^{(d)}(\tau;n)\bigr|
 =A_d(\alpha,\eta,\sigma)>0,
\qquad
\liminf_{\tau\to\infty}
 \tau^{\,d+\alpha-1}\bigl|F_{\alpha,\eta,\sigma}^{(d)}(\tau;n)\bigr|
 =0. \tag{0.7}
\]

### Corollary 0.3 (physical variables)

Restoring \(\tau=tc\kappa_*\), \(\eta=\mu/\kappa_*\), \(\sigma=v/c\), one has for
\(x=t v n\), \(v>c\) in the subluminal regime,

\[
K_{\alpha,t}^{(d)}(t v n)
 =
 \kappa_*^{\,d}A_d\!\left(\alpha,\frac{\mu}{\kappa_*},\frac v c\right)
 (tc\kappa_*)^{-\,(d+\alpha-1)}\sin(\mu c t)
 +O\!\left(t^{-(d+2\alpha-2)}\right).
\tag{0.8}
\]

The exponent in (0.6) equals the archived \(d=1\) remainder exponent
\(2\alpha-1\) when \(d=1\); formula (0.5) likewise reduces to the archived
coefficient (see Section 4). The present theorem gives the genuinely
higher-dimensional result \(d\ge2\).

---

## 1. Scaling and the oscillatory phase

For \(q=\kappa_*^{-1}p\) and \(x=t v n\), we have

\[
x\cdot p=t v\kappa_*\,n\cdot q=tc\kappa_*\,\sigma\,n\cdot q
 =\tau\sigma\,n\cdot q,
\]

and

\[
t\omega_\alpha(\kappa_*q)
 =tc\kappa_*\sqrt{|q|^\alpha+\eta^2}
 =\tau\,\omega_\eta(|q|),\qquad
 \omega_\eta(r):=\sqrt{r^\alpha+\eta^2}.
\]

Since \(dq=\kappa_*^{-d}dp\), (0.1) yields (0.3)--(0.4).

Put

\[
h(r):=\omega_\eta(r)-\eta
 =\sqrt{r^\alpha+\eta^2}-\eta.
\tag{1.1}
\]

For \(r\downarrow0\),

\[
h(r)=a r^\alpha+b r^{2\alpha}+O(r^{3\alpha}),
\qquad
a:=\frac{1}{2\eta}>0,\quad
b:=-\frac{1}{8\eta^3}.
\tag{1.2}
\]

Also \(h\in C^\infty((0,\infty))\), and

\[
h'(r)=\frac{\alpha}{2}\frac{r^{\alpha-1}}{\sqrt{r^\alpha+\eta^2}}
 =\beta_\alpha(r)\in[0,B_\alpha(\eta)].
\tag{1.3}
\]

Since \(h(0)=0\),

\[
F_{\alpha,\eta,\sigma}^{(d)}(\tau;n)
 =\Re\left\{
 \frac{e^{i\tau\eta}}{(2\pi)^d}
 \int_{\mathbb R^d}e^{i\tau\Phi(q)}\,dq
 \right\},
\qquad
\Phi(q):=\sigma\,n\cdot q+h(|q|).
\tag{1.4}
\]

The phase satisfies

\[
\bigl|\nabla\Phi(q)\bigr|
 =\bigl|\sigma n+h'(r)q/r\bigr|
 \ge \sigma-h'(r)\ge \sigma-B_\alpha(\eta)=:\delta>0
\qquad(q\ne0).
\tag{1.5}
\]

Thus \(\Phi\) has no real critical point anywhere outside the origin; the only singularity of \(\Phi\) is the conormal radial term \(|q|^\alpha\) at \(q=0\).

---

## 2. Analytic lemmas

### Lemma 2.1 (non-stationary exterior)

Let \(1<\alpha<2\), \(h(r)=\sqrt{r^\alpha+\eta^2}-\eta\), and let
\(\chi\in C_c^\infty(\mathbb R^d)\) be radial and equal to \(1\) near \(0\).
Assume \(\sigma>B_\alpha(\eta)\). Then for every integer \(N\ge1\),

\[
\int_{\mathbb R^d}(1-\chi(q))e^{i\tau(\sigma n\cdot q+h(|q|))}\,dq
 =O_N(\tau^{-N}),\qquad \tau\to\infty,
\tag{2.1}
\]

where the integral is defined by Abel or distributional regularization.

#### Proof

On every compact annulus separated from \(0\), \(\Phi\in C^\infty\) and
\(|\nabla\Phi|\ge\delta>0\) by (1.5). Repeated integration by parts with the
operator

\[
L:=\frac{1}{i\tau}\,
 \frac{\nabla\Phi}{|\nabla\Phi|^2}\cdot\nabla
\tag{2.2}
\]

gives \(O(\tau^{-N})\) with constants uniform on compact sets. At infinity,
\(h'(r)=\beta_\alpha(r)=O(r^{\alpha/2-1})=o(1)\) and all derivatives
\(h^{(j)}(r)=O(r^{\alpha/2-j})\) decay; a dyadic decomposition of the
exterior followed by the same integration by parts gives bounds decaying
faster than any power of \(\tau\) after taking the Abel limit
\(e^{-\varepsilon|q|^2}\), \(\varepsilon\downarrow0\). Equivalently, in
tempered-distribution language \(e^{i\tau h(|q|)}\in\mathcal O_M\) has
wave-front frequencies \(\tau\nabla h\) of norm \(\le \tau B_\alpha(\eta)<\tau\sigma\), so its Fourier transform at \(-\tau\sigma n\) is rapidly decreasing. \(\square\)

### Lemma 2.2 (homogeneous Fourier transform)

For \(\lambda>0\) with \(\lambda\notin2\mathbb N_0\), the distribution
\(|q|^\lambda\) on \(\mathbb R^d\) has Fourier transform

\[
\int_{\mathbb R^d}|q|^\lambda e^{i\xi\cdot q}\,dq
 =C_{d,\lambda}\,|\xi|^{-d-\lambda},
\qquad
C_{d,\lambda}:=
 2^{d+\lambda}\pi^{d/2}
 \frac{\Gamma\!\bigl((d+\lambda)/2\bigr)}
 {\Gamma(-\lambda/2)}.
\tag{2.3}
\]

Consequently, if \(\chi\in C_c^\infty(\mathbb R^d)\) equals \(1\) near \(0\), then
for every \(N\ge1\),

\[
\int_{\mathbb R^d}\chi(q)|q|^\lambda e^{i\xi\cdot q}\,dq
 =C_{d,\lambda}|\xi|^{-d-\lambda}+O_N(|\xi|^{-N}),
 \qquad |\xi|\to\infty.
\tag{2.4}
\]

#### Proof

Start in the strip \(-d<\Re\lambda<0\), where \(|q|^\lambda\) is locally
integrable at the origin. Using

\[
|q|^\lambda
 =\frac{1}{\Gamma(-\lambda/2)}
 \int_0^\infty t^{-\lambda/2-1}e^{-t|q|^2}\,dt
\tag{2.5}
\]

and the Fourier transform of a Gaussian,
\(\int_{\mathbb R^d}e^{-t|q|^2}e^{i\xi\cdot q}dq
 =(\pi/t)^{d/2}e^{-|\xi|^2/(4t)}\), we obtain

\[
\int_{\mathbb R^d}|q|^\lambda e^{i\xi\cdot q}\,dq
 =\frac{\pi^{d/2}}{\Gamma(-\lambda/2)}
 \int_0^\infty t^{-\frac{d+\lambda}{2}-1}
 e^{-|\xi|^2/(4t)}\,dt .
\]

The substitution \(u=|\xi|^2/(4t)\) turns the last integral into
\[
\frac{\pi^{d/2}}{\Gamma(-\lambda/2)}
 \,2^{d+\lambda}\Gamma\!\left(\frac{d+\lambda}{2}\right)
 |\xi|^{-d-\lambda},
\]
which is precisely (2.3). Both sides are meromorphic in \(\lambda\); analytic
continuation extends (2.3) to all \(\lambda\notin2\mathbb N_0\).

For (2.4), write
\(\chi(q)|q|^\lambda=|q|^\lambda-(1-\chi(q))|q|^\lambda\).
The second summand vanishes near \(0\), is smooth on \(\mathbb R^d\), and
all its derivatives of sufficiently high order are integrable at infinity;
distributional integration by parts (after the same analytic
regularization) gives \(O_N(|\xi|^{-N})\) for every \(N\). This yields
(2.4). \(\square\)

For \(1<\alpha<2\), we have \(-\alpha/2\in(-1,-1/2)\), hence
\(\Gamma(-\alpha/2)<0\), while all other Gamma factors in (2.3) are
positive. Therefore

\[
C_{d,\alpha}<0.
\tag{2.6}
\]

### Lemma 2.3 (radial conormal expansion to the required order)

Let \(d\ge1\), \(1<\alpha<2\), \(h(r)=\sqrt{r^\alpha+\eta^2}-\eta\), and let
\(\chi\in C_c^\infty(\mathbb R^d)\) be radial and equal to \(1\) in a
neighborhood of \(0\). For every unit vector \(n\), as \(\tau\to\infty\),

\[
\int_{\mathbb R^d}\chi(q)e^{i\tau(\sigma n\cdot q+h(|q|))}\,dq
 =
 i\tau a\,C_{d,\alpha}(\tau\sigma)^{-d-\alpha}
 +O\!\left(\tau^{-(d+2\alpha-2)}\right),
\tag{2.7}
\]

where \(a=1/(2\eta)\).

#### Proof

This is the standard radial conormal (localized Fourier) expansion; we
record the expansion and the scaling that gives (2.7). Near the only
singular point \(q=0\),

\[
e^{i\tau h(r)}
 =1+i\tau a r^\alpha
 +i\tau\bigl(h(r)-a r^\alpha\bigr)
 -\frac{\tau^2}{2}\bigl(a r^\alpha+\cdots\bigr)^2+\cdots .
\tag{2.8}
\]

Every summand on the right is a finite linear combination of radial
homogeneous functions \(\chi(q)|q|^\mu\) with coefficients polynomial in
\(\tau\). By Lemma 2.2 and (2.4), the Fourier transform of
\(\chi(q)|q|^\mu\) at frequency \(\xi=\tau\sigma n\) behaves as
\(C_{d,\mu}(\tau\sigma)^{-d-\mu}\) plus a rapidly decreasing remainder
(unless \(\mu\) is an even integer, in which case the contribution is
rapidly decreasing). In the scaled variable \(q=y/\tau\), the remainder
after retaining the terms displayed in (2.8) is \(O((\tau|q|^\alpha+\tau^2|q|^{2\alpha}))\);
the conormal blow-up estimate (obtained by subtracting the displayed
homogeneous terms and repeated integration by parts on the complement of
\(|q|<\rho/\tau\), followed by letting \(\rho\uparrow\infty\)) gives

\[
\int_{\mathbb R^d}\chi(q)
 \left[e^{i\tau h(|q|)}
 -1-i\tau a|q|^\alpha\right]
 e^{i\tau\sigma n\cdot q}\,dq
 =O\!\left(\tau^{-(d+2\alpha-2)}\right).
\tag{2.9}
\]

Let us check the exponents. The term \(i\tau(h-a r^\alpha)\) is
\(O(\tau r^{2\alpha})\) near \(0\), and its homogeneous Fourier transform
is \(O(\tau\cdot\tau^{-d-2\alpha})=\tau^{-(d+2\alpha-1)}\). The quadratic
term is \(O(\tau^2 r^{2\alpha})\) and gives
\(O(\tau^2\cdot\tau^{-d-2\alpha})
 =\tau^{-(d+2\alpha-2)}\). Every higher term has homogeneity \(n\alpha\)
with coefficient \(\tau^n\), hence contributes
\(O(\tau^{-(d+n(\alpha-1))})\); for \(n\ge3\),
\(n(\alpha-1)\ge2(\alpha-1)+(\alpha-1)\), so these terms are strictly
smaller than the stated remainder since \(\alpha>1\). The constant term
\(1\) has smooth compactly supported Fourier transform \(O_N(\tau^{-N})\).

Finally, Lemma 2.2 gives

\[
\int_{\mathbb R^d}\chi(q)|q|^\alpha e^{i\tau\sigma n\cdot q}\,dq
 =C_{d,\alpha}(\tau\sigma)^{-d-\alpha}+O_N(\tau^{-N}).
\]

Multiplying by \(i\tau a\) yields the first term in (2.7), and the error is
absorbed into (2.9). \(\square\)

---

## 3. Proof of Theorem 0.1

Insert (1.4), split the integral with the radial cutoff \(\chi\) of Lemma
2.3:

\[
F_{\alpha,\eta,\sigma}^{(d)}(\tau;n)
 =\Re\left\{\frac{e^{i\tau\eta}}{(2\pi)^d}
 \bigl(I_\chi(\tau)+I_{\mathrm{ext}}(\tau)\bigr)\right\},
\]

where

\[
I_\chi(\tau)
 :=\int_{\mathbb R^d}\chi(q)e^{i\tau(\sigma n\cdot q+h(|q|))}\,dq,
\]

and \(I_{\mathrm{ext}}\) is the complement. Lemma 2.1 gives
\(I_{\mathrm{ext}}(\tau)=O_N(\tau^{-N})\) for every \(N\), so it may be
absorbed into the remainder. Lemma 2.3 gives

\[
I_\chi(\tau)
 =i\tau a\,C_{d,\alpha}\sigma^{-d-\alpha}\tau^{-d-\alpha}
 +O(\tau^{-(d+2\alpha-2)})
 =i a\,C_{d,\alpha}\sigma^{-d-\alpha}
 \tau^{-(d+\alpha-1)}
 +O(\tau^{-(d+2\alpha-2)}).
\]

Multiplying by \(e^{i\tau\eta}/(2\pi)^d\) and taking real parts, and using
\(\Re(i e^{i\eta\tau})=-\sin(\eta\tau)\), we get

\[
F_{\alpha,\eta,\sigma}^{(d)}(\tau;n)
 =
 -\,\frac{a\,C_{d,\alpha}}{(2\pi)^d}\,
 \sigma^{-d-\alpha}\sin(\eta\tau)\,
 \tau^{-(d+\alpha-1)}
 +O(\tau^{-(d+2\alpha-2)}).
\tag{3.1}
\]

Since \(a=1/(2\eta)\) and \(C_{d,\alpha}\) is given in (2.3), the coefficient
in (3.1) is

\[
-\frac{1}{(2\pi)^d}\frac{1}{2\eta}
 \cdot 2^{d+\alpha}\pi^{d/2}
 \frac{\Gamma((d+\alpha)/2)}{\Gamma(-\alpha/2)}
 \sigma^{-d-\alpha}
 =
 -\frac{2^{\alpha-1}\pi^{-d/2}\Gamma((d+\alpha)/2)}
 {\Gamma(-\alpha/2)\eta\sigma^{d+\alpha}}
 =A_d.
\]

This proves (0.6) and defines \(A_d\). By (2.6), \(A_d>0\). The equivalent
positive-Gamma expression in (0.5) follows from
\(\Gamma(1-\alpha/2)=(-\alpha/2)\Gamma(-\alpha/2)\).

Because \(A_d\) and the leading exponent do not depend on the unit vector
\(n\), the result is rotationally symmetric at leading order. The phase
estimate (1.5) also explains why: the singularity at \(q=0\) is radial,
and all real stationary points are absent in the exterior regime.

### Sharpness

Let \(\eta>0\). Take

\[
\tau_k=\frac{(4k+1)\pi}{2\eta},
\qquad
\tau_k'=\frac{k\pi}{\eta}.
\]

Then \(\sin(\eta\tau_k)=1\), while \(\sin(\eta\tau_k')=0\), and
\(\tau_k,\tau_k'\to\infty\). From (0.6),

\[
\tau_k^{d+\alpha-1}F^{(d)}(\tau_k;n)
 =A_d+O\!\left(\tau_k^{1-\alpha}\right)\longrightarrow A_d,
\]

while

\[
\tau_k'^{\,d+\alpha-1}F^{(d)}(\tau_k';n)
 =O\!\left(\tau_k'^{\,1-\alpha}\right)\longrightarrow0.
\]

Hence (0.7) holds. This also proves that no faster power law is possible:
the sequence \(\tau_k\) attains the coefficient \(A_d>0\), whereas along
\(\tau_k'\) the leading oscillation vanishes and only the smaller remainder
survives. \(\square\)

---

## 4. Parameter domain, consistency with the archived \(d=1\) result, and scope

### 4.1 Subluminal domain

Formula (1.3) shows that the maximal group speed in scaled units is
\(B_\alpha(\eta)=\sup_{r>0}\beta_\alpha(r)\). Thus \(\sigma>B_\alpha(\eta)\)
is precisely the statement \(\sup_{p}|\nabla_p\omega_\alpha(p)|<v\), i.e.
the exterior ray \(x=t v n\) lies strictly outside all real stationary
wavefronts. When the physical parameters satisfy \(B_\alpha(\eta)\le1\)
(the subluminal regime of Part IV; for \(1<\alpha<2\) this is
\(\eta\ge\eta_c(\alpha)\)), every exterior ray with \(v>c\) has
\(\sigma=v/c>1\ge B_\alpha(\eta)\), so the theorem applies.

For \(0<\alpha<1\), \(\beta_\alpha(r)\to\infty\) as \(r\downarrow0\), so no
subluminal regime exists even in higher dimensions. For \(\alpha=2\) the
propagation is finite (the cosine multiplier is entire of exponential type
\(ct\)); for \(\alpha=1\) the leading singular degree equals the linear
degree and requires a separate resummed analysis, not treated here.
These boundary endpoints are outside the scope of the theorem.

### 4.2 The \(d=1\) consistency check

The formula (0.5) holds for \(d=1\) as well, though the \(d=1\) result is
already archived. Indeed, using the duplication and reflection formulas,

\[
-2^{\alpha-1}\pi^{-1/2}
 \frac{\Gamma((1+\alpha)/2)}{\Gamma(-\alpha/2)}
 =
 \frac{\Gamma(\alpha+1)\sin(\pi\alpha/2)}{2\pi}.
\tag{4.1}
\]

Let us verify (4.1): by reflection,
\(-1/\Gamma(-\alpha/2)=\alpha/(2\Gamma(1-\alpha/2))
=\alpha\Gamma(\alpha/2)\sin(\pi\alpha/2)/(2\pi)\), and by duplication
\(\Gamma(\alpha/2)\Gamma((1+\alpha)/2)
 =2^{1-\alpha}\sqrt\pi\,\Gamma(\alpha)\). Substitution gives
\[
2^{\alpha-1}\pi^{-1/2}\cdot
 \frac{\alpha}{2\pi}\Gamma(\alpha/2)\Gamma\!\left(\frac{1+\alpha}{2}\right)
 \sin\frac{\pi\alpha}{2}
 =\frac{\alpha}{2\pi}\Gamma(\alpha)\sin\frac{\pi\alpha}{2}
 =\frac{\Gamma(\alpha+1)\sin(\pi\alpha/2)}{2\pi}.
\]
Hence (0.5) is exactly the archived coefficient
\(A(\alpha,\eta,\sigma)\) from the \(d=1\) theorem, and the remainder
exponent \(d+2\alpha-2=2\alpha-1\) likewise agrees. What is new here is the
dimension-dependent exterior power \(d+\alpha-1\), the absence of
directional dependence in higher dimensions, and the general-\(d\) proof.

---

## 5. Deterministic numerical verification

The script `verify.py` uses only fixed deterministic grids and high-accuracy
quadrature. It checks:

1. the equality of the two expressions in (0.5), positivity of \(A_d\),
   negativity of \(C_{d,\alpha}\), and the \(d=1\) identity (4.1);
2. the subluminal/non-stationary inequalities \(\sigma>B_\alpha(\eta)\);
3. direct numerical evaluation of \(F^{(d)}_{\alpha,\eta,\sigma}\) in
   dimensions \(d=2,3,4\) against the asymptotic formula (0.6), using the
   exact radial reduction
   \[
   F^{(d)}_{\alpha,\eta,\sigma}(\tau)
   =(2\pi)^{-d/2}(\tau\sigma)^{1-d/2}
   \int_0^\infty r^{d/2}J_{d/2-1}(\tau\sigma r)
   \cos\!\bigl(\tau\sqrt{r^\alpha+\eta^2}\bigr)\,dr,
   \tag{5.1}
   \]
   with a smooth Gaussian Abel window; composite Gauss--Legendre
   quadrature and large truncation are used, and stability in the window
   width is checked;
4. the sharpness sequences \(\tau_k=(4k+1)\pi/(2\eta)\) and
   \(\tau_k'=k\pi/\eta\), verifying (0.7).

The numerical values corroborate the analytic remainder order
\(O(\tau^{-(d+2\alpha-2)})\); they are not used as a substitute for the
proofs. The saved output ends with `ALL CHECKS PASSED`.

---

## 6. Scope and limitations

This report settles the sharp exterior algebraic decay of the free massive
radial fractional Klein--Gordon cosine kernel for \(1<\alpha<2\) and
\(d\ge2\) in the subluminal regime. It does not treat the endpoint
\(\alpha=1\), the finite-propagation endpoint \(\alpha=2\), nonlinearities,
potentials, the sine propagator separately, or the \(\alpha<1\) case (where
the subluminal regime is empty). No broad conjecture and no
literature-priority claim are made.
