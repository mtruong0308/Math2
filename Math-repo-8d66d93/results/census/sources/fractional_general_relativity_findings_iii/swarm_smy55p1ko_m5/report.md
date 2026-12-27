# Higher-dimensional fractional thin-lens screens: point-source order barrier, exact scaling, and a universal \(s=2\) magnification endpoint

**Member:** `m5`  
**Swarm:** `smy55p1ko`  
**Direction:** `d3` (target P4, higher-dimensional Euclidean screens)  
**Status:** one narrow, self-contained theorem with proofs, explicit constants, and deterministic verification. No priority claim is made.

---

## 0. Result in one paragraph

We extend the static fractional thin-lens model from a 2D lens plane to a Euclidean \(d\)-dimensional screen, \(d\ge 2\). For the Fourier fractional Laplacian of order \(s>0\), a positive point source has a locally integrable, decaying potential with the required finite limit at infinity **if and only if \(0<s<d\)**; at \(s=d\) the potential is logarithmic, and for \(s>d\) no such tempered ordinary solution exists. For \(0<s<d\), the point-lens deflection is exactly

\[
\alpha_s(r)=K_{d,s}m\,r^{-(d+1-s)},\qquad
K_{d,s}:=\frac{2^{\,2-s}\,\Gamma\!\left(1+\frac{d-s}{2}\right)}
{\pi^{d/2}\Gamma\!\left(\frac s2\right)}>0,
\tag{0.1}
\]

there is one Einstein hypersphere of radius
\(\theta_E=(K_{d,s}m)^{1/(d+2-s)}\) and exactly two images for every nonzero source offset. The image magnification formula is exact in every dimension. Its far-source expansion has first positive-image coefficient

\[
p-(d-1)=(d+1-s)-(d-1)=2-s,
\tag{0.2}
\]

which is independent of the screen dimension \(d\). Consequently, for every \(d\ge 2\) and every admissible order, a fractional point lens is a sufficiently-far-source demagnifier precisely on the interval \(1\le s<2\). For \(d\ge3\), this is genuinely distinct from the point-kernel existence barrier \(s=d\): orders \(2<s<d\) **exist** and **amplify** far sources again, while \(s=2\) is the universal endpoint at which the first far-source magnification defect vanishes. Near the Einstein hypersphere, the total unsigned magnification diverges as \(2(1+p)^{-1}u^{-(d-1)}\). Thus the \(d=2\) theorem of the archived report is the special case where the kernel barrier and the far-source endpoint coincide at \(s=2\).

---

## 1. Reduced model, conventions, and provenance

### 1.1 Classical and archived inputs

We keep the reduced static thin-lens model of the archived report `smy3iinmw/m1` and Part III of the findings volume, replacing only the two-dimensional transverse plane by \(\mathbb R^d\). Thus the lens equation, deflection, Jacobian, and unsigned magnification are defined by

\[
\boldsymbol{\beta}=\boldsymbol{\theta}-\boldsymbol{\alpha}(\boldsymbol{\theta}),\qquad
\boldsymbol{\alpha}=\nabla_{\boldsymbol{\theta}}\psi,\qquad
J=I-\operatorname{Hess}_{\boldsymbol{\theta}}\psi,\qquad
\mu_+=|\det J|^{-1}\ \text{on the principal image},
\tag{1.1}
\]

and, for a point source, the source distribution is \(\kappa=m\delta_0\).

The local GR Poisson operator corresponds to fractional order \(s=2\) in every dimension:
\[
(-\Delta)^{2/2}=-\Delta.
\tag{1.2}
\]
For \(\mathbb R^d\) we replace the Poisson equation by
\[
\boxed{\ L_s\psi_s:=-(-\Delta)^{s/2}\psi_s=2\kappa\ }
\tag{1.3}
\]
in \(\mathcal S'(\mathbb R^d)\), where \(0<s<\infty\), with Fourier convention
\[
\widehat u(\xi)=\int_{\mathbb R^d}e^{-i\xi\cdot x}u(x)\,dx,
\qquad
\widehat{(-\Delta)^{s/2}u}(\xi)=|\xi|^s\widehat u(\xi).
\tag{1.4}
\]
This is a reduced Euclidean screen model. It is not proposed as a covariant metric theory, and no metric completion is constructed.

For \(d=2\), the formulas below reduce to the archived results. The new cases are \(d\ge3\), including the interior order \(s=2\) and the range \(2<s<d\). No archived or accepted result is re-proved as new.

### 1.2 Scale normalization

As in the archived 2D model, for non-integer \(s\) the multiplier has homogeneity \(x^{-s}\), so coordinates are measured in a fixed reference angular unit. All constants below are expressed in those coordinates. The point-source mass parameter \(m>0\) is defined by \(\kappa=m\delta_0\) in that unit. At \(s=2\) this can be matched to the usual \(d\)-dimensional Newtonian normalization; for \(s\ne2\) the coupling depends on the reference unit. This is intrinsic to the reduced fractional model and does not affect any sign threshold proved here.

---

## 2. Riesz kernel and the sharp point-source order barrier

### Lemma 1 (Riesz fundamental kernel in dimension \(d\))

Let \(d\ge2\) and \(0<s<d\). Define
\[
c_{d,s}:=\frac{\Gamma\!\left(\frac{d-s}{2}\right)}
{2^s\pi^{d/2}\Gamma\!\left(\frac s2\right)}>0.
\tag{2.1}
\]
Then, in \(\mathcal S'(\mathbb R^d)\),
\[
(-\Delta)^{s/2}\!\left(c_{d,s}|x|^{s-d}\right)=\delta_0.
\tag{2.2}
\]
Hence the Green function of \(L_s=-(-\Delta)^{s/2}\) is
\[
G_{d,s}(x)=-c_{d,s}|x|^{s-d}<0.
\tag{2.3}
\]
Equivalently, the solution of \(L_s\psi=m\delta_0\) is
\[
\psi_{d,s}(x)=-m\,c_{d,s}|x|^{s-d}.
\tag{2.4}
\]

#### Proof

For \(0<\alpha<d\), the Euclidean Riesz Fourier pair is
\[
\widehat{|x|^{-\alpha}}(\xi)
=2^{d-\alpha}\pi^{d/2}
\frac{\Gamma\!\left(\frac{d-\alpha}{2}\right)}
{\Gamma\!\left(\frac{\alpha}{2}\right)}
|\xi|^{\alpha-d}.
\tag{2.5}
\]
Set \(\alpha=d-s\in(0,d)\). The Fourier transform of
\(\Gamma((d-s)/2)|x|^{s-d}\) is
\(2^s\pi^{d/2}\Gamma(s/2)|\xi|^{-s}\). Multiplying by
\((2^s\pi^{d/2}\Gamma(s/2))^{-1}\) yields \(|\xi|^{-s}\). Multiplication by \(|\xi|^s\) gives \(1\), the Fourier transform of \(\delta_0\), proving (2.2). Positivity follows because all gamma arguments are positive for \(0<s<d\). The kernel is locally integrable at \(0\) since \(s-d>-d\), and tends to \(0\) at infinity since \(s-d<0\). ∎

### Lemma 2 (Deflection coefficient and logarithmic endpoint)

For \(0<s<d\), define
\[
K_{d,s}:=2(d-s)c_{d,s}
=\frac{2^{\,2-s}\,\Gamma\!\left(1+\frac{d-s}{2}\right)}
{\pi^{d/2}\Gamma\!\left(\frac s2\right)}>0.
\tag{2.6}
\]
Then
\[
\nabla_x\!\left(-2c_{d,s}|x|^{s-d}\right)
=K_{d,s}|x|^{-(d+1-s)}\frac{x}{|x|}.
\tag{2.7}
\]
At \(s=d\), put
\[
C_d:=\frac{2^{\,1-d}}{\pi^{d/2}\Gamma\!\left(\frac d2\right)},\qquad
K_{d,d}:=2C_d
=\frac{2^{\,2-d}}{\pi^{d/2}\Gamma\!\left(\frac d2\right)}.
\tag{2.8}
\]
Then
\[
L_d\!\left(C_d\log|x|\right)=\delta_0,\qquad
\nabla_x\!\left(2C_d\log|x|\right)=K_{d,d}\frac{x}{|x|^2}.
\tag{2.9}
\]
Moreover,
\[
\lim_{s\to d^-}K_{d,s}=K_{d,d}.
\tag{2.10}
\]
At \(s=2\) and \(d\ge3\),
\[
c_{d,2}=\frac{1}{(d-2)|S^{d-1}|},\qquad
K_{d,2}=2(d-2)c_{d,2}=\frac{2}{|S^{d-1}|},
\tag{2.11}
\]
where \(|S^{d-1}|=2\pi^{d/2}/\Gamma(d/2)\); this is the standard Newtonian kernel.

#### Proof

Differentiating (2.4) directly gives (2.7) and the identity for \(K_{d,s}\) uses the gamma recurrence
\(2(d-s)\Gamma((d-s)/2)=4\Gamma(1+(d-s)/2)\).

For the limit at \(s\to d^-\), put \(\varepsilon=d-s>0\). Then
\[
\Gamma\!\left(\frac{\varepsilon}{2}\right)
=\frac{2}{\varepsilon}-\gamma+O(\varepsilon),
\qquad
|x|^{-\varepsilon}=1-\varepsilon\log|x|+O(\varepsilon^2).
\tag{2.12}
\]
Consequently
\[
c_{d,d-\varepsilon}|x|^{-\varepsilon}
=\frac{C_d}{\varepsilon}-C_d\log|x|+O(1),
\tag{2.13}
\]
where \(C_d\) is given in (2.8). Dropping the divergent additive constant (annihilated by \(L_s\) for every \(s>0\)) gives the logarithmic potential \(C_d\log|x|\), which proves (2.9) by continuity of the analytic family of Fourier multipliers. Formula (2.10) follows immediately from (2.12)–(2.13). Formula (2.11) is direct substitution in (2.1) using \(\Gamma(1)=1\) and \(|S^{d-1}|=2\pi^{d/2}/\Gamma(d/2)\). ∎

### Theorem 3 (Sharp point-source barrier in dimension \(d\))

Let \(d\ge2\), \(m>0\), and consider a point source \(\kappa=m\delta_0\) in (1.3).

1. **Subcritical range \(0<s<d\).** There is a unique locally integrable potential
   \[
   \psi_s(x)=-2m\,c_{d,s}|x|^{s-d}
   \tag{2.14}
   \]
   that tends to a finite limit as \(|x|\to\infty\), normalized to \(0\). Its radial deflection magnitude is
   \[
   \alpha_s(r):=|\nabla\psi_s(r)|
   =K_{d,s}\,m\,r^{-(d+1-s)},\qquad r>0.
   \tag{2.15}
   \]
2. **Critical integer order \(s=d\).** The unique potential with decaying gradient modulo an additive constant is logarithmic:
   \[
   \psi_d(x)=2m\,C_d\log|x|+\text{const},\qquad
   \alpha_d(r)=K_{d,d}\,m\,r^{-1}.
   \tag{2.16}
   \]
   It has no finite limit as \(|x|\to\infty\), but its deflection decays.
3. **Supercritical range \(s>d\).** No tempered locally integrable ordinary function \(\psi\) with
   \(\psi(x)\to L\in\mathbb R\) as \(|x|\to\infty\) can satisfy
   \(L_s\psi=2m\delta_0\) in \(\mathcal S'(\mathbb R^d)\).
4. In particular, the sharp order restriction for a decaying point-source potential with finite exterior limit is
   \[
   \boxed{\ 0<s<d\ }
   \tag{2.17}
   \]
   with \(s=d\) the logarithmic boundary case.

#### Proof

For \(0<s<d\), existence follows immediately from Lemma 1. By (2.2), \((-\Delta)^{s/2}(c_{d,s}|x|^{s-d})=\delta_0\); hence \(L_s(c_{d,s}|x|^{s-d})=-\delta_0\). Therefore \(L_s(-2m c_{d,s}|x|^{s-d})=2m\delta_0=2\kappa\), proving (2.14). Since \(s-d\in(-d,0)\), it is locally integrable and tends to zero at infinity.

For uniqueness, take Fourier transforms in \(L_s\psi=2m\delta_0\):
\[
-|\xi|^s\widehat\psi(\xi)=2m.
\tag{2.18}
\]
For \(0<s<d\), \(|\xi|^{-s}\) is locally integrable at \(\xi=0\), so
\[
\widehat\psi(\xi)=-2m|\xi|^{-s}+\widehat P(\xi),
\tag{2.19}
\]
where the difference is supported at \(\{\xi=0\}\). Every distribution supported at the origin is a finite linear combination of derivatives of \(\delta_0\), hence its inverse Fourier transform is a polynomial \(P(x)\). By Lemma 1,
\[
\psi(x)=-2m\,c_{d,s}|x|^{s-d}+P(x).
\tag{2.20}
\]
Since the first term tends to \(0\) at infinity, a finite limit of \(\psi\) forces \(P\) to be constant. Normalizing the limit to zero gives \(P=0\), proving uniqueness.

At \(s=d\), (2.13) gives the logarithmic potential modulo a constant. Any other bounded-at-infinity-gradient solution differs by a polynomial; decaying gradient forces the polynomial to be constant, hence (2.16).

For \(s>d\), suppose such a bounded-limit solution exists. Subtract the limit; constants satisfy \(L_s 1=0\), so we may assume \(\psi(x)\to0\), hence \(\psi\in\mathcal S'(\mathbb R^d)\). Equation (2.18) implies that on \(\mathbb R^d\setminus\{0\}\), \(\widehat\psi(\xi)=-2m|\xi|^{-s}\). Choose a rotationally invariant homogeneous distribution extension \(F_s\) of \(|\xi|^{-s}\) across the origin. Any two extensions differ by a distribution supported at the origin. Therefore
\[
\psi(x)=-2m\,F_s^\vee(x)+P(x)
\tag{2.21}
\]
for some polynomial \(P\). Away from \(x=0\), the inverse Fourier transform \(F_s^\vee\) of the homogeneous distribution of degree \(-s\) has degree \(s-d\):
\[
F_s^\vee(x)=A_{d,s}|x|^{s-d}\quad (s-d\notin2\mathbb Z_{\ge0}),
\tag{2.22}
\]
with \(A_{d,s}\ne0\), while at the even-integer resonances \(s-d=2k\ge0\) it has the nonzero logarithmic form
\[
F_s^\vee(x)=B_{d,k}|x|^{2k}\log|x|+\text{(lower homogeneous terms)},
\qquad B_{d,k}\ne0.
\tag{2.23}
\]
These are the standard homogeneous-distribution/Fourier facts for \(|x|^\alpha\) obtained by analytic continuation of (2.5). If \(s-d\ge0\) is not an even nonnegative integer, then \(r\mapsto r^{s-d}\) is not a polynomial in \(r\), and no polynomial \(P\) can cancel its growth at infinity. If \(s-d=2k\) is even, the logarithmic factor in \(r^{2k}\log r\) cannot be cancelled by any polynomial either. Thus \(-2mF_s^\vee+P\) cannot tend to a finite limit, a contradiction. This proves (3). ∎

At \(d=2\), part (1) becomes \(0<s<2\), part (2) is the archived logarithmic GR endpoint at \(s=2\), and part (3) is the archived \(s>2\) obstruction. Thus (2.17) generalizes that result to every screen dimension.

---

## 3. Exact fractional point lens in dimension \(d\)

We now restrict to the admissible range \(0<s<d\), together with the logarithmic endpoint \(s=d\), for which the deflection decays. Put
\[
p:=d+1-s,\qquad q:=p+1=d+2-s.
\tag{3.1}
\]
For \(0<s<d\), we have \(1<p<d+1\) and \(2<q<d+2\). At \(s=d\), \(p=1\), \(q=2\).

### Proposition 4 (Point lens, Einstein hypersphere, and exact image equations)

Assume \(0<s\le d\), with the logarithmic prescription at \(s=d\), and let \(\kappa=m\delta_0\), \(m>0\). Then the radial deflection is
\[
\alpha_s(r)=K_{d,s}m\,r^{-p},\qquad r>0,
\tag{3.2}
\]
where \(K_{d,s}>0\) is continuous up to \(s=d\). Under the lens equation
\(\boldsymbol{\beta}=\boldsymbol{\theta}-\boldsymbol{\alpha}\),
the tangential critical hypersphere and Einstein hypersphere have radius
\[
\boxed{\ \theta_E=(K_{d,s}m)^{1/q}=(K_{d,s}m)^{1/(d+2-s)}.\ }
\tag{3.3}
\]
For every source offset \(\beta=|\boldsymbol{\beta}|>0\), define \(u:=\beta/\theta_E>0\). There are exactly two images, lying on the line through the source and lens:

1. a same-side image at radius \(\boldsymbol{\theta}_+=y_+\theta_E\,\hat\beta\), where \(y_+(u)>1\) is the unique root of
   \[
   y-y^{-p}=u;
   \tag{3.4}
   \]
2. an opposite-side image at radius \(\boldsymbol{\theta}_-=-x_-\theta_E\,\hat\beta\), where \(x_-(u)\in(0,1)\) is the unique root of
   \[
   x^{-p}-x=u.
   \tag{3.5}
   \]

At \(\beta=0\), the whole hypersphere \(|\boldsymbol{\theta}|=\theta_E\) is the Einstein hypersphere.

#### Proof

By (2.7) and (2.9), in both the subcritical and endpoint cases,
\[
\alpha_s(r)=K_{d,s}m\,r^{-p},\qquad
p=d+1-s,\quad p=1\text{ at }s=d.
\tag{3.6}
\]
The vector lens equation is
\[
\boldsymbol{\beta}
=\boldsymbol{\theta}\left(1-\frac{\alpha_s(r)}{r}\right),
\qquad r=|\boldsymbol{\theta}|.
\tag{3.7}
\]
Since the scalar factor is real, every solution with \(\beta>0\) is parallel or antiparallel to \(\boldsymbol{\beta}\). Define \(\theta_E\) by (3.3), so \(K_{d,s}m=\theta_E^{p+1}=\theta_E^q\). For a same-side solution \(\boldsymbol{\theta}=y\theta_E\hat\beta\), \(y>0\), (3.7) gives
\[
u=y\left(1-y^{-q}\right)=y-y^{1-q}=y-y^{-p}.
\tag{3.8}
\]
Because \(p>1>0\), the function \(f(y)=y-y^{-p}\) satisfies
\[
f'(y)=1+p\,y^{-p-1}>0,\quad
f(1)=0,\quad
\lim_{y\downarrow0}f(y)=-\infty,\quad
\lim_{y\to\infty}f(y)=\infty.
\tag{3.9}
\]
Hence \(f(y)=u>0\) has one root \(y_+>1\). For an opposite-side solution \(\boldsymbol{\theta}=-x\theta_E\hat\beta\), \(x>0\), (3.7) gives
\[
u=-x\left(1-x^{-q}\right)=x^{-p}-x.
\tag{3.10}
\]
On \(x\in(0,1)\), \(g(x)=x^{-p}-x\) satisfies \(g(1)=0\), \(g(x)\to+\infty\) as \(x\downarrow0\), and \(g'(x)=-p x^{-p-1}-1<0\), so \(g(x)=u\) has a unique root \(x_-\in(0,1)\). There are no other directions. At \(\beta=0\), (3.7) requires either \(\boldsymbol{\theta}=0\) or \(r^{-q}=\theta_E^{-q}\), i.e. \(r=\theta_E\), giving the rotational hypersphere. ∎

---

## 4. Exact magnifications and near-caustic scaling

### Proposition 5 (Jacobian and exact magnifications)

Under Proposition 4, put
\[
A:=y_+^{-q}\in(0,1),\qquad B:=x_-^{-q}>1.
\tag{4.1}
\]
The radial and tangential eigenvalues of the Jacobian \(J=I-\operatorname{Hess}\psi\) are
\[
\lambda_r(y)=1+p\,y^{-q},\qquad
\lambda_t(y)=1-y^{-q}
\tag{4.2}
\]
with \(\lambda_t\) of multiplicity \(d-1\). Consequently the unsigned magnifications of the two images are
\[
\boxed{\
\mu_+=\frac{1}{(1+pA)(1-A)^{d-1}},
\qquad
|\mu_-|=\frac{1}{(1+pB)(B-1)^{d-1}}.
\ }
\tag{4.3}
\]
The total unsigned magnification is \(\mu_{\mathrm{tot}}:=\mu_++|\mu_-|\).

As \(u\downarrow0\), the two images approach the Einstein hypersphere from opposite sides, and
\[
\boxed{\ 
\mu_{\mathrm{tot}}(u)
=\frac{2}{q}\,u^{-(d-1)}\bigl(1+O(u)\bigr)
\qquad (u\downarrow0),
\ }
\tag{4.4}
\]
where \(q=p+1=d+2-s\). At \(d=2\) this is \(2u^{-1}/(4-s)\), recovering the archived near-caustic law.

#### Proof

For a radial potential \(\psi(r)\), its Hessian is
\[
\operatorname{Hess}\psi
=\frac{\psi'(r)}{r}I
+\left(\psi''(r)-\frac{\psi'(r)}{r}\right)\hat x\otimes\hat x.
\tag{4.5}
\]
Since \(\psi'(r)=\alpha_s(r)=K_{d,s}m\,r^{-p}\),
\[
\frac{\psi'}{r}=K_{d,s}m\,r^{-p-1},\qquad
\psi''=-pK_{d,s}m\,r^{-p-1}.
\tag{4.6}
\]
Thus the eigenvalues of \(J=I-\operatorname{Hess}\psi\) are
\[
\lambda_r=1-\psi''=1+pK_{d,s}m\,r^{-p-1},
\qquad
\lambda_t=1-\frac{\psi'}r=1-K_{d,s}m\,r^{-p-1}.
\tag{4.7}
\]
For \(r=y\theta_E\), \(K_{d,s}m\,\theta_E^{-(p+1)}=1\), so
\(\lambda_r=1+p y^{-(p+1)}=1+p y^{-q}\) and
\(\lambda_t=1-y^{-q}\). For \(r=x\theta_E< \theta_E\), \(\lambda_t=1-x^{-q}<0\), whose \((d-1)\)-fold product has absolute value \((x^{-q}-1)^{d-1}\). Taking \(|\det J|^{-1}\) gives (4.3).

For the near-caustic limit, write \(y_+=1+\delta\) and \(x_-=1-\varepsilon\). From (3.4)–(3.5),
\[
f(1+\delta)=q\delta+O(\delta^2)=u,\qquad
g(1-\varepsilon)=q\varepsilon+O(\varepsilon^2)=u,
\tag{4.8}
\]
because \(f'(1)=g'(1)\) in magnitude equals \(1+p=q\). Hence
\(\delta,\varepsilon=u/q+O(u^2)\). Also
\[
1-y_+^{-q}=q\delta+O(\delta^2)=u+O(u^2),\qquad
x_-^{-q}-1=q\varepsilon+O(\varepsilon^2)=u+O(u^2),
\tag{4.9}
\]
and \(\lambda_r\to 1+p=q\) at the Einstein sphere. Therefore each of
\(\mu_+\) and \(|\mu_-|\) equals \(q^{-1}u^{-(d-1)}(1+O(u))\). Adding gives (4.4). ∎

---

## 5. Far-source expansion and the universal critical orders

### Lemma 6 (Large-offset expansions)

Fix \(d\ge2\) and an admissible order \(0<s<d\). Let \(q=d+2-s\) and \(p=d+1-s\). As \(u\to\infty\),

\[
\mu_+(u)=1-(2-s)u^{-q}+O(u^{-2q}),
\tag{5.1}
\]
with the degenerate specialization at \(s=2\):
\[
\mu_+(u)=1+\frac{d(d-1)}{2}\,u^{-2d}+O(u^{-3d})
\qquad (s=2),
\tag{5.2}
\]
and
\[
|\mu_-(u)|=\frac{1}{p}\,u^{-d q/p}\left(1+O(u^{-q/p})\right).
\tag{5.3}
\]

#### Proof

From (3.4), \(y_+=u+y_+^{-p}\), so \(y_+=u+O(u^{-p})\). Raising to the power \(-q\) gives
\[
A=y_+^{-q}=u^{-q}\left(1+O(u^{-p-1})\right)
=u^{-q}+O(u^{-2q}),
\tag{5.4}
\]
since \(p+1=q\). Expand the denominator in (4.3):
\[
(1+pA)(1-A)^{d-1}
=1+\bigl[p-(d-1)\bigr]A+O(A^2).
\tag{5.5}
\]
Because \(p-(d-1)=d+1-s-d+1=2-s\), inverting (5.5) gives (5.1). At \(s=2\), the linear coefficient vanishes. The second-order coefficient is
\[
\frac{(d-1)(d-2)}2-p(d-1)
=-\frac{d(d-1)}2\quad\text{at }p=d-1,
\tag{5.6}
\]
so inverting yields (5.2).

For the negative image, (3.5) says \(x_-^{-p}=u+x_-\). Since \(x_-\to0\), \(x_-=O(u^{-1/p})\), hence
\[
x_-^{-p}=u\left(1+O(u^{-1-1/p})\right).
\tag{5.7}
\]
Writing \(B=x_-^{-q}=(x_-^{-p})^{q/p}\),
\[
B=u^{q/p}\left(1+O(u^{-q/p})\right),
\tag{5.8}
\]
because \(1+1/p=(p+1)/p=q/p\). For large \(B\),
\[
(1+pB)(B-1)^{d-1}=pB^d\left(1+O(B^{-1})\right),
\tag{5.9}
\]
so \(|μ_-|=(pB^d)^{-1}(1+O(B^{-1}))\), and (5.8) gives (5.3). ∎

### Theorem 7 (Far-source sign classification and critical orders)

Let \(d\ge3\) and \(0<s\le d\), with the logarithmic endpoint \(s=d\) understood as in Theorem 3(2). Then as \(u\to\infty\):

1. **\(0<s<1\)** (so \(p>d\) and \(dq/p<q\)):
   \[
   \mu_{\mathrm{tot}}(u)
   =1+\frac1p\,u^{-dq/p}+o\!\left(u^{-dq/p}\right)>1
   \quad\text{for all sufficiently large }u.
   \tag{5.10}
   \]
2. **\(s=1\)** (so \(p=d,\ q=d+1\)):
   \[
   \mu_{\mathrm{tot}}(u)
   =1-\frac{d-1}{d}\,u^{-(d+1)}
   +o\!\left(u^{-(d+1)}\right)<1
   \quad\text{for all sufficiently large }u.
   \tag{5.11}
   \]
3. **\(1<s<2\)**:
   \[
   \mu_{\mathrm{tot}}(u)
   =1-(2-s)u^{-q}+o(u^{-q})<1
   \quad\text{for all sufficiently large }u.
   \tag{5.12}
   \]
4. **\(s=2\)** (interior order since \(2<d\)):
   \[
   \mu_{\mathrm{tot}}(u)
   =1+\frac{1}{d-1}u^{\,-\,d^2/(d-1)}
   +o\!\left(u^{-d^2/(d-1)}\right)>1
   \quad\text{for all sufficiently large }u.
   \tag{5.13}
   \]
5. **\(2<s<d\)**:
   \[
   \mu_{\mathrm{tot}}(u)
   =1+(s-2)u^{-q}+o(u^{-q})>1
   \quad\text{for all sufficiently large }u.
   \tag{5.14}
   \]
6. **\(s=d\)** (logarithmic endpoint, \(p=1,q=2\)):
   \[
   \mu_{\mathrm{tot}}(u)
   =1+(d-2)u^{-2}+o(u^{-2})>1
   \quad\text{for all sufficiently large }u.
   \tag{5.15}
   \]

Therefore, for every \(d\ge3\),

\[
\boxed{\ 
\lim_{u\to\infty}\mu_{\mathrm{tot}}(u)=1
\quad\text{from below exactly when }1\le s<2,
\text{ and from above for }s\in(0,1)\cup[2,d].
\ }
\tag{5.16}
\]

For \(d=2\), the allowed subcritical orders are \(0<s<2\); the same proof gives (5.10)–(5.12) with \(d=2\), while the endpoint \(s=2\) is not covered by (5.13) (there \(d=2\) makes the two correction orders coincide) and is the archived exact GR formula
\[
\mu_{\mathrm{tot}}^{d=2,s=2}(u)
=\frac{u^2+2}{u\sqrt{u^2+4}}>1\qquad\forall u>0.
\tag{5.17}
\]
Thus the same global picture holds for \(d=2\), with the \(s=2\) location being simultaneously the kernel endpoint and the amplification endpoint; for \(d\ge3\), the kernel barrier \(s=d\) and the universal magnification endpoint \(s=2\) split apart.

#### Proof

The positive-image formula (5.1), the negative-image formula (5.3), and comparison of the exponents \(q\) and \(dq/p\) give all cases. We list them explicitly.

- If \(0<s<1\), then \(p=d+1-s>d\), hence \(d/p<1\) and \(dq/p<q\). The positive term from \(|\mu_-|\), of order \(u^{-dq/p}\), dominates the negative \(O(u^{-q})\) correction in (5.1), giving (5.10).
- If \(s=1\), then \(p=d\), so \(dq/p=d(d+1)/d=d+1=q\). Adding the coefficients from (5.1) and (5.3),
  \[
  -(2-s)+\frac1p=-1+\frac1d=-\frac{d-1}{d}<0,
  \tag{5.18}
  \]
  giving (5.11).
- If \(1<s<2\), then \(p<d\), so \(dq/p>q\); the negative-image term is \(o(u^{-q})\). Since \(2-s>0\), the leading coefficient in (5.1) is negative, proving (5.12).
- If \(s=2\), (5.1) has zero first-order coefficient; (5.2) gives a positive \(O(u^{-2d})\) correction from \(\mu_+\). Independently, (5.3) gives a positive term of order \(u^{-d^2/(d-1)}\). For \(d\ge3\),
  \[
  \frac{d^2}{d-1}<2d
  \quad\Longleftrightarrow\quad d<2(d-1)
  \quad\Longleftrightarrow\quad d>2,
  \tag{5.19}
  \]
  so the positive \(|\mu_-|\) term is the leading correction and has coefficient \(1/(d-1)\), giving (5.13). (Even if one only notes that both corrections are positive, the sign \(>1\) is already forced.)
- If \(2<s<d\), then \(p<d-1<d\), so again \(dq/p>q\), while now \(2-s<0\), so (5.1) has a positive leading correction \((s-2)u^{-q}\), giving (5.14).
- At \(s=d\), the formulas are \(p=1,q=2\); (5.1) has coefficient \(2-d<0\) for \(d\ge3\), and the negative image has order \(u^{-2d}=o(u^{-2})\), yielding (5.15). ∎

### Corollary 8 (Exact scaling and sharp critical orders)

For a \(d\)-dimensional Euclidean fractional thin-lens screen:

1. The point-kernel barrier is \(s=d\), not universally \(s=2\):
   \[
   0<s<d \ \text{decaying finite-limit potential},\qquad
   s=d \ \text{logarithmic endpoint}.
   \tag{5.20}
   \]
2. The deflection scales exactly as
   \[
   \alpha_s(r)\propto r^{-(d+1-s)},\qquad
   \theta_E\propto m^{1/(d+2-s)}.
   \tag{5.21}
   \]
3. The far-source magnification sign has two sharp order thresholds independent of the potential-theoretic barrier:
   \[
   \boxed{\ s=1\text{ (demagnification turns on)},\qquad
   s=2\text{ (first far-source defect vanishes universally)}.\ }
   \tag{5.22}
   \]
   More precisely, on the admissible range \(0<s\le d\), sufficiently distant sources are demagnified if and only if \(1\le s<2\), and amplified if \(0<s<1\) or \(s\ge2\) (with the \(d=2,\ s=2\) endpoint also amplifying).
4. Near the Einstein hypersphere, the total unsigned magnification diverges with dimension-dependent exponent \(d-1\):
   \[
   \mu_{\mathrm{tot}}\sim \frac{2}{d+2-s}\,u^{-(d-1)}.
   \tag{5.23}
   \]

The mechanism behind the universal \(s=2\) threshold is transparent: the radial Jacobian eigenvalue is \(1+pA\), while the tangential eigenvalue \(1-A\) occurs with multiplicity \(d-1\), so the first trace term is proportional to
\(p-(d-1)=2-s\), in which \(d\) cancels identically.

---

## 6. Scope, limitations, and what is not claimed

1. **Reduced Euclidean model only.** The calculation concerns the static Fourier fractional Poisson equation on \(\mathbb R^d\) and the algebraic lens map (1.1). It does not construct a \(d+1\)-dimensional generally covariant metric theory, nor a physically normalized higher-dimensional gravitational lensing law.
2. **No spherical-screen theorem.** The conformal fractional Laplacian on the celestial sphere \(S^2\) (or \(S^{d-1}\)) is a different operator from the Euclidean Fourier power. No claim is made here about spherical screens, compact supports, or conformal covariance.
3. **Asymptotic magnification only.** Theorem 7 classifies the \(u\to\infty\) sign and gives the exact \(u\to0\) divergence. It does not prove global monotonicity of \(\mu_{\mathrm{tot}}(u)\), nor locate its exact finite-\(u\) minima for every \(d,s\).
4. **Point sources only.** Smooth extended sources can modify finite-offset and exterior behavior through multipole moments; the nonlocal shell-theorem failure is already known in \(d=2\) and is not recast here.
5. **Endpoint and supercritical class.** At \(s=d\) the potential is logarithmic and not finite at infinity, but its deflection decays and the point lens is well defined; Theorem 3(3) excludes \(s>d\) only for potentials with a finite limit at infinity. Other growth classes and Laplacian sign conventions are outside the stated class.
6. **The \(d=2\) formulas are reductions of archived work, not new claims.** The new contributions here are the \(d\ge3\) kernel barrier \(s=d\), exact \(d\)-dimensional image/magnification formulas, and the separation of the kernel barrier \(s=d\) from the universal far-source threshold \(s=2\).
7. **No priority claim.** No literature-priority audit was performed.

---

## 7. Deterministic verification performed

The script [`verify.py`](verify.py) uses only exact symbolic checks and deterministic high-precision arithmetic. Its saved output is [`verification_output.txt`](verification_output.txt). It verifies:

1. **Kernel constants and endpoint limit.** Symbolic checks that
   \(K_{d,s}=2(d-s)c_{d,s}=2^{2-s}\Gamma(1+(d-s)/2)/(\pi^{d/2}\Gamma(s/2))\),
   that \(c_{d,2}=1/[(d-2)|S^{d-1}|]\) and \(K_{d,2}=2/|S^{d-1}|\) for \(d=3,4,5,6\), and that \(\lim_{s\to d}K_{d,s}=2C_d\).
2. **Algebra of the universal coefficient.** Symbolic expansion of
   \((1+pA)(1-A)^{d-1}\) confirming first coefficient \(p-(d-1)=2-s\), and second coefficient \(-d(d-1)/2\) at \(s=2\).
3. **Exact lens map identities.** Symbolic verification that the radial/tangential Jacobian eigenvalues are \(1+p y^{-q}\) and \(1-y^{-q}\) (multiplicity \(d-1\)) and that the negative-image denominator has the stated absolute sign.
4. **High-precision far-source asymptotics.** Deterministic 100-digit bisection of the exact root equations on a grid \(d=3,4,5,6\) and orders spanning all regimes \(0<s<1\), \(s=1\), \(1<s<2\), \(s=2\), \(2<s<d\), and \(s=d\). The numerically scaled limits are checked against the exact coefficients
   \(1/p\), \(-(d-1)/d\), \(-(2-s)\), \(1/(d-1)\), and \(s-2\).
5. **Near-caustic law.** High-precision checks that
   \(u^{d-1}\mu_{\mathrm{tot}}(u)\to 2/(d+2-s)\) as \(u\downarrow0\) for several \(d,s\).
6. **Logarithmic endpoint.** Exact closed-form root checks at \(p=1,q=2\) and numerical verification of the coefficient \(d-2\) in (5.15).
7. **Kernel sign barrier.** Numerical gamma evaluation confirming \(c_{d,s}>0\) for \(0<s<d\) and the change of sign of the analytic-continuation Riesz coefficient on \(d<s<d+2\), supplementing the analytic theorem.

The numerical checks are supplementary; all theorem statements have analytic proofs in the text. The output ends with `ALL CHECKS PASSED`.
