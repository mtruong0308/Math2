# Sharp far-field asymptotics of the one-dimensional time-fractional diffusion-wave fundamental solution

**Member:** `m5` (swarm `smy56pqbi`), direction `d9`.

**Scope and status.** This report settles Part II, *Open points*, item 4 of
`results/fractional_pde_findings.tex` (the sharp fixed-time spatial
asymptotics of \(G_{\alpha,1}(x,t)\) as \(|x|\to\infty\)). Complete proof of
Theorem 1 and Corollary 1 below for every \(1<\alpha<2\), \(t>0\). The
archived definition and Fourier representation of \(G_{\alpha,1}\), its value
at \(x=0\), and the sign-change/propagation results are used only as inputs
and are labelled **[archive]**. No literature-priority claim is made.

---

## 0. Main result

Let \(1<\alpha<2\), \(t>0\), and let \(G_{\alpha,1}(\cdot,t)\) be the
fundamental solution of the one-dimensional Caputo time-fractional
diffusion-wave equation
\[
{}^C D_{0+}^{\alpha}G-\Delta G=0,\qquad
G(\cdot,0)=\delta_0,\qquad \partial_t G(\cdot,0)=0,
\]
normalized by Fourier transformation in space as in **[archive]**
(Part II, equation (6.2)):
\[
\widehat G_{\alpha,1}(\xi,t)=E_\alpha\!\left(-|\xi|^2t^\alpha\right),
\qquad
G_{\alpha,1}(x,t)=\frac{1}{2\pi}\int_{\mathbb R}
e^{ix\xi}E_\alpha\!\left(-|\xi|^2t^\alpha\right)\,d\xi .
\tag{0.1}
\]
Here \(E_\alpha(z)=\sum_{n=0}^{\infty}z^n/\Gamma(\alpha n+1)\) is the
Mittag--Leffler function.

Set
\[
\beta:=\frac{\alpha}{2}\in\left(\frac12,1\right),\qquad
\lambda:=\frac{|x|}{t^\beta},\qquad
z_*:=(\beta\lambda)^{\frac{1}{1-\beta}}
=\left(\frac{\alpha}{2}\right)^{\frac{2}{2-\alpha}}
\left(\frac{|x|}{t^{\alpha/2}}\right)^{\frac{2}{2-\alpha}}>0.
\tag{0.2}
\]

**Theorem 1 (sharp far-field asymptotics).** For every \(\alpha\in(1,2)\)
there is a constant \(C_\alpha>0\) such that, for every \(t>0\) and every
\(x\in\mathbb R\) with \(z_*\ge 1\),
\[
G_{\alpha,1}(x,t)
=
\frac{e^{-\frac{1-\beta}{\beta}z_*}}
     {\sqrt{2\pi(1-\beta)}}\;
t^{-\beta}\,z_*^{\beta-\frac12}
\left[
1+\frac{(\beta-2)(2\beta-1)}{24(\beta-1)}\frac{1}{z_*}
+O_\alpha\!\left(z_*^{-3/2}\right)
\right],
\tag{0.3}
\]
where \(|O_\alpha(z_*^{-3/2})|\le C_\alpha z_*^{-3/2}\). Equivalently, with
\(\beta=\alpha/2\),
\[
z_*^{-1}=\beta^{-\frac{2}{2-\alpha}}
|x|^{-\frac{2}{2-\alpha}}t^{\frac{\alpha}{2-\alpha}},
\]
and (0.3) is the same as
\[
\boxed{
\begin{aligned}
G_{\alpha,1}(x,t)
&=
\frac{(\alpha/2)^{\frac{\alpha-1}{2-\alpha}}}
     {2\sqrt{\pi(2-\alpha)}}\;
t^{-\frac{\alpha}{2(2-\alpha)}}\,
|x|^{\frac{\alpha-1}{2-\alpha}}\\[1mm]
&\quad\times
\exp\!\left[
-\frac{2-\alpha}{2}\left(\frac{\alpha}{2}\right)^{\frac{\alpha}{2-\alpha}}
t^{-\frac{\alpha}{2-\alpha}}|x|^{\frac{2}{2-\alpha}}
\right]\\[1mm]
&\quad\times
\left[
1+\frac{(4-\alpha)(\alpha-1)}{24(2-\alpha)\,z_*}
+O_\alpha\!\left(z_*^{-3/2}\right)
\right].
\end{aligned}}
\tag{0.4}
\]
In particular, as \(|x|\to\infty\) with \(t>0\) fixed,
\[
G_{\alpha,1}(x,t)
=
\frac{(\alpha/2)^{\frac{\alpha-1}{2-\alpha}}}
     {2\sqrt{\pi(2-\alpha)}}\;
t^{-\frac{\alpha}{2(2-\alpha)}}\,
|x|^{\frac{\alpha-1}{2-\alpha}}\,
\exp\!\left(-D_\alpha\,t^{-\frac{\alpha}{2-\alpha}}|x|^{\frac{2}{2-\alpha}}\right)
\bigl(1+o(1)\bigr),
\tag{0.5}
\]
where
\[
D_\alpha:=\frac{2-\alpha}{2}\left(\frac{\alpha}{2}\right)^{\frac{\alpha}{2-\alpha}}>0.
\tag{0.6}
\]
Thus the fixed-time spatial decay is a **stretched exponential** with exact
power prefactor, exact rate \(D_\alpha\), and exact first relative correction.

**Corollary 1 (eventual positivity of the far field).** For every
\(\alpha\in(1,2)\) and \(t>0\) there exists \(R=R(\alpha,t)>0\) such that
\(G_{\alpha,1}(x,t)>0\) for all \(|x|\ge R\). No assertion about the sign of
\(G_{\alpha,1}\) on bounded intervals is made here.

**Consistency at \(\alpha=1\).** Although Theorem 1 is stated for
\(1<\alpha<2\), its limit \(\alpha\downarrow1\) (\(\beta\downarrow1/2\))
gives \(C_\alpha\to(2\sqrt\pi)^{-1}\), \(D_\alpha\to1/4\),
\(t^{-\alpha/[2(2-\alpha)]}\to t^{-1/2}\), and
\(|x|^{(\alpha-1)/(2-\alpha)}\to1\), hence
\((2\sqrt{\pi t})^{-1}e^{-x^2/(4t)}\), which is the exact heat kernel at
\(\alpha=1\); the first correction coefficient
\((\alpha-1)(4-\alpha)/(24(2-\alpha))\) vanishes at \(\alpha=1\), in
agreement with the fact that for \(\beta=1/2\) the leading expression is
already exact.

---

## 1. Archived input and classical ingredients

The following are **not** claimed as new.

* **[archive]** Definition (0.1) of \(G_{\alpha,1}\), the Fourier
  representation \(\widehat G_{\alpha,1}(\xi,t)
  =E_\alpha(-|\xi|^2t^\alpha)\) (Part II, (6.2)), the bound
  \(E_\alpha(-y)=O(y^{-1})\) as \(y\to\infty\) (Part II, (3.3)/(6.12)),
  and the value \(G_{\alpha,1}(0,t)
  =\frac{1}{2\Gamma(1-\alpha/2)}t^{-\alpha/2}\) (Part II, Proposition 6.2).
* **Classical facts used below.**
  (i) For \(1<\alpha<2\), \(a>0\), and \(\Re s>0\),
  \[
  \int_0^\infty e^{-st}E_\alpha(-a t^\alpha)\,dt
  =\frac{s^{\alpha-1}}{s^\alpha+a},
  \tag{1.1}
  \]
  initially for \(|a|<|s|^\alpha\) by termwise integration and then by
  analytic continuation in \(s\) on \(\Re s>0\).
  (ii) For \(\Re a>0\) and \(\xi\in\mathbb R\),
  \[
  \frac{1}{2\pi}\int_{\mathbb R}
  \frac{e^{i\xi x}}{\xi^2+a^2}\,d\xi
  =\frac{e^{-a|x|}}{2a},
  \tag{1.2}
  \]
  where the square root is the principal branch.
  (iii) Standard uniqueness of the Laplace transform for continuous
  functions of at most polynomial growth, and the principal-branch identity
  \(z^\beta=\exp(\beta\log z)\) on \(\Re z>0\) with branch cut
  \((-\infty,0]\).

---

## 2. Proof

### 2.1 Laplace representation

For fixed \(t>0\), (0.1) together with \(E_\alpha(-y)=O(y^{-1})\) shows
that \(\xi\mapsto E_\alpha(-t^\alpha\xi^2)\) belongs to
\(L^1(\mathbb R)\); hence \(G_{\alpha,1}(\cdot,t)\) is bounded and
continuous and decays as \(|x|\to\infty\). Taking the Laplace transform in
\(t\) in the Fourier representation (in \(\mathcal S'(\mathbb R)\)) and
using (1.1) with \(a=\xi^2\) gives, for \(\Re s>0\),
\[
\int_0^\infty e^{-st}\widehat G_{\alpha,1}(\xi,t)\,dt
=\frac{s^{\alpha-1}}{s^\alpha+\xi^2}.
\tag{2.1}
\]
The inverse spatial Fourier transform of the right-hand side is computed
from (1.2) with \(a=s^{\alpha/2}\) (principal branch, \(\Re a>0\)):
\[
\int_0^\infty e^{-st}G_{\alpha,1}(x,t)\,dt
=\frac12\,s^{\frac{\alpha}{2}-1}e^{-|x|s^{\alpha/2}},
\qquad x\in\mathbb R,\quad \Re s>0.
\tag{2.2}
\]
Consequently, using the Bromwich inversion formula and writing
\(\beta=\alpha/2\),
\[
G_{\alpha,1}(x,t)
=\frac12\,\frac{1}{2\pi i}\int_{c-i\infty}^{c+i\infty}
e^{st}s^{\beta-1}e^{-|x|s^\beta}\,ds,
\qquad c>0.
\tag{2.3}
\]
(The integrand decays exponentially as \(|\operatorname{Im}s|\to\infty\);
equality follows from (2.2) and uniqueness of the Laplace transform.)

Substitute \(s=z/t\) and \(\lambda=|x|/t^\beta\). Then \(ds=dz/t\),
\(s^{\beta-1}ds=t^{-\beta}z^{\beta-1}dz\), \(e^{st}=e^z\), and
\(|x|s^\beta=\lambda z^\beta\). Thus
\[
G_{\alpha,1}(x,t)=\frac12\,t^{-\beta}J_\beta(\lambda),
\tag{2.4}
\]
where, for \(\lambda>0\),
\[
J_\beta(\lambda)
:=\frac{1}{2\pi i}\int_{c-i\infty}^{c+i\infty}
e^{z-\lambda z^\beta}z^{\beta-1}\,dz ,
\qquad c>0,
\tag{2.5}
\]
with the principal branch of \(z^\beta\). Notice that at \(\lambda=0\)
(the endpoint \(x=0\)) the Hankel formula gives
\(J_\beta(0)=1/\Gamma(1-\beta)\), so (2.4) recovers
**[archive]** Proposition 6.2.

### 2.2 Shift of the contour to the saddle

Let
\[
z_*:=(\beta\lambda)^{\frac{1}{1-\beta}}>0 ,
\]
so that the saddle equation
\[
\frac{d}{dz}\bigl(z-\lambda z^\beta\bigr)\big|_{z=z_*}
=1-\lambda\beta z_*^{\beta-1}=0
\tag{2.6}
\]
holds, and
\[
\lambda z_*^\beta=\frac{z_*}{\beta},\qquad
\phi(z):=z-\lambda z^\beta,\qquad
\phi_*:=\phi(z_*)=z_*\!\left(1-\frac1\beta\right)
=-\frac{1-\beta}{\beta}z_*<0.
\tag{2.7}
\]

**Lemma 1 (contour shift).** For every \(c>0\),
\[
J_\beta(\lambda)=\frac{1}{2\pi}\int_{-\infty}^{\infty}
e^{z_*+iy-\lambda(z_*+iy)^\beta}(z_*+iy)^{\beta-1}\,dy .
\tag{2.8}
\]
Here and below \(z^\beta\) is the principal branch.

*Proof.* The integrand is holomorphic on \(\Re z>0\). On a vertical line
\(\Re z=a>0\), write \(z=a+iy\); as \(|y|\to\infty\),
\[
\Re z^\beta=|z|^\beta\cos(\beta\arg z)
=|y|^\beta\cos\!\bigl(\beta\tfrac{\pi}{2}\bigr)\bigl(1+o(1)\bigr)\to+\infty
\]
because \(0<\beta<1\) implies \(\cos(\beta\pi/2)>0\). Hence the integrand
decays like \(\exp(-\lambda\cos(\beta\pi/2)|y|^\beta)\) on every vertical
line in \(\Re z>0\), and also on horizontal segments
\(\{u+iy_0:\ a\le u\le z_*\}\), \(y_0\to\pm\infty\). Cauchy's theorem on
the rectangle between \(\Re z=c\) and \(\Re z=z_*\) therefore gives (2.8).
\(\square\)

### 2.3 A real-part inequality

**Lemma 2.** For \(0<\beta<1\) and every \(\tau\in\mathbb R\),
\[
\Re(1+i\tau)^\beta\ge 1,
\tag{2.9}
\]
with equality only at \(\tau=0\). Moreover, with
\[
h(\tau):=\frac{1}{\beta}\left[\Re(1+i\tau)^\beta-1\right],
\tag{2.10}
\]
one has \(h\ge0\), \(h(\tau)\ge a_1(\beta)\tau^2\) for \(|\tau|\le1\), and
\(h(\tau)\ge a_2(\beta)\) for \(|\tau|\ge1\), for two constants
\(a_1(\beta),a_2(\beta)>0\).

*Proof.* Write \(\theta=\arctan\tau\in(-\pi/2,\pi/2)\). Then
\(|1+i\tau|=\sec\theta\) and
\[
\Re(1+i\tau)^\beta
=(\sec\theta)^\beta\cos(\beta\theta)
=\frac{\cos(\beta\theta)}{\cos^\beta\theta}.
\]
For \(0<\beta<1\) and \(|\theta|<\pi/2\), the elementary inequality
\[
\cos(\beta\theta)\ge\cos^\beta\theta
\tag{2.11}
\]
holds. Indeed, \(g(\theta)=\log\cos(\beta\theta)-\beta\log\cos\theta\) is
even, \(g(0)=0\), and for \(\theta>0\)
\[
g'(\theta)=-\beta\tan(\beta\theta)+\beta\tan\theta
=\beta\bigl(\tan\theta-\tan(\beta\theta)\bigr)\ge0
\]
because \(0<\beta\theta<\theta<\pi/2\) and \(\tan\) is increasing. This
proves (2.9) (and strictness for \(\theta\ne0\)). The Taylor expansion
\(\Re(1+i\tau)^\beta=1+\frac{\beta(1-\beta)}{2}\tau^2+O(\tau^4)\)
gives \(h(\tau)=\frac{1-\beta}{2}\tau^2+O(\tau^4)\), hence
\(h(\tau)\ge a_1\tau^2\) for \(|\tau|\le1\). Since \(h>0\) is continuous
and \(h(\tau)\to+\infty\) as \(|\tau|\to\infty\) (because
\(\Re(1+i\tau)^\beta\sim\cos(\beta\pi/2)\tau^\beta\to\infty\)), it is
bounded below by some \(a_2>0\) on \(|\tau|\ge1\). Moreover, since
\(h(\tau)/|\tau|^\beta\to\cos(\beta\pi/2)/\beta>0\) as
\(|\tau|\to\infty\), there exist \(R>2\) and \(a_3>0\) with
\(h(\tau)\ge a_3|\tau|^\beta\) for \(|\tau|\ge R\). \(\square\)

### 2.4 Steepest-descent expansion

Put \(\delta:=z_*^{-1/2}\) and write \(z=z_*(1+iu\delta)\) in (2.8)
(\(y=z_*^{1/2}u\), \(dy=z_*^{1/2}du\)). Then
\[
z_*+iy=z_*(1+i u\delta),\qquad
\phi(z)-\phi_*
=z_*\!\left[iu\delta-\frac1\beta\bigl((1+i u\delta)^\beta-1\bigr)\right].
\]
Therefore (2.8) becomes
\[
J_\beta(\lambda)
=\frac{z_*^{\beta-1/2}e^{\phi_*}}{2\pi}\,I(\delta),
\tag{2.12}
\]
where
\[
I(\delta):=\int_{-\infty}^{\infty}
\exp\!\left\{
\delta^{-2}\!\left[iu\delta-\frac1\beta\bigl((1+iu\delta)^\beta-1\bigr)
\right]\right\}
(1+iu\delta)^{\beta-1}\,du ,
\qquad \delta=z_*^{-1/2}.
\tag{2.13}
\]

**Lemma 3 (Laplace-type expansion).** For every \(\beta\in(1/2,1)\), as
\(z_*\to\infty\) (equivalently \(\delta\downarrow0\)),
\[
J_\beta(\lambda)
=
\frac{e^{\phi_*}z_*^{\beta-\frac12}}{\sqrt{2\pi(1-\beta)}}
\left[
1+\frac{(\beta-2)(2\beta-1)}{24(\beta-1)}\,\frac{1}{z_*}
+O_\beta\!\left(z_*^{-3/2}\right)
\right].
\tag{2.14}
\]
The \(O_\beta\)-constant depends only on \(\beta\).

*Proof.* Let
\[
E(u,\delta):=\delta^{-2}\!\left[iu\delta
-\frac1\beta\bigl((1+iu\delta)^\beta-1\bigr)\right].
\]
If \(\tau=u\delta\) and \(z=z_*(1+i\tau)\), then by (2.7)
\[
\Re E(u,\delta)
=\Re\bigl(\phi(z)-\phi_*\bigr)
=-z_*\bigl(\Re(1+i\tau)^\beta-1\bigr)/\beta
=-z_*h(\tau)\le0
\tag{2.15}
\]
by Lemma 2. For fixed \(u\) as \(\delta\to0\),
\[
(1+iu\delta)^\beta
=1+\beta iu\delta-\frac{\beta(1-\beta)}{2}u^2\delta^2
-\frac{i\beta(\beta-1)(\beta-2)}{6}u^3\delta^3+O(\delta^4),
\]
hence, using \(\delta^{-2}=z_*\),
\[
E(u,\delta)
=-\frac{1-\beta}{2}u^2
+i\delta\frac{(\beta-1)(\beta-2)}{6}u^3
-\delta^2\frac{(\beta-1)(\beta-2)(\beta-3)}{24}u^4
+O(\delta^3)
\tag{2.16}
\]
uniformly for bounded \(u\). Also
\[
(1+iu\delta)^{\beta-1}
=1+i(\beta-1)u\delta
-\frac{(\beta-1)(\beta-2)}{2}u^2\delta^2+O(\delta^3).
\tag{2.17}
\]
The first-order (\(\delta\)) terms in the product of (2.16) and (2.17)
are odd imaginary functions of \(u\); when multiplied by the even Gaussian
\(e^{-(1-\beta)u^2/2}\), their integral over \(\mathbb R\) vanishes. The
\(\delta^2\) coefficient, integrated against
\(e^{-(1-\beta)u^2/2}\), is computed with the Gaussian moments
\[
\mathbb E[u^2]=\frac{1}{1-\beta},\quad
\mathbb E[u^4]=\frac{3}{(1-\beta)^2},\quad
\mathbb E[u^6]=\frac{15}{(1-\beta)^3}
\]
(where the normalized density is the Gaussian with variance
\(1/(1-\beta)\)) and yields
\[
\int_{\mathbb R}e^{-\frac{1-\beta}{2}u^2}u^m\,du
=\sqrt{\frac{2\pi}{1-\beta}}\,
\begin{cases}
1,&m=0,\\
(1-\beta)^{-1},&m=2,\\
3(1-\beta)^{-2},&m=4,\\
15(1-\beta)^{-3},&m=6.
\end{cases}
\]
After collecting the \(\delta^2\)-terms one obtains
\[
\delta^2\int_{\mathbb R}
e^{-\frac{1-\beta}{2}u^2}Q(u)\,du
=
\sqrt{\frac{2\pi}{1-\beta}}\,
\frac{(\beta-2)(2\beta-1)}{24(\beta-1)}\,\delta^2,
\]
with
\[
Q(u)=E_2(u)+\tfrac12E_1(u)^2+P_1(u)E_1(u)+P_2(u),
\]
where \(E_1,E_2\) are the coefficients of \(\delta,\delta^2\) in (2.16)
and \(P_1,P_2\) those in (2.17). Thus
\[
I(\delta)
=\sqrt{\frac{2\pi}{1-\beta}}
\left[1+\frac{(\beta-2)(2\beta-1)}{24(\beta-1)}\delta^2
+O_\beta(\delta^3)\right].
\tag{2.18}
\]
For completeness, the domination justifying (2.18) is as follows. Split
at \(|u|\delta=\tfrac12\). By Lemma 2, on \(|u|\delta\le\tfrac12\)
one has \(|e^{E(u,\delta)}|\le e^{-a_1 u^2}\). On
\(|u|\delta\ge\tfrac12\), writing \(\tau=u\delta\), we have
\(|(1+i\tau)^{\beta-1}|\le1\) and \(\Re E=-z_*h(\tau)\); using
\(h\ge a_2'>0\) on \(\tfrac12\le|\tau|\le R\) (a positive lower
bound by compactness, since \(h>0\)) and \(h\ge a_3|\tau|^\beta\) on
\(|\tau|\ge R\), and returning to the \(\tau\)-variable shows that the
tail integral is \(O(\delta^{-1}e^{-c'z_*})\) for some \(c'>0\), which
is smaller than every power of \(\delta\). On
\(|u|\delta\le\tfrac12\), Taylor's theorem for the analytic functions
\((1+w)^\beta\) and \((1+w)^{\beta-1}\) on \(|w|\le\tfrac12\)
gives a remainder \(O_\beta(\delta^3(1+|u|)^7)\) after multiplication by
\(e^{-a_1u^2}\), which is integrable on \(\mathbb R\); the
dominated-convergence theorem then gives (2.18).
\(\square\)

### 2.5 Proof of Theorem 1

Combine (2.4), Lemma 1, Lemma 3 and (2.7). This gives
\[
G_{\alpha,1}(x,t)
=\frac12\,t^{-\beta}
\frac{e^{-\frac{1-\beta}{\beta}z_*}z_*^{\beta-\frac12}}
     {\sqrt{2\pi(1-\beta)}}
\left[1+\frac{(\beta-2)(2\beta-1)}{24(\beta-1)}\frac1{z_*}
+O_\beta(z_*^{-3/2})\right].
\]
This is (0.3). Substituting \(\beta=\alpha/2\) and \(z_*\) from (0.2)
gives (0.4)--(0.6). Indeed,
\[
z_*^{-1}
=\beta^{-\frac{2}{2-\alpha}}
\left(\frac{|x|}{t^{\alpha/2}}\right)^{-\frac{2}{2-\alpha}}
\]
accounts for the powers in (0.4), and
\[
\frac{1-\beta}{\beta}z_*
=\left(1-\frac{\alpha}{2}\right)
\left(\frac{\alpha}{2}\right)^{\frac{\alpha}{2-\alpha}}
\left(\frac{|x|}{t^{\alpha/2}}\right)^{\frac{2}{2-\alpha}}
=D_\alpha\,t^{-\frac{\alpha}{2-\alpha}}|x|^{\frac{2}{2-\alpha}}.
\]
Since the bracket in (0.4) tends to \(1\) and the prefactor is strictly
positive, Corollary 1 follows immediately. \(\square\)

---

## 3. Consistency and numerical corroboration

* **Origin value.** Setting \(\lambda=0\) in (2.5) gives
  \(J_\beta(0)=1/\Gamma(1-\beta)\), and (2.4) gives
  \(G_{\alpha,1}(0,t)=\frac12t^{-\beta}/\Gamma(1-\beta)\), matching
  **[archive]** Proposition 6.2.
* **Heat-kernel endpoint.** At \(\beta=\frac12\) (\(\alpha=1\)), the series
  \(J_{1/2}(\lambda)=\sum_{n\ge0}(-\lambda)^n/[n!\Gamma(\frac12-\frac n2)]\)
  equals \(e^{-\lambda^2/4}/\sqrt\pi\), which agrees exactly with (0.3)
  because the first correction coefficient vanishes at \(\beta=\frac12\).
* **Second coefficient.** The deterministic script `verify.py` evaluates
  \(J_\beta(\lambda)\) from the contour integral (2.8) in the rescaled
  variable \(u\), compares \(J_\beta(\lambda)\) with the leading term of
  (2.14), and checks the first correction
  \(\frac{(\beta-2)(2\beta-1)}{24(\beta-1)}z_*^{-1}\) for
  \(\beta\in\{0.6,0.75,0.9\}\) and several \(\lambda\). It also checks the
  algebraic equivalence of (0.3) and (0.4) and the exact
  \(\beta=\frac12\) identity. The output is in `verify_output.txt`.

---

## 4. Scope, limitations, and what is not claimed

* **Settled here.** The sharp fixed-time far-field asymptotic (0.3)--(0.5)
  with explicit prefactor, explicit stretched-exponential rate \(D_\alpha\),
  explicit first relative correction, and explicit remainder order
  \(O_\alpha(z_*^{-3/2})\), plus eventual positivity of the far field
  (Corollary 1).
* **Archived input.** The Fourier representation (0.1), the bound
  \(E_\alpha(-y)=O(y^{-1})\), the threshold \(2s=d\), the value at the
  origin, and failure of compact support are archived inputs and are not
  claimed as new.
* **Not proved / not claimed.** No statement is made for
  \(\alpha\le1\) or \(\alpha\ge2\); no higher-dimensional kernel
  \(G_{\alpha,s}\) with \(d\ge2\) or \(s\ne1\) is treated; no uniformity
  in \(t\) beyond the exact dependence through \(\lambda=|x|/t^{\alpha/2}\)
  is asserted; no sharp bound on bounded intervals or global positivity is
  claimed; the second correction coefficient beyond the displayed
  \(O_\alpha(z_*^{-3/2})\) is not identified; no literature-priority claim
  is made.
