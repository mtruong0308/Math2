# Sharp Hardy inequality for the spectral Dirichlet fractional Laplacian on the half-line

**Member:** `m8`, swarm `smy53rnyl`, direction `d1` (target **P6**, Open Point 7 of Part VII of the findings volume).
**Files of this directory:** `report.md` (this file, complete proof), `sources.md` (separated archived/classical/new inputs), `verify.py`, `verify_output.txt`.

**Status.** Complete, self-contained proof of the sharp Hardy constant of the spectral Dirichlet fractional Laplacian on \((0,\infty)\). This settles Open Point 7 of Part VII of `results/fractional_pde_findings.tex` ("Spectral fractional Laplacian on a half-line ... its sharp Hardy constant is not determined here"). No literature-priority claim is made.

---

## 0. Statement of the result

For \(0<s<1\), let \(-\Delta_D\) be the Dirichlet Laplacian on \(L^2(0,\infty)\), diagonalized by the unitary sine transform
\[
(\mathcal S u)(\xi)=\sqrt{\frac{2}{\pi}}\int_0^\infty \sin(x\xi)u(x)\,dx,
\qquad
\mathcal S(-\Delta_D)u=\xi^2\mathcal S u .
\]
Let \(A_s:=(-\Delta_D)^s\), so that \(\mathcal S(A_su)(\xi)=\xi^{2s}\mathcal S u(\xi)\), and for \(u\in C_c^\infty(0,\infty)\) let
\[
\mathcal Q_s(u):=\langle u,A_su\rangle_{L^2(0,\infty)}
=\int_0^\infty \xi^{2s}\bigl|(\mathcal S u)(\xi)\bigr|^2\,d\xi .
\tag{0.1}
\]
Put
\[
C_{\mathrm{sp}}(s):=\frac{\Gamma\!\left(s+\frac12\right)^2}{\pi}\bigl(1+\sin(\pi s)\bigr).
\tag{0.2}
\]

**Theorem 1 (sharp spectral half-line Hardy inequality).** For every \(0<s<1\) and every \(u\in C_c^\infty(0,\infty)\),
\[
\boxed{\quad
\mathcal Q_s(u)\ \ge\ C_{\mathrm{sp}}(s)\int_0^\infty \frac{|u(x)|^2}{x^{2s}}\,dx .
\quad}
\tag{0.3}
\]
The constant \(C_{\mathrm{sp}}(s)\) is sharp:
\[
\inf_{0\ne u\in C_c^\infty(0,\infty)}
\frac{\mathcal Q_s(u)}{\displaystyle\int_0^\infty |u(x)|^2x^{-2s}\,dx}
= C_{\mathrm{sp}}(s).
\tag{0.4}
\]
Moreover:

1. **(Strictness and non-attainment.)** For every \(0\ne u\in C_c^\infty(0,\infty)\) inequality (0.3) is strict. Equality is not attained by any nonzero \(u\) in the closure of \(C_c^\infty(0,\infty)\) in the norm
   \[
   \|u\|_{\mathcal X_s}^2:=\mathcal Q_s(u)+\int_0^\infty |u(x)|^2x^{-2s}\,dx .
   \]
2. **(Mellin symbol.)** With the logarithmic variable \(u(x)=x^{s-1/2}\varphi(\log x)\), one has the exact identity
   \[
   \mathcal Q_s(u)=\frac{1}{2\pi}\int_{\mathbb R}a_s(\eta)\,|\widehat\varphi(\eta)|^2\,d\eta ,
   \qquad
   a_s(\eta)=\frac{1}{\pi}\left|\Gamma\!\left(s+\tfrac12+i\eta\right)\right|^2
   \bigl(\cosh(\pi\eta)+\sin(\pi s)\bigr),
   \tag{0.5}
   \]
   and \(a_s(\eta)>a_s(0)=C_{\mathrm{sp}}(s)\) for every \(\eta\ne0\).
3. **(Sharpness family.)** For any nonzero \(\psi\in C_c^\infty(\mathbb R)\), set \(\varphi_\varepsilon(t)=\varepsilon^{1/2}\psi(\varepsilon t)\) and \(u_\varepsilon(x)=x^{s-1/2}\varphi_\varepsilon(\log x)\in C_c^\infty(0,\infty)\). Then
   \[
   \lim_{\varepsilon\downarrow0}
   \frac{\mathcal Q_s(u_\varepsilon)}{\displaystyle\int_0^\infty |u_\varepsilon(x)|^2x^{-2s}\,dx}
   =C_{\mathrm{sp}}(s).
   \tag{0.6}
   \]
4. **(Comparison with the restricted half-line constant.)** The archived restricted half-line constant (Part VII of the findings volume) is
   \[
   C_+(s)=\frac{\Gamma(s+\frac12)^2}{\pi}.
   \tag{0.7}
   \]
   Hence, for every \(0<s<1\),
   \[
   \boxed{\quad C_{\mathrm{sp}}(s)=\bigl(1+\sin(\pi s)\bigr)\,C_+(s)\ >\ C_+(s).\quad}
   \tag{0.8}
   \]
   In particular at \(s=\frac12\),
   \[
   C_{\mathrm{sp}}\!\left(\tfrac12\right)=\frac{2}{\pi},
   \qquad
   C_+\!\left(\tfrac12\right)=\frac{1}{\pi}.
   \]
   Also \(C_{\mathrm{sp}}(s)\to1\) as \(s\downarrow0\) and \(C_{\mathrm{sp}}(s)\to\frac14\) as \(s\uparrow1\).

The proof occupies §§1--5. The main structural input is that the spectral form is half the full-line restricted fractional form of the odd extension; after the logarithmic change of variables its form is translation invariant and has the explicit nonnegative Mellin symbol (0.5).

---

## 1. Notation and imported facts

Throughout \(0<s<1\). We write \(x_+=\max(x,0)\) and \(\operatorname{sgn}x=1\) for \(x>0\), \(-1\) for \(x<0\). All imported statements are listed with their role in `sources.md`; the classical ones used below are:

* **(C1) Sine transform.** \(\mathcal S\) is unitary from \(L^2(0,\infty)\) onto \(L^2(0,\infty)\), \(\mathcal S^2=I\), and \(-\Delta_D\) on \(H^2(0,\infty)\cap H^1_0(0,\infty)\) is the self-adjoint operator with \(\mathcal S(-\Delta_D)u(\xi)=\xi^2\mathcal S u(\xi)\). Consequently \(A_s=(-\Delta_D)^s\), \(0<s<1\), is defined by (0.1) on its form domain.
* **(C2) Fractional Laplacian on \(\mathbb R\) in dimension one.** For \(0<s<1\), put
  \[
  c_s:=\frac{4^s\Gamma(s+\frac12)}{\sqrt\pi\,|\Gamma(-s)|}
  =\frac{s\,\Gamma(1+2s)}{\Gamma(1+s)\Gamma(1-s)}>0 .
  \tag{1.1}
  \]
  With the Fourier convention \(\widehat f(\xi)=\int_{\mathbb R}e^{-ix\xi}f(x)\,dx\), the operator \((-\Delta)^s\) with symbol \(|\xi|^{2s}\) satisfies, for \(f\in C_c^\infty(\mathbb R)\),
  \[
  \int_{\mathbb R}|\xi|^{2s}|\widehat f(\xi)|^2\,\frac{d\xi}{2\pi}
  =\frac{c_s}{2}\iint_{\mathbb R^2}\frac{(f(x)-f(y))^2}{|x-y|^{1+2s}}\,dx\,dy .
  \tag{1.2}
  \]
  (This is the standard normalisation of the restricted fractional Laplacian; at \(s=\frac12\), \(c_{1/2}=1/\pi\).)
* **(C3) Fourier transform of homogeneous functions.** For \(f_\alpha(x)=|x|^\alpha\operatorname{sgn}x\), initially with \(-1<\Re\alpha<0\),
  \[
  \widehat{f_\alpha}(\xi)
  =-2i\,\Gamma(\alpha+1)\sin\frac{\pi(\alpha+1)}{2}\,
  \operatorname{sgn}(\xi)\,|\xi|^{-\alpha-1}
  \tag{1.3}
  \]
  for \(\xi\ne0\), and both sides extend as homogeneous distributions (meromorphically in \(\alpha\)). This is obtained by splitting \(\int_{\mathbb R}e^{-ix\xi}|x|^\alpha\operatorname{sgn}x\,dx\) into \(x>0\) and \(x<0\) and using the classical integral \(\int_0^\infty x^\alpha e^{-ix\xi}\,dx=\Gamma(\alpha+1)e^{-i\operatorname{sgn}(\xi)\pi(\alpha+1)/2}|\xi|^{-\alpha-1}\).
* **(C4) Gamma identities.** \(\Gamma(z)\Gamma(1-z)=\pi/\sin(\pi z)\), \(\Gamma(z)\Gamma(z+\frac12)=2^{1-2z}\sqrt\pi\,\Gamma(2z)\), and \(|\sin(x+iy)|^2=\frac12(\cosh(2y)-\cos(2x))\).
* **(C5) Plancherel and dominated convergence** on \(\mathbb R\), and the elementary positivity \(\cosh t\ge1\ge\cos t\).

Archived input used for comparison only: Part VII of `results/fractional_pde_findings.tex` proves that the restricted fractional Laplacian \((-\Delta)^s\) on \((0,\infty)\) with zero exterior data has sharp constant \(C_+(s)=\Gamma(s+\frac12)^2/\pi\). Its Open Point 7 asks for the spectral analogue, which is Theorem 1 above.

---

## 2. The spectral form as half of an odd-extension form

For \(u\in C_c^\infty(0,\infty)\), define its **odd extension**
\[
f_u(x):=
\begin{cases}
u(x),&x>0,\\
-u(-x),&x<0,\\
0,&x=0 .
\end{cases}
\]
Then \(f_u\) is bounded, compactly supported, smooth away from \(0\), and odd. Its Fourier transform is
\[
\widehat{f_u}(\xi)=\int_0^\infty u(y)\bigl(e^{-iy\xi}-e^{iy\xi}\bigr)\,dy
=-2i\int_0^\infty \sin(y\xi)u(y)\,dy
=-i\sqrt{2\pi}\,(\mathcal S u)(\xi),\qquad \xi\in\mathbb R ,
\tag{2.1}
\]
where the last identity uses the oddness of \(\xi\mapsto\mathcal S u(\xi)\).

**Lemma 1 (odd-extension identity).** For every \(0<s<1\) and \(u\in C_c^\infty(0,\infty)\),
\[
\mathcal Q_s(u)
=\frac12\int_{\mathbb R}|\xi|^{2s}\bigl|\widehat{f_u}(\xi)\bigr|^2\,\frac{d\xi}{2\pi}
=\frac{c_s}{2}\iint_{(0,\infty)^2}
\left[
\frac{(u(x)-u(y))^2}{|x-y|^{1+2s}}
+\frac{(u(x)+u(y))^2}{(x+y)^{1+2s}}
\right]dx\,dy .
\tag{2.2}
\]

**Proof.** From (2.1), \(|\widehat{f_u}(\xi)|^2=2\pi|\mathcal S u(\xi)|^2\) for all \(\xi\), and \(\mathcal S u\) is odd, so
\[
\frac12\int_{\mathbb R}|\xi|^{2s}|\widehat{f_u}(\xi)|^2\,\frac{d\xi}{2\pi}
=\frac12\int_{\mathbb R}|\xi|^{2s}|\mathcal S u(\xi)|^2\,d\xi
=\int_0^\infty \xi^{2s}|\mathcal S u(\xi)|^2\,d\xi
=\mathcal Q_s(u).
\]
This proves the first equality in (2.2). For the second, apply (1.2) to \(f_u\). Split the double integral over \(\mathbb R^2\) into the four quadrants. On \((0,\infty)^2\) the integrand is \((u(x)-u(y))^2/|x-y|^{1+2s}\); on \((-\infty,0)^2\) the substitution \(x\mapsto -x,\ y\mapsto -y\) gives the same integral. On \((0,\infty)\times(-\infty,0)\) one has \(f_u(x)=u(x)\), \(f_u(y)=-u(-y)\), and \(|x-y|=x+(-y)\); substituting \(y\mapsto -y\) gives \(\int_{(0,\infty)^2}(u(x)+u(y))^2/(x+y)^{1+2s}\,dx\,dy\), and the fourth quadrant is equal to this. Multiplying by \(c_s/2\) gives (2.2). \(\square\)

**Remark 2.1.** The identity (2.2) shows explicitly that the spectral form is *not* the restricted half-line form with zero extension: the cross interaction contains \((u(x)+u(y))^2\), whereas the restricted zero-extension form contains \((u(x)-0)^2\) pairwise with the exterior. This is the source of the strictly larger constant in (0.8).

---

## 3. Logarithmic coordinates and the Mellin symbol

Let \(u\in C_c^\infty(0,\infty)\) and put
\[
\varphi(t):=\exp\!\left(\left(\tfrac12-s\right)t\right)u(e^t),\qquad t\in\mathbb R,
\tag{3.1}
\]
so that \(\varphi\in C_c^\infty(\mathbb R)\) and, conversely,
\[
u(x)=x^{s-1/2}\varphi(\log x),\qquad x>0 .
\tag{3.2}
\]
Then
\[
\int_0^\infty \frac{|u(x)|^2}{x^{2s}}\,dx
=\int_{\mathbb R}|\varphi(t)|^2\,dt .
\tag{3.3}
\]
For \(r\ne0\) define the even kernels
\[
\kappa_-(r):=\frac{1}{(2\sinh(|r|/2))^{1+2s}},
\qquad
\kappa_+(r):=\frac{1}{(2\cosh(r/2))^{1+2s}},
\tag{3.4}
\]
and put \(\alpha:=s-\tfrac12\).

**Lemma 2 (logarithmic form).** For \(u\in C_c^\infty(0,\infty)\) and \(\varphi\) as in (3.1),
\[
\mathcal Q_s(u)
=\frac{c_s}{2}\iint_{\mathbb R^2}
\left[
\left(e^{\alpha r}\varphi(p)^2+e^{-\alpha r}\varphi(q)^2-2\varphi(p)\varphi(q)\right)\kappa_-(r)
+\left(e^{\alpha r}\varphi(p)^2+e^{-\alpha r}\varphi(q)^2+2\varphi(p)\varphi(q)\right)\kappa_+(r)
\right]dp\,dq ,
\tag{3.5}
\]
where \(r=p-q\); equivalently, after symmetrizing the two diagonal terms,
\[
\mathcal Q_s(u)
=\frac{c_s}{2}\iint_{\mathbb R^2}
\left[
2e^{\alpha r}\bigl(\kappa_-(r)+\kappa_+(r)\bigr)\varphi(p)^2
-2\bigl(\kappa_-(r)-\kappa_+(r)\bigr)\varphi(p)\varphi(q)
\right]dp\,dq .
\tag{3.6}
\]
For real \(\eta\) define
\[
a_s(\eta):=c_s\int_{\mathbb R}
\left[
e^{\alpha r}\bigl(\kappa_-(r)+\kappa_+(r)\bigr)
-\cos(\eta r)\bigl(\kappa_-(r)-\kappa_+(r)\bigr)
\right]dr .
\tag{3.7}
\]
The integral (3.7) is absolutely convergent for every \(\eta\in\mathbb R\) and \(0<s<1\).

**Proof.** Write \(x=e^p,\ y=e^q,\ r=p-q\). One computes
\[
\frac{dx\,dy}{|x-y|^{1+2s}}
=e^{(1-2s)(p+q)/2}\frac{dp\,dq}{(2|\sinh(r/2)|)^{1+2s}},
\qquad
\frac{dx\,dy}{(x+y)^{1+2s}}
=e^{(1-2s)(p+q)/2}\frac{dp\,dq}{(2\cosh(r/2))^{1+2s}},
\]
because \(x-y=2e^{(p+q)/2}\sinh(r/2)\) and \(x+y=2e^{(p+q)/2}\cosh(r/2)\). Using \(u(e^p)=e^{(s-1/2)p}\varphi(p)\), the factors \(e^{(2s-1)(p+q)/2}\) cancel \(e^{(1-2s)(p+q)/2}\) in the diagonal terms, and the cross terms have exponent \((s-\frac12)(p+q)+(1-2s)(p+q)/2=0\). More precisely, in the first term of (2.2),
\[
e^{\alpha r}\varphi(p)^2+e^{-\alpha r}\varphi(q)^2-2\varphi(p)\varphi(q)
\]
is obtained (with \(\alpha=s-\frac12\)), and in the second term the cross sign is \(+\). This proves (3.5); swapping \(p\) and \(q\) in the terms containing \(\varphi(q)^2\) and using the evenness of \(\kappa_\pm\) gives (3.6).

For the convergence of (3.7), note first that in \(r>0\) the kernel is
\[
\kappa_-(r)=e^{-(1+2s)r/2}(1-e^{-r})^{-1-2s},
\qquad
\kappa_+(r)=e^{-(1+2s)r/2}(1+e^{-r})^{-1-2s}.
\]
Combining \(r>0\) and \(r<0\) in the integral (3.7) and using the evenness of \(\kappa_\pm\) gives
\[
a_s(\eta)=2c_s\int_0^\infty
\left[
\bigl(\cosh(\alpha r)-\cos(\eta r)\bigr)\kappa_-(r)
+\bigl(\cosh(\alpha r)+\cos(\eta r)\bigr)\kappa_+(r)
\right]dr .
\tag{3.8}
\]
Both brackets in (3.8) are nonnegative because \(\cosh\ge1\ge\cos\) and \(\cosh\ge1\ge-\cos\). Near \(r=0\),
\[
\cosh(\alpha r)-\cos(\eta r)=O(r^2),\qquad \kappa_-(r)\asymp r^{-1-2s},
\]
so the integrand is \(O(r^{1-2s})\), integrable at \(0\) since \(s<1\); the \(\kappa_+\) part is bounded. At \(r\to\infty\), \(\kappa_\pm(r)\asymp e^{-(1+2s)r/2}\) and \(\cosh(\alpha r)\asymp e^{|\alpha|r}\) with \(|\alpha|=|s-\frac12|<\frac12+s=(1+2s)/2\), so the tails decay exponentially (with rate at least \(2s\) in every case). Hence (3.7) converges absolutely. \(\square\)

**Lemma 3 (Mellin--Plancherel identity).** For every \(u\in C_c^\infty(0,\infty)\) and \(\varphi\) as in (3.1),
\[
\mathcal Q_s(u)=\frac{1}{2\pi}\int_{\mathbb R}a_s(\eta)\,|\widehat\varphi(\eta)|^2\,d\eta ,
\tag{3.9}
\]
where \(\widehat\varphi(\eta)=\int_{\mathbb R}e^{-it\eta}\varphi(t)\,dt\).

**Proof.** For \(\varepsilon>0\), replace \(\kappa_\pm\) in (3.5) by \(\kappa_\pm^{(\varepsilon)}:=\kappa_\pm\mathbf 1_{\{|r|>\varepsilon\}}\). For these integrable kernels all manipulations with Fourier transforms are legitimate. Define, in analogy with (3.7),
\[
a_s^{(\varepsilon)}(\eta):=c_s\int_{|r|>\varepsilon}
\left[
e^{\alpha r}\bigl(\kappa_-+\kappa_+\bigr)
-\cos(\eta r)\bigl(\kappa_--\kappa_+\bigr)
\right]dr .
\]
Starting from (3.6) with \(\kappa_\pm^{(\varepsilon)}\), using
\[
\varphi(p)=\frac{1}{2\pi}\int_{\mathbb R}e^{ip\eta}\widehat\varphi(\eta)\,d\eta
\]
and Plancherel, the first (diagonal) term gives
\[
c_s\int_{\mathbb R^2}e^{\alpha r}\bigl(\kappa_-^{(\varepsilon)}+\kappa_+^{(\varepsilon)}\bigr)(r)\varphi(p)^2\,dp\,dr
=\frac{c_s}{2\pi}\int_{\mathbb R}|\widehat\varphi(\eta)|^2
\left(\int_{\mathbb R}e^{\alpha r}\bigl(\kappa_-^{(\varepsilon)}+\kappa_+^{(\varepsilon)}\bigr)(r)\,dr\right)d\eta ,
\]
while the cross term gives
\[
-c_s\int_{\mathbb R^2}\bigl(\kappa_-^{(\varepsilon)}-\kappa_+^{(\varepsilon)}\bigr)(p-q)\varphi(p)\varphi(q)\,dp\,dq
=-\frac{c_s}{2\pi}\int_{\mathbb R}|\widehat\varphi(\eta)|^2
\left(\int_{\mathbb R}\cos(\eta r)\bigl(\kappa_-^{(\varepsilon)}-\kappa_+^{(\varepsilon)}\bigr)(r)\,dr\right)d\eta .
\]
Hence
\[
\mathcal Q_s^{(\varepsilon)}(u)=\frac{1}{2\pi}\int_{\mathbb R}a_s^{(\varepsilon)}(\eta)\,|\widehat\varphi(\eta)|^2\,d\eta .
\tag{3.10}
\]
Letting \(\varepsilon\downarrow0\), the left side of (3.10) tends to \(\mathcal Q_s(u)\) by (2.2) (the missing region \(|p-q|\le\varepsilon\) gives an integrable contribution \(O(\int_0^\varepsilon r^{1-2s}dr)\to0\)). For the right side, (3.8) with cutoff shows that \(0\le a_s^{(\varepsilon)}(\eta)\le a_s(\eta)\) and \(a_s^{(\varepsilon)}(\eta)\uparrow a_s(\eta)\) pointwise. Moreover, uniformly in \(\varepsilon\),
\[
0\le a_s^{(\varepsilon)}(\eta)\le C_s(1+\eta^2)
\tag{3.11}
\]
for a constant \(C_s\) independent of \(\eta,\varepsilon\). Indeed, in (3.8) one uses \(\cosh\alpha r+\cos\eta r\le\cosh\alpha r+1\) for the \(\kappa_+\)-part, while for the \(\kappa_-\)-part one has the two nonnegative pieces \(0\le\cosh\alpha r-1\le C r^2\) and \(0\le1-\cos\eta r\le\min(2,\eta^2r^2/2)\); the resulting integrals are bounded by \(C_s(1+\eta^2)\). Since \(\widehat\varphi\) is Schwartz, the dominated convergence theorem applied to (3.10) gives (3.9). \(\square\)

**Corollary 3.1 (manifestly nonnegative integral).** The change \(t=e^{-r}\) in (3.7)/(3.8) gives
\[
a_s(\eta)=c_s\int_0^1
\left[
\frac{|1+t^{\,s-\frac12+i\eta}|^2}{(1+t)^{1+2s}}
+\frac{|1-t^{\,s-\frac12+i\eta}|^2}{(1-t)^{1+2s}}
\right]dt .
\tag{3.12}
\]
In particular \(a_s(\eta)\ge0\). Formula (3.12) is used only as an independent numerical check; the analytic proof of the closed form below does not rely on it.

**Proof.** Split (3.7) into \(J_+:=\int_{\mathbb R}(e^{\alpha r}+\cos\eta r)\kappa_+(r)\,dr\) and \(J_-:=\int_{\mathbb R}(e^{\alpha r}-\cos\eta r)\kappa_-(r)\,dr\). With \(t=e^{-r}\), \(r>0\), using \(\kappa_+(r)=t^{s+1/2}(1+t)^{-1-2s}\), \(\kappa_-(r)=t^{s+1/2}(1-t)^{-1-2s}\), and evenness of the kernels, one obtains
\[
J_+=\int_0^1\frac{1+t^{2s-1}+2\cos(\eta\ln t)\,t^{s-1/2}}{(1+t)^{1+2s}}\,dt,
\qquad
J_-=\int_0^1\frac{1+t^{2s-1}-2\cos(\eta\ln t)\,t^{s-1/2}}{(1-t)^{1+2s}}\,dt .
\]
Since \(1+t^{2s-1}\pm2t^{s-1/2}\cos(\eta\ln t)=|1\pm t^{s-1/2+i\eta}|^2\), this gives (3.12). \(\square\)

---

## 4. Exact evaluation of the Mellin symbol

The aim of this section is to prove that the function \(a_s(\eta)\) of (3.7) is
\[
a_s(\eta)=\frac{1}{\pi}\left|\Gamma\!\left(s+\tfrac12+i\eta\right)\right|^2
\bigl(\cosh(\pi\eta)+\sin(\pi s)\bigr).
\tag{4.1}
\]
We first record the classical power action of the fractional Laplacian on odd homogeneous functions.

**Lemma 4 (odd power action).** Let \(0<s<1\) and let \(\alpha\in\mathbb C\) satisfy \(-1<\Re\alpha<2s\) with the exclusion of removable singularities noted below. With \(f_\alpha(x)=|x|^\alpha\operatorname{sgn}x\) (using the branch \(|x|^\alpha=e^{\alpha\ln|x|}\)), one has, as homogeneous distributions on \(\mathbb R\),
\[
(-\Delta)^s f_\alpha=C_s(\alpha)\,f_{\alpha-2s},
\qquad
C_s(\alpha):=\frac{\Gamma(\alpha+1)\sin\frac{\pi}{2}(\alpha+1)}
{\Gamma(\alpha-2s+1)\sin\frac{\pi}{2}(\alpha-2s+1)} .
\tag{4.2}
\]
The quotient is interpreted by its continuous extension at removable singularities.

**Proof.** By (C3), for \(-1<\Re\alpha<0\),
\[
\widehat{f_\alpha}(\xi)
=-2i\,\Gamma(\alpha+1)\sin\frac{\pi(\alpha+1)}{2}\,
\operatorname{sgn}(\xi)\,|\xi|^{-\alpha-1}.
\]
Multiplication by \(|\xi|^{2s}\) gives the Fourier transform of \((-\Delta)^s f_\alpha\). Comparing with the same formula with \(\alpha\) replaced by \(\alpha-2s\),
\[
\widehat{f_{\alpha-2s}}(\xi)
=-2i\,\Gamma(\alpha-2s+1)\sin\frac{\pi(\alpha-2s+1)}{2}\,
\operatorname{sgn}(\xi)\,|\xi|^{2s-\alpha-1},
\]
yields (4.2). Analytic continuation in \(\alpha\) extends the identity to the stated range. \(\square\)

Next, the odd extension identity of Lemma 1 is valid pointwise for the distributions \(f_\alpha\): the spectral operator \(A_s\) on \((0,\infty)\) satisfies, for \(x>0\),
\[
(A_su)(x)=\bigl((-\Delta)^s f_u\bigr)(x),\qquad
f_u=\text{odd extension of }u\text{ with }u(x)=x^\alpha\ (x>0).
\tag{4.3}
\]
Indeed, by (2.1) and Fourier inversion, for \(x>0\),
\[
\bigl((-\Delta)^s f_u\bigr)(x)
=\frac{1}{2\pi}\int_{\mathbb R}e^{ix\xi}|\xi|^{2s}\bigl(-2i\int_0^\infty\sin(y\xi)u(y)\,dy\bigr)\,d\xi
=\frac{2}{\pi}\int_0^\infty \sin(x\xi)\xi^{2s}
\left(\int_0^\infty\sin(y\xi)u(y)\,dy\right)d\xi
=(A_su)(x),
\]
which is the defining sine-transform formula for \(A_su\). Thus, for \(u_\alpha(x)=x^\alpha\ (x>0)\) and \(-1<\Re\alpha<2s\),
\[
(A_su_\alpha)(x)=C_s(\alpha)x^{\alpha-2s},\qquad x>0.
\tag{4.4}
\]

**Lemma 5 (evaluation of \(a_s\)).** For every \(0<s<1\) and \(\eta\in\mathbb R\),
\[
a_s(\eta)=C_s\!\left(s-\frac12+i\eta\right),
\tag{4.5}
\]
where the right side is the limit at \(s=\frac12,\eta=0\) (there it equals \(2/\pi\)). Consequently (4.1) holds.

**Proof.** Define the conjugated form operator \(L_s\) by
\[
(L_s\varphi)(t):=e^{(s+\frac12)t}\,A_s\!\left(x\mapsto x^{s-\frac12}\varphi(\log x)\right)(e^t).
\tag{4.6}
\]
The change of variables \(x=e^t\) gives, for \(\varphi\in C_c^\infty(\mathbb R)\) and \(u(x)=x^{s-1/2}\varphi(\log x)\in C_c^\infty(0,\infty)\),
\[
\int_0^\infty \overline{u(x)}(A_su)(x)\,dx
=\int_{\mathbb R}\overline{\varphi(t)}(L_s\varphi)(t)\,dt .
\tag{4.7}
\]
Hence, by (3.9), \(L_s\) is the Fourier multiplier by \(a_s(\eta)\) on \(L^2(\mathbb R)\) (on \(C_c^\infty(\mathbb R)\)); equivalently, in the distribution sense on \(\mathbb R\),
\[
L_s\varphi_\eta=a_s(\eta)\varphi_\eta,\qquad \varphi_\eta(t):=e^{i\eta t}.
\tag{4.8}
\]
Now fix \(\eta\in\mathbb R\) and set \(\alpha:=s-\frac12+i\eta\). The function \(\varphi_\eta\) corresponds under (3.2) to \(u_\alpha(x)=x^\alpha\). By (4.4) and (4.6),
\[
(L_s\varphi_\eta)(t)
=e^{(s+\frac12)t}A_su_\alpha(e^t)
=e^{(s+\frac12)t}C_s(\alpha)e^{(\alpha-2s)t}
=C_s(\alpha)e^{i\eta t},
\]
because \((s+\frac12)+(\alpha-2s)=(s+\frac12)+(s-\frac12+i\eta)-2s=i\eta\). Comparing with (4.8) gives (4.5).

It remains to simplify \(C_s(\alpha)\). Put
\[
\rho:=\alpha+1=s+\frac12+i\eta,\qquad
\beta:=\alpha-2s+1=\frac12-s+i\eta=1-\overline\rho .
\]
Using \(\Gamma(\beta)\Gamma(1-\beta)=\pi/\sin(\pi\beta)\), we have \(1/\Gamma(\beta)=\Gamma(\overline\rho)\sin(\pi\beta)/\pi\). Therefore
\[
C_s(\alpha)
=\frac{\Gamma(\rho)\Gamma(\overline\rho)}{\pi}\,
\frac{\sin(\pi\beta)\sin(\frac{\pi}{2}\rho)}{\sin(\frac{\pi}{2}\beta)}
=\frac{|\Gamma(\rho)|^2}{\pi}\cdot 2\cos\!\left(\frac{\pi\beta}{2}\right)\sin\!\left(\frac{\pi\rho}{2}\right)
\]
since \(\sin(\pi\beta)=2\sin(\frac{\pi}{2}\beta)\cos(\frac{\pi}{2}\beta)\). As \(\beta=1-\overline\rho\),
\[
\cos\!\left(\frac{\pi\beta}{2}\right)=\cos\!\left(\frac{\pi}{2}-\frac{\pi\overline\rho}{2}\right)
=\sin\!\left(\frac{\pi\overline\rho}{2}\right),
\]
so
\[
C_s(\alpha)=\frac{2}{\pi}|\Gamma(\rho)|^2
\left|\sin\!\left(\frac{\pi\rho}{2}\right)\right|^2 .
\]
Writing \(\rho=\frac12+s+i\eta\) and using
\[
\left|\sin\!\left(\frac{\pi}{2}\left(\frac12+s+i\eta\right)\right)\right|^2
=\frac12\Bigl(\cosh(\pi\eta)-\cos\bigl(\pi(\tfrac12+s)\bigr)\Bigr)
=\frac12\bigl(\cosh(\pi\eta)+\sin(\pi s)\bigr),
\]
we obtain (4.1). At \(s=\frac12,\eta=0\) we have \(\alpha=0\) and, using \(\Gamma(\alpha+1)=\alpha\Gamma(\alpha)\),
\[
C_{1/2}(0)=\lim_{\alpha\to0}
\frac{\alpha\Gamma(\alpha)\sin(\frac{\pi}{2}(\alpha+1))}
{\Gamma(\alpha)\sin(\frac{\pi}{2}\alpha)}
=\lim_{\alpha\to0}\frac{\alpha}{\sin(\pi\alpha/2)}
=\frac{2}{\pi},
\]
in agreement with (4.1). \(\square\)

---

## 5. Proof of Theorem 1

**Lower bound.** By (3.9), (3.3) and Plancherel,
\[
\mathcal Q_s(u)=\frac{1}{2\pi}\int_{\mathbb R}a_s(\eta)|\widehat\varphi(\eta)|^2\,d\eta .
\]
From (3.8) at \(\eta\) and at \(0\),
\[
a_s(\eta)-a_s(0)
=2c_s\int_0^\infty (1-\cos(\eta r))\bigl(\kappa_-(r)-\kappa_+(r)\bigr)\,dr .
\tag{5.1}
\]
For every \(r>0\), \(2\sinh(r/2)<2\cosh(r/2)\), hence \(\kappa_-(r)>\kappa_+(r)\); and \(1-\cos(\eta r)\ge0\). Thus
\[
a_s(\eta)\ge a_s(0)\qquad(\eta\in\mathbb R),
\tag{5.2}
\]
with strict inequality for \(\eta\ne0\) (since \(1-\cos(\eta r)>0\) on a set of positive measure and \(\kappa_->\kappa_+\) everywhere). By (4.1),
\[
a_s(0)=\frac{\Gamma(s+\frac12)^2}{\pi}\bigl(1+\sin(\pi s)\bigr)=C_{\mathrm{sp}}(s).
\tag{5.3}
\]
Therefore
\[
\mathcal Q_s(u)\ge a_s(0)\frac{1}{2\pi}\int_{\mathbb R}|\widehat\varphi(\eta)|^2\,d\eta
=a_s(0)\int_{\mathbb R}|\varphi(t)|^2\,dt
=C_{\mathrm{sp}}(s)\int_0^\infty\frac{|u(x)|^2}{x^{2s}}\,dx ,
\]
which is (0.3). If \(u\ne0\), then \(\varphi\ne0\) and \(\widehat\varphi\ne0\) in \(L^2\); since \(a_s(\eta)-a_s(0)>0\) for \(\eta\ne0\), equality in (0.3) would force \(\widehat\varphi=0\) a.e. off \(\{0\}\), hence \(\varphi=0\), a contradiction. This proves the strictness and the non-attainment statement (for the closure \(\mathcal X_s\), the same argument applies to the \(L^2\)-Fourier transform of the representing \(\varphi\)). \(\square\)

**Sharpness.** Let \(0\ne\psi\in C_c^\infty(\mathbb R)\) and \(\varphi_\varepsilon(t)=\varepsilon^{1/2}\psi(\varepsilon t)\), \(\varepsilon>0\). Put \(u_\varepsilon(x)=x^{s-1/2}\varphi_\varepsilon(\log x)\). Then \(u_\varepsilon\in C_c^\infty(0,\infty)\) and by (3.3)
\[
\int_0^\infty |u_\varepsilon(x)|^2x^{-2s}\,dx
=\int_{\mathbb R}|\varphi_\varepsilon(t)|^2\,dt
=\int_{\mathbb R}|\psi(t)|^2\,dt .
\]
Also \(\widehat{\varphi_\varepsilon}(\eta)=\varepsilon^{-1/2}\widehat\psi(\eta/\varepsilon)\), so by (3.9) and Plancherel,
\[
\frac{\mathcal Q_s(u_\varepsilon)}{\int_0^\infty |u_\varepsilon|^2x^{-2s}dx}
=
\frac{\displaystyle\int_{\mathbb R}a_s(\varepsilon\xi)|\widehat\psi(\xi)|^2\,d\xi}
{\displaystyle\int_{\mathbb R}|\widehat\psi(\xi)|^2\,d\xi}.
\tag{5.4}
\]
From (4.1), as \(|\eta|\to\infty\),
\[
a_s(\eta)\sim |\eta|^{2s}\qquad(|\eta|\to\infty)
\tag{5.5}
\]
because Stirling's formula gives \(|\Gamma(\frac12+s+i\eta)|^2\sim 2\pi e^{-\pi|\eta|}|\eta|^{2s}\) and \(\cosh(\pi\eta)\sim\frac12 e^{\pi|\eta|}\); in particular \(a_s(\eta)=O(|\eta|^{2s})\). Hence \(a_s(\varepsilon\xi)\le C(1+|\xi|^{2s})\). Since \(\widehat\psi\) is Schwartz, the dominating function \(C(1+|\xi|^{2s})|\widehat\psi(\xi)|^2\) is integrable; dominated convergence in (5.4) yields, using \(a_s(0)=C_{\mathrm{sp}}(s)\),
\[
\lim_{\varepsilon\downarrow0}
\frac{\mathcal Q_s(u_\varepsilon)}{\int_0^\infty |u_\varepsilon|^2x^{-2s}dx}
=a_s(0)=C_{\mathrm{sp}}(s).
\]
This proves (0.4) and (0.6). \(\square\)

**Comparison and endpoints.** Formula (4.1) at \(\eta=0\) gives
\[
C_{\mathrm{sp}}(s)=\frac{\Gamma(s+\frac12)^2}{\pi}\bigl(1+\sin(\pi s)\bigr)
=\bigl(1+\sin(\pi s)\bigr)C_+(s),
\]
where \(C_+(s)=\Gamma(s+\frac12)^2/\pi\) is the archived restricted half-line constant. Since \(0<\sin(\pi s)\le1\) for \(0<s<1\), we have \(C_{\mathrm{sp}}(s)>C_+(s)\), with equality only in the endpoint limits \(s\downarrow0\) and \(s\uparrow1\). The endpoint values follow from \(\Gamma(\frac12)^2/\pi=1\), \(\Gamma(\frac32)^2/\pi=\frac14\), and \(\sin(\pi s)\to0\). At \(s=\frac12\), \(C_{\mathrm{sp}}(\frac12)=\frac{2}{\pi}\). This completes the proof of Theorem 1. \(\square\)

**Remark 5.1 (the endpoint \(s=\frac12\)).** Formula (4.1) at \(s=\frac12\) reduces, using \(|\Gamma(1-i\eta)|^2=\pi\eta/\sinh(\pi\eta)\), to
\[
a_{1/2}(\eta)
=\frac{\eta}{\sinh(\pi\eta)}\bigl(\cosh(\pi\eta)+1\bigr)
=\eta\coth\!\left(\frac{\pi\eta}{2}\right),
\]
whose minimum is \(a_{1/2}(0)=2/\pi\). This is twice the archived restricted half-line symbol value \(a^{\mathrm{res}}_{1/2}(0)=1/\pi\), matching (0.8).

---

## 6. Numerical verification

The deterministic script `verify.py` (mpmath, 40 decimal digits) checks: the algebraic Gamma identities (1.1), the closed form (4.1) against the nonnegative integral representation (3.12) for several orders \(s\) and frequencies \(\eta\); the strict monotonicity identity (5.1); the sharpness quotient (5.4); the endpoint limits; the comparison ratio (0.8); the explicit endpoint formula at \(s=\frac12\); the power-action quotient \(C_s(\alpha)\); and an independent evaluation of the Mellin--Plancherel identity (3.9) on the test function \(u(x)=xe^{-x}\). The saved output is in `verify_output.txt`; it ends with `ALL CHECKS PASSED`.

#### Numerical checks performed

The script verifies the closed symbol (4.5) against the independent nonnegative integral (3.12), tests strict monotonicity and its integral identity (5.1), tests the Gaussian sharpness quotient, the endpoint limits and the exact comparison ratio, and independently checks the Mellin--Plancherel identity (3.9) on \(u(x)=xe^{-x}\) where both sides are evaluated analytically/numerically by two different routes.

---

## 7. Scope, limitations, and what is not claimed

* Proved here: Lemmas 1--5, Theorem 1 and its corollaries, for all \(0<s<1\). This includes the exact sharp constant (0.2), the exact Mellin symbol (0.5), strictness, non-attainment, sharpness, and the exact comparison (0.8) with the archived restricted constant.
* Not treated here: bounded intervals \((0,L)\) for \(s\ne\frac12\), higher dimensions, \(s\ge1\), magnetic/weighted variants, or existence of minimizers in larger spaces. No literature-priority claim is made.
* The result settles Open Point 7 of Part VII of the findings volume (`results/fractional_pde_findings.tex`), which listed the spectral half-line sharp Hardy constant as undetermined.
