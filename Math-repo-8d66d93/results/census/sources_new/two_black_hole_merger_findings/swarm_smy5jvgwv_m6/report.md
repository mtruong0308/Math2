# d7 — Misner equal-mass two-black-hole initial data: exact ADM mass, proper throat distance, and complete near-contact asymptotics

**Status key:** (P) proved in this report; (C) checked to high precision in `verify.py` (`verify_output.txt`); (L) classical input with source recorded in `sources.md`.

## 0. The result in one paragraph

For the one-parameter equal-mass Misner time-symmetric vacuum initial-data family on two isometric sheets joined by two minimal spheres ("throats"), parameterized by \(\beta>0\) (separation parameter) and \(a>0\) (length scale), we prove:
\[
M_{\mathrm{ADM}}(\beta,a)=4a\,S(\beta),\qquad S(\beta):=\sum_{n=1}^{\infty}\frac{1}{\sinh(n\beta)},
\]
and the exact proper distance along the axis between the two throats is
\[
L(\beta,a)=2a\bigl[1+2\beta\,T(\beta)\bigr],\qquad T(\beta):=\sum_{n=1}^{\infty}\frac{n}{\sinh(n\beta)}
=\frac{\pi^2}{4\beta^2}-\frac{1}{2\beta}+\frac{\pi^2}{2\beta^2}\sum_{k=1}^{\infty}\operatorname{sech}^2\!\left(\frac{\pi^2k}{\beta}\right),
\]
equivalently
\[
\boxed{\;L(\beta,a)=\frac{\pi^2a}{\beta}\left[1+2\sum_{k=1}^{\infty}\operatorname{sech}^2\!\left(\frac{\pi^2k}{\beta}\right)\right]\; } .
\]
As \(\beta\to0^+\) (the near-contact/strong-field end of the Misner family at fixed scale \(a\)), with \(\gamma\) Euler's constant,
\[
S(\beta)=\frac{1}{\beta}\left(\ln\frac1\beta+\gamma+\ln2\right)
+\sum_{k=1}^{N} c_k\,\beta^{2k-1}+O(\beta^{2N+1})\qquad(\text{every fixed }N\ge1),
\]
where
\[
c_k=\frac{(2^{2k-1}-1)\,B_{2k}^{\,2}}{2\,k^2\,(2k-1)!}
\qquad\left(c_1=\frac1{72},\ c_2=\frac7{43200},\ c_3=\frac{31}{3810240},\ c_4=\frac{127}{145152000},\ldots\right),
\]
and \(B_{2k}\) are Bernoulli numbers. Consequently
\[
M_{\mathrm{ADM}}(\beta,a)=\frac{4a}{\beta}\left(\ln\frac1\beta+\gamma+\ln2\right)
+\frac{a}{18}\beta+\frac{7a}{10800}\beta^3+\frac{31a}{952560}\beta^5+O(\beta^7),
\]
while \(L\) has no power corrections in \(\beta\) at all:
\[
0<L(\beta,a)-\frac{\pi^2a}{\beta}
\le \frac{\pi^2a}{\beta}\,\frac{8e^{-2\pi^2/\beta}}{1-e^{-2\pi^2/\beta}} .
\]
Therefore the scale-invariant compactness \(M_{\mathrm{ADM}}/L\) obeys
\[
\frac{M_{\mathrm{ADM}}}{L}
=\frac{4}{\pi^2}\left(\ln\frac1\beta+\gamma+\ln2+\frac{\beta^2}{72}+O(\beta^4)\right)\left(1+O(e^{-2\pi^2/\beta})\right)
\longrightarrow+\infty,
\]
and, since \(L=\pi^2 a/\beta\,(1+O(e^{-2\pi^2/\beta}))\),
\[
\beta=\exp\!\left(-\frac{\pi^2}{4}\frac{M_{\mathrm{ADM}}}{L}+\gamma+\ln2+O(\beta^2)\right).
\]
At the far end \(\beta\to\infty\) (with \(q=e^{-\beta}\)),
\[
M_{\mathrm{ADM}}=8a\,q+8a\,q^2+16a\,q^3+O(q^4),\qquad
L=2a+8a\beta q+O(\beta q^2)\longrightarrow2a,
\]
so \(M_{\mathrm{ADM}}\to0\) and \(M_{\mathrm{ADM}}/L\to0\). Both \(M_{\mathrm{ADM}}\) and \(L\) are strictly decreasing functions of \(\beta\) on \((0,\infty)\); hence at fixed \(a\), \(M_{\mathrm{ADM}}\) is a strictly increasing function of \(L\in(2a,\infty)\).

All statements are exact identities or rigorous asymptotics; `verify.py` checks the symbolic residues, the divisor identity behind the \(T\)-identity, the exact \(L\)-formulas against direct quadrature, the bispherical/image equivalence, the asymptotic coefficients and bounds, and the far-separation series at 70-digit precision.

---

## 1. Definitions: the Misner equal-mass data in bispherical form

Let \(a>0\) be a length scale and \(\beta>0\) a dimensionless separation parameter. Put
\[
u\in[-\beta,\beta],\qquad \eta\in[0,\pi],\qquad \varphi\in\mathbb R/2\pi\mathbb Z,
\]
and define the bispherical coordinate map to Euclidean \(\mathbb R^3\) by
\[
X=a\cos\varphi\,\frac{\sin\eta}{\cosh u-\cos\eta},\qquad
Y=a\sin\varphi\,\frac{\sin\eta}{\cosh u-\cos\eta},\qquad
Z=a\,\frac{\sinh u}{\cosh u-\cos\eta}. \tag{1.1}
\]
Its flat Euclidean metric is
\[
dX^2+dY^2+dZ^2=\frac{a^2}{( \cosh u-\cos\eta)^2}
\bigl(du^2+d\eta^2+\sin^2\eta\,d\varphi^2\bigr). \tag{1.2}
\]
Define
\[
\Phi(u,\eta):=\sqrt{a}\sum_{n\in\mathbb Z}
\frac{1}{\sqrt{\cosh(u+2n\beta)-\cos\eta}}, \tag{1.3}
\]
and
\[
\Psi(X,Y,Z):=a^{-1/2}\Phi(u,\eta)\sqrt{\cosh u-\cos\eta}. \tag{1.4}
\]
Then \(\Phi\) is even and \(2\beta\)-periodic in \(u\), and the induced metric on the coordinate region \(-\beta\le u\le\beta\) is
\[
g=\Phi^4\bigl(du^2+d\eta^2+\sin^2\eta\,d\varphi^2\bigr)
=\Psi^4\bigl(dX^2+dY^2+dZ^2\bigr). \tag{1.5}
\]
Two copies of this region are glued isometrically along the two boundary spheres \(u=\pm\beta\). This is the equal-mass Misner time-symmetric initial data (Misner 1960; in the compact bispherical form given by Łęski 2005, eqs. (1)–(3), with scale \(a\) restored). Its classical image-series form on one sheet in cylindrical coordinates \((\rho,\varphi,Z)\) is
\[
\Psi=1+\sum_{n=1}^{\infty}\frac{a}{\sinh(n\beta)}
\left[
\frac{1}{\sqrt{\rho^2+(Z-a\coth(n\beta))^2}}
+\frac{1}{\sqrt{\rho^2+(Z+a\coth(n\beta))^2}}
\right], \tag{1.6}
\]
which is equivalent to (1.3)–(1.4); we re-check this equivalence numerically in `verify.py` and record the classical references in `sources.md`.

The two glued minimal surfaces \(u=\pm\beta\) are the throats. The interior axis segment joining them is the fixed axis \(\eta=\pi\), where \(Z=a\tanh(u/2)\), \(|u|\le\beta\).

## 2. Exact constraint and minimality checks

Let
\[
h:=du^2+d\eta^2+\sin^2\eta\,d\varphi^2 \tag{2.1}
\]
be the product metric of \(\mathbb R\) with the unit two-sphere; it has scalar curvature \(R_h=2\) and Laplacian
\[
\Delta_h F=F_{uu}+F_{\eta\eta}+\cot\eta\,F_\eta+\frac{1}{\sin^2\eta}F_{\varphi\varphi}. \tag{2.2}
\]

**Lemma 2.1 (kernel identity).** For \(u\neq0\) and \(\eta\in\mathbb R\),
\[
K(u,\eta):=(\cosh u-\cos\eta)^{-1/2}
\quad\text{satisfies}\quad
\left(\Delta_h-\frac14\right)K=0. \tag{2.3}
\]
More generally, each summand of (1.3) satisfies (2.3) away from its singularity.

*Proof.* Direct differentiation gives
\[
\Delta_h K
=\left(\partial_u^2+\partial_\eta^2+\cot\eta\,\partial_\eta\right)
(\cosh u-\cos\eta)^{-1/2}
=\frac14(\cosh u-\cos\eta)^{-1/2}=\frac14K,
\]
as is checked symbolically in `verify.py`; hence (2.3) holds. \(\square\)

**Proposition 2.1 (vacuum constraint and minimal throats).** On the coordinate manifold \((-\beta,\beta)\times S^2\) (with the usual smooth metric at the poles \(\eta=0,\pi\)), delete the single point \((u,\eta)=(0,0)\), which is spatial infinity of each sheet; call the resulting open region \(\Omega\). Then:

1. \((\Delta_h-\frac14)\Phi=0\) on \(\Omega\), because termwise differentiation is uniformly convergent in a neighbourhood of every point of \(\Omega\).
2. The scalar curvature of \(g=\Phi^4 h\) is
   \[
   R(g)=\Phi^{-5}\bigl[-8\Delta_h\Phi+R_h\Phi\bigr]
   =-8\Phi^{-5}\left(\Delta_h-\frac14\right)\Phi=0. \tag{2.4}
   \]
   Since the extrinsic curvature is \(K_{ij}=0\) (time symmetry), this is exactly the Hamiltonian constraint of vacuum general relativity.
3. On the boundary \(u=\beta\) (and similarly \(u=-\beta\)),
   \[
   \partial_u\Phi(\beta,\eta)
   =-\frac{\sqrt a}{2}\sum_{n\in\mathbb Z}
   \frac{\sinh(\beta+2n\beta)}
        {(\cosh(\beta+2n\beta)-\cos\eta)^{3/2}}=0, \tag{2.5}
   \]
   because the terms \(n\) and \(-n-1\) are equal and opposite. Hence \(\partial_u\Phi|_{\pm\beta}=0\), so the boundary surfaces \(u=\pm\beta\) are minimal (mean curvature proportional to \(\partial_u\Phi\)), and the twofold gluing is smooth because \(\Phi(2\beta-u,\eta)=\Phi(u,\eta)\).

*Proof.* Direct substitution of (2.2) into each summand of (1.3) gives (2.3); uniform convergence follows from \(\cosh(u+2n\beta)-\cos\eta\asymp e^{2|n|\beta}\). The conformal scalar curvature formula in three dimensions is \(R(\Phi^4 h)=\Phi^{-5}(-8\Delta_h\Phi+R_h\Phi)\), with \(R_h=2\). The mean curvature of a level set \(u=\mathrm{const}\) in the metric \(\Phi^4 h\) is proportional to the normal derivative \(\partial_u\Phi\), with the normal \(n=\Phi^{-2}\partial_u\); thus (2.5) is the minimal-surface condition. \(\square\)

## 3. Exact ADM mass

**Theorem 3.1 (ADM mass).** On either asymptotic end \((u,\eta)\to(0,0)\), the Euclidean radius is
\[
R=\sqrt{X^2+Y^2+Z^2}
=a\sqrt{\frac{\cosh u+\cos\eta}{\cosh u-\cos\eta}}, \tag{3.1}
\]
so
\[
\sqrt{\cosh u-\cos\eta}=\frac{a\sqrt{\cosh u+\cos\eta}}{R}. \tag{3.2}
\]
Separating the \(n=0\) summand in (1.3)–(1.4), we have
\[
\Psi=1+\frac{a\sqrt{\cosh u+\cos\eta}}{R}
\sum_{n\in\mathbb Z\setminus\{0\}}
\frac{1}{\sqrt{\cosh(u+2n\beta)-\cos\eta}}. \tag{3.3}
\]
As \((u,\eta)\to(0,0)\),
\[
\sum_{n\ne0}\frac{1}{\sqrt{\cosh(2n\beta)-1}}
=2\sum_{n=1}^{\infty}\frac{1}{\sqrt2\,\sinh(n\beta)}
=\sqrt2\,S(\beta). \tag{3.4}
\]
Hence
\[
\Psi=1+\frac{2aS(\beta)}{R}+O(R^{-3}), \tag{3.5}
\]
and therefore the ADM mass is
\[
\boxed{\;M_{\mathrm{ADM}}(\beta,a)=4a\,S(\beta),\qquad
S(\beta)=\sum_{n=1}^{\infty}\frac{1}{\sinh(n\beta)}.\;} \tag{3.6}
\]

*Proof.* Equations (3.1)–(3.4) are direct algebra and the identity \(\cosh(2x)-1=2\sinh^2x\). Both \(S(\beta)\) and \(\cosh u+\cos\eta\) are smooth and even in \(u\) and \(\eta\) at \((0,0)\), with \(u,\eta=O(R^{-1})\), so the expansion error is \(O(R^{-3})\). For a conformally flat metric \(g=\Psi^4\delta\) with \(\Psi=1+c/R+O(R^{-2})\), the standard ADM flux calculation gives \(M_{\mathrm{ADM}}=2c\): writing \(g_{ij}=(1+4c/R+\cdots)\delta_{ij}\), the flux \((16\pi)^{-1}\lim_{R\to\infty}\oint_{S_R}(\partial_jg_{ij}-\partial_i g_{jj})n^i\,dA=2c\). Here \(c=2aS(\beta)\), giving (3.6). \(\square\)

**Corollary 3.1 (image-series check).** The image-series form (1.6) gives the same result: the coefficient of \(1/R\) is \(2a\sum_{n=1}^\infty\operatorname{csch}(n\beta)\) (two poles at \(\pm a\coth(n\beta)\), each with coefficient \(a\operatorname{csch}(n\beta)\)), so \(M_{\mathrm{ADM}}=4aS(\beta)\).

## 4. Exact proper distance between the throats

Along the axis \(\eta=\pi\) between the two throats, \(u\in[-\beta,\beta]\), the induced line element is \(\Phi(u,\pi)^2du\). Thus
\[
L(\beta,a):=\int_{-\beta}^{\beta}\Phi(u,\pi)^2\,du. \tag{4.1}
\]

**Theorem 4.1 (exact proper distance between the throats).** For all \(\beta>0\) and \(a>0\), the proper distance between the two throat spheres \(u=\pm\beta\) is
\[
\boxed{\;L(\beta,a)=\frac{\pi^2 a}{\beta}
\left[1+2\sum_{k=1}^{\infty}\operatorname{sech}^2\!\left(\frac{\pi^2k}{\beta}\right)\right].\;} \tag{4.2}
\]
It is realized by the axis segment \(\eta=\pi\), \(\varphi=\mathrm{const}\).

*Proof.* At \(\eta=\pi\), \(\cos\eta=-1\) and \(\cosh x+1=2\cosh^2(x/2)\), so (1.3) becomes
\[
\Phi(u,\pi)=\sqrt{\frac a2}\,f(u),\qquad
f(u):=\sum_{n\in\mathbb Z}\operatorname{sech}\!\left(\frac{u+2n\beta}{2}\right). \tag{4.3}
\]
The function \(f\) is \(2\beta\)-periodic. Its Fourier coefficients are, with frequency \(\pi k/\beta\),
\[
c_k=\frac1{2\beta}\int_{-\beta}^{\beta}f(u)e^{-i\pi ku/\beta}\,du
=\frac1{2\beta}\int_{-\infty}^{\infty}\operatorname{sech}(u/2)e^{-i\pi ku/\beta}\,du
=\frac{\pi}{\beta}\operatorname{sech}\!\left(\frac{\pi^2k}{\beta}\right), \tag{4.4}
\]
where the periodization and the standard Fourier transform
\(\int_{-\infty}^{\infty}\operatorname{sech}(u/2)e^{-i\omega u}du
=2\pi\operatorname{sech}(\pi\omega)\)
were used. By Parseval,
\[
\int_{-\beta}^{\beta}|f|^2\,du
=2\beta\sum_{k\in\mathbb Z}|c_k|^2
=\frac{2\pi^2}{\beta}\sum_{k\in\mathbb Z}\operatorname{sech}^2\!\left(\frac{\pi^2k}{\beta}\right). \tag{4.5}
\]
Since \(\Phi(u,\pi)^2=\frac a2 f(u)^2\), multiplying (4.5) by \(a/2\) gives
\(L=\pi^2a/\beta\sum_{k\in\mathbb Z}\operatorname{sech}^2(\pi^2k/\beta)\), which is (4.2) because \(\operatorname{sech}^2(0)=1\) and the summand is even in \(k\).

Minimality of this distance: for every fixed \(u\in[-\beta,\beta]\), \(\cos\eta\ge-1\) gives \(\cosh(u+2n\beta)-\cos\eta\le\cosh(u+2n\beta)+1\) for every \(n\), hence \(\Phi(u,\eta)\ge\Phi(u,\pi)\) term by term. Any curve joining the two boundary spheres \(u=-\beta\) and \(u=\beta\) must change \(u\) from \(-\beta\) to \(\beta\), and its length is
\[
\int \Phi^2\sqrt{du^2+d\eta^2+\sin^2\eta\,d\varphi^2}
\ge\int_{-\beta}^{\beta}\Phi(u,\pi)^2\,du=L(\beta,a),
\]
with equality precisely for the axis segment \(\eta=\pi\), \(d\varphi=0\). Thus (4.2) is the true minimal proper distance between the throats. \(\square\)

**Lemma 4.1 (Lambert/Eisenstein identity for \(T\)).** For every \(\beta>0\),
\[
T(\beta):=\sum_{n=1}^{\infty}\frac{n}{\sinh(n\beta)}
=\frac{\pi^2}{4\beta^2}-\frac{1}{2\beta}
+\frac{\pi^2}{2\beta^2}\sum_{k=1}^{\infty}\operatorname{sech}^2\!\left(\frac{\pi^2k}{\beta}\right). \tag{4.6}
\]

*Proof.* Put \(q=e^{-\beta}\) and \(\tau=i\beta/(2\pi)\), so \(q=e^{2\pi i\tau}\). Let \(\sigma_1(N)=\sum_{d\mid N}d\) and \(A(\beta):=\sum_{N=1}^\infty\sigma_1(N)e^{-N\beta}=\sum_{n=1}^\infty n/(e^{n\beta}-1)\). Since
\[
n\operatorname{csch}(n\beta)=\frac{2nq^n}{1-q^{2n}}
=2n\left(\frac{q^n}{1-q^n}-\frac{q^{2n}}{1-q^{2n}}\right),
\]
we have \(T(\beta)=2[A(\beta)-A(2\beta)]\). The standard \(E_2\) expansion \(E_2(\tau)=1-24\sum_{N\ge1}\sigma_1(N)e^{2\pi iN\tau}\) gives
\[
T(\beta)=\frac{E_2(2\tau)-E_2(\tau)}{12}. \tag{4.7}
\]
The classical quasimodular transformation \(E_2(-1/\tau)=\tau^2E_2(\tau)+6\tau/(\pi i)\) applied to \(\tau=i\beta/(2\pi)\) and to \(2\tau=i\beta/\pi\) yields
\[
E_2(\tau)=\frac{12}{\beta}-\frac{4\pi^2}{\beta^2}E_2\!\left(\frac{2\pi i}{\beta}\right),\qquad
E_2(2\tau)=\frac{6}{\beta}-\frac{\pi^2}{\beta^2}E_2\!\left(\frac{\pi i}{\beta}\right). \tag{4.8}
\]
Inserting (4.8) in (4.7), with \(Q:=e^{-2\pi^2/\beta}\),
\[
T(\beta)=\frac{\pi^2}{4\beta^2}-\frac{1}{2\beta}
+\frac{2\pi^2}{\beta^2}\sum_{N=1}^{\infty}\sigma_1(N)\bigl(Q^N-4Q^{2N}\bigr). \tag{4.9}
\]
Now expand \(\operatorname{sech}^2 x=4\sum_{m\ge1}(-1)^{m-1}m e^{-2mx}\). With \(x=\pi^2k/\beta\), summing over \(k\ge1\) gives
\[
\sum_{k=1}^{\infty}\operatorname{sech}^2\!\left(\frac{\pi^2k}{\beta}\right)
=4\sum_{N=1}^{\infty}\left[\sum_{d\mid N}(-1)^{d-1}d\right]Q^N. \tag{4.10}
\]
The divisor identity
\[
\sum_{d\mid N}(-1)^{d-1}d=\sigma_1(N)-4\sigma_1(N/2) \tag{4.11}
\]
(with \(\sigma_1(N/2):=0\) for odd \(N\)) follows by writing \(N=2^r m\), \(m\) odd: the left side equals \(\sigma_1(m)-\sum_{j=1}^{r}2^j\sigma_1(m)=(3-2^{r+1})\sigma_1(m)\), and the right side equals \((2^{r+1}-1)\sigma_1(m)-4(2^r-1)\sigma_1(m)=(3-2^{r+1})\sigma_1(m)\). Comparing (4.9)–(4.11) proves (4.6). \(\square\)

**Corollary 4.1 (classical form of the length).** Combining (4.2) and (4.6),
\[
\boxed{\;L(\beta,a)=2a\bigl[1+2\beta T(\beta)\bigr]
=2a\left[1+2\beta\sum_{n=1}^{\infty}\frac{n}{\sinh(n\beta)}\right].\;} \tag{4.12}
\]
For \(a=1\) this is the Misner/Anninos–Hobill–Seidel–Smarr–Suen formula quoted in `sources.md`; we have given a self-contained proof of it in (4.2)–(4.11).

## 5. Near-contact asymptotics (\(\beta\to0^+\))

**Theorem 5.1 (all-order asymptotic expansion of \(S\)).** For every fixed \(N\ge1\), as \(\beta\to0^+\),
\[
\boxed{\;S(\beta)=\frac1\beta\left(\ln\frac1\beta+\gamma+\ln2\right)
+\sum_{k=1}^{N}c_k\,\beta^{2k-1}+O(\beta^{2N+1}),\;}
\qquad
c_k=\frac{(2^{2k-1}-1)B_{2k}^{\,2}}{2k^2(2k-1)!}. \tag{5.1}
\]
In particular
\[
S(\beta)=\frac1\beta\left(\ln\frac1\beta+\gamma+\ln2\right)
+\frac{\beta}{72}+\frac{7\beta^3}{43200}
+\frac{31\beta^5}{3810240}+\frac{127\beta^7}{145152000}+O(\beta^9). \tag{5.2}
\]

*Proof.* For \(\operatorname{Re}s>1\), the Mellin transform of \(\operatorname{csch}\) is
\[
\int_0^\infty x^{s-1}\operatorname{csch}x\,dx
=2\Gamma(s)(1-2^{-s})\zeta(s), \tag{5.3}
\]
because \(\operatorname{csch}x=2\sum_{j=0}^\infty e^{-(2j+1)x}\) and \(\sum_{j\ge0}(2j+1)^{-s}=(1-2^{-s})\zeta(s)\). Hence, for \(c>1\),
\[
S(\beta)=\frac{1}{2\pi i}\int_{c-i\infty}^{c+i\infty}
2\Gamma(s)(1-2^{-s})\zeta(s)^2\,\beta^{-s}\,ds. \tag{5.4}
\]
The integrand has a double pole at \(s=1\) and simple poles at \(s=-(2k-1)\), \(k=1,2,\ldots\); there is no pole at \(s=0\) (the factor \(1-2^{-s}\) cancels the \(\Gamma\)-pole) and no pole at negative even integers (the double zero of \(\zeta(s)^2\) cancels the \(\Gamma\)-pole).

At \(s=1\), write \(s=1+\varepsilon\):
\[
2(1-2^{-s})=1+(\ln2)\varepsilon+O(\varepsilon^2),\quad
\Gamma(1+\varepsilon)=1-\gamma\varepsilon+O(\varepsilon^2),\quad
\zeta(1+\varepsilon)^2=\varepsilon^{-2}+2\gamma\varepsilon^{-1}+O(1),
\]
so the residue of the integrand at \(s=1\) is
\[
\frac1\beta\left(\ln\frac1\beta+\gamma+\ln2\right). \tag{5.5}
\]
At \(s=-(2k-1)\), using \(\Gamma(-n)\operatorname{Res}=(-1)^n/n!\) and \(\zeta(-n)=(-1)^nB_{n+1}/(n+1)\) for \(n\) odd, the residue is
\[
\frac{(2^{2k-1}-1)B_{2k}^{\,2}}{2k^2(2k-1)!}\,\beta^{2k-1}. \tag{5.6}
\]
To justify the remainder, fix \(N\ge1\) and shift the contour to the vertical line \(\operatorname{Re}s=-2N-\tfrac52\), crossing only the poles at \(s=1\) and \(s=-(2k-1)\), \(1\le k\le N+1\). The standard bounds \(|\Gamma(\sigma+it)|\ll |t|^{\sigma-1/2}e^{-\pi|t|/2}\) and \(|\zeta(\sigma+it)|\ll |t|^M\) make the resulting integral \(O(\beta^{2N+5/2})\); retaining the \(k=N+1\) term and subtracting the terms \(k\le N\) gives \(O(\beta^{2N+1})\). \(\square\)

**Theorem 5.2 (exact \(L\) remainder bound).** For every \(\beta>0\),
\[
0<L(\beta,a)-\frac{\pi^2a}{\beta}
=\frac{2\pi^2a}{\beta}\sum_{k=1}^{\infty}\operatorname{sech}^2\!\left(\frac{\pi^2k}{\beta}\right)
\le \frac{\pi^2a}{\beta}\,
\frac{8e^{-2\pi^2/\beta}}{1-e^{-2\pi^2/\beta}}. \tag{5.7}
\]
In particular, as \(\beta\to0^+\),
\[
L(\beta,a)=\frac{\pi^2a}{\beta}\left(1+O(e^{-2\pi^2/\beta})\right). \tag{5.8}
\]

*Proof.* The first equality is (4.2). Since \(\operatorname{sech}x\le2e^{-x}\) for \(x\ge0\), \(\operatorname{sech}^2(\pi^2k/\beta)\le4e^{-2\pi^2k/\beta}\); summing the geometric series gives the stated bound. \(\square\)

**Corollary 5.1 (ADM mass expansion and compactness).** With \(M_{\mathrm{ADM}}=4aS\) from (3.6),
\[
M_{\mathrm{ADM}}(\beta,a)=\frac{4a}{\beta}\left(\ln\frac1\beta+\gamma+\ln2\right)
+\frac{a}{18}\beta+\frac{7a}{10800}\beta^3+\frac{31a}{952560}\beta^5+O(\beta^7) \tag{5.9}
\]
and
\[
\frac{M_{\mathrm{ADM}}}{L}
=\frac4{\pi^2}\left(\ln\frac1\beta+\gamma+\ln2+\frac{\beta^2}{72}
+\frac{7\beta^4}{43200}+O(\beta^6)\right)\left(1+O(e^{-2\pi^2/\beta})\right). \tag{5.10}
\]
Thus
\[
\lim_{\beta\to0^+}\frac{L}{M_{\mathrm{ADM}}}=0,\qquad
\lim_{\beta\to0^+}\frac{M_{\mathrm{ADM}}}{L}=+\infty,
\]
and
\[
-\ln\beta=\frac{\pi^2}{4}\frac{M_{\mathrm{ADM}}}{L}-\gamma-\ln2+O(\beta^2). \tag{5.11}
\]

*Proof.* Insert (5.2) in \(4aS\), using \(4c_1=1/18\), \(4c_2=7/10800\), \(4c_3=31/952560\), and divide by (4.2). Equation (5.11) is the logarithm of (5.10). \(\square\)

**Corollary 5.2 (large proper separation at fixed scale).** Since \(L/a\to\infty\) and \(\beta=\pi^2a/L\,(1+O(e^{-2L/a}))\),
\[
\boxed{\;
\frac{M_{\mathrm{ADM}}}{L}
=\frac4{\pi^2}\left[
\ln\frac{L}{a}+\gamma+\ln2-2\ln\pi
+\frac{\pi^4a^2}{72L^2}
+\frac{7\pi^8a^4}{43200L^4}
+O\!\left(\frac{a^6}{L^6}\right)
\right]+O\!\left(\ln\frac{L}{a}\,e^{-2L/a}\right).
\;} \tag{5.12}
\]
Equivalently,
\[
M_{\mathrm{ADM}}(L,a)=\frac{4L}{\pi^2}\left[
\ln\frac{L}{a}+\gamma+\ln2-2\ln\pi
+\frac{\pi^4a^2}{72L^2}+O\!\left(\frac{a^4}{L^4}\right)
\right]+O\!\left(L\ln\frac{L}{a}\,e^{-2L/a}\right).
\]
*Proof.* Substitute \(\beta=\pi^2a/L(1+O(e^{-2\pi^2/\beta}))=\pi^2a/L(1+O(e^{-2L/a}))\) in (5.10); \(\ln(1/\beta)=\ln(L/a)-2\ln\pi+O(e^{-2L/a})\) and \(\beta^{2j}=\pi^{4j}a^{2j}/L^{2j}(1+O(e^{-2L/a}))\). \(\square\)

*Interpretation for near-merger compactness.* At fixed scale \(a\), \(\beta\to0^+\) drives both \(M_{\mathrm{ADM}}\) and \(L\) to infinity, with \(M_{\mathrm{ADM}}/L\to\infty\). If instead one rescales \(a\) (which multiplies both \(M_{\mathrm{ADM}}\) and \(L\) by the same factor) to hold \(M_{\mathrm{ADM}}\) fixed while taking \(\beta\to0^+\), then (5.10)–(5.11) give the invariant near-contact statement
\[
\frac{L}{M_{\mathrm{ADM}}}\sim\frac{\pi^2}{4\ln(1/\beta)}\longrightarrow0,
\]
i.e. the proper separation of the two throats becomes small compared with the ADM mass, logarithmically slowly in the Misner parameter.

## 6. Far-separation expansion and monotonicity

**Proposition 6.1 (far-separation \(q\)-series).** Let \(q=e^{-\beta}\). Then, exactly,
\[
S(\beta)=2\sum_{N=1}^{\infty}\rho(N)\,q^N,\qquad
T(\beta)=2\sum_{N=1}^{\infty}\tau(N)\,q^N, \tag{6.1}
\]
where \(\rho(N)=\#\{d\mid N:\ d\text{ odd}\}\), and
\(\tau(N)=\sum_{n\mid N,\ N/n\text{ odd}}n=N\sum_{d\mid N,\ d\text{ odd}}d^{-1}\).
Consequently, as \(\beta\to\infty\),
\[
M_{\mathrm{ADM}}=8a\,q+8a\,q^2+16a\,q^3+O(q^4)\to0, \tag{6.2}
\]
\[
L=2a+8a\beta\,q+O(\beta q^2)\to2a, \tag{6.3}
\]
and
\[
\frac{M_{\mathrm{ADM}}}{L}=4e^{-\beta}\bigl(1+O(\beta e^{-\beta})\bigr)\to0. \tag{6.4}
\]

*Proof.* Expand \(\operatorname{csch}(n\beta)=2\sum_{j\ge0}e^{-(2j+1)n\beta}\) and collect the coefficient of \(q^N=e^{-N\beta}\). For \(S\), the coefficient is \(2\rho(N)\); for \(T\), it is \(2\sum_{n\mid N,\ N/n\text{ odd}}n=2\tau(N)\). Equations (6.2)–(6.4) follow from \(T(\beta)=2q+O(q^2)\) and \(S(\beta)=2q+O(q^2)\). \(\square\)

**Remark 6.1 (Brill–Lindquist far-separation correspondence).** In the image series (1.6), the leading \(n=1\) term is exactly the Brill–Lindquist conformal factor of two equal punctures of bare mass \(m_{\mathrm{BL}}=2a\operatorname{csch}\beta\) at \(Z=\pm a\coth\beta\):
\[
\Psi_{\mathrm{BL}}=1+\frac{m_{\mathrm{BL}}}{2}\left(\frac{1}{|\mathbf R-a\coth\beta\,\mathbf e_z|}
+\frac{1}{|\mathbf R+a\coth\beta\,\mathbf e_z|}\right).
\]
The \(n\ge2\) image coefficients are \(a\operatorname{csch}(n\beta)=O(e^{-2\beta})\). Thus, uniformly on compact sets away from the puncture neighbourhoods, \(\Psi=\Psi_{\mathrm{BL}}+O(e^{-2\beta})\), and
\[
M_{\mathrm{ADM}}=2m_{\mathrm{BL}}+8a\,e^{-2\beta}+O(e^{-3\beta})
=4a\operatorname{csch}\beta+8a\,e^{-2\beta}+O(e^{-3\beta}),
\]
where \(2m_{\mathrm{BL}}\) is the Brill–Lindquist ADM mass; the \(O(e^{-2\beta})\) remainder is the image-interaction correction. The two families have different spatial topologies, so this is an asymptotic far-separation comparison, not an equality.

**Proposition 6.2 (strict monotonicity).** \(M_{\mathrm{ADM}}(\beta,a)\) and \(L(\beta,a)\) are strictly decreasing in \(\beta\in(0,\infty)\); hence at fixed \(a\), \(M_{\mathrm{ADM}}\) is strictly increasing as a function of \(L\in(2a,\infty)\), with \(\lim_{L\to2a^+}M_{\mathrm{ADM}}=0\) and \(\lim_{L\to\infty}M_{\mathrm{ADM}}=\infty\).

*Proof.* From (6.1), \(S'(\beta)=-2\sum_{N\ge1}N\rho(N)e^{-N\beta}<0\). For \(L\),
\[
L=2a\bigl[1+2\beta T(\beta)\bigr],\qquad
L'(\beta)=4a\bigl[T(\beta)+\beta T'(\beta)\bigr]
=-4a\sum_{n=1}^{\infty}n\,\operatorname{csch}(n\beta)
\bigl[n\beta\coth(n\beta)-1\bigr]<0, \tag{6.5}
\]
because \(x\coth x>1\) for all \(x>0\). (Indeed \(\frac{d}{dx}(x\coth x-1)= (\sinh x\cosh x-x)/\sinh^2x>0\) for \(x>0\), and the limit at \(0\) is \(1\).) The limits follow from (5.8), (5.9), and (6.2)–(6.3). \(\square\)

## 7. Scope, limitations, and separation of inputs

**Archived inputs (not re-proved here).** We read `results/gr_findings/d1_two_rod/report.md`, including its conventions and its "Scope"/"Limitations"/"Not claimed" ledger. That report concerns the static Israel–Khan/Bach–Weyl two-rod vacuum family, its strut, horizon areas and thermodynamics; it explicitly does not treat time-symmetric initial data of Misner type. Our result uses none of its formulas; it is a distinct constraint-side direction (candidate 6). We also did not modify `results/` or any other member's directory.

**Classical/literature inputs (L).** The equal-mass Misner data itself, its bispherical compact form (1.3)–(1.5), the image-series form (1.6), and the expanded ADM-mass/length formulas (3.6), (4.12) are classical; precise references are in `sources.md`. The additional classical tools used in proofs are the Legendre/Poisson kernel expansion, the Fourier transform of \(\operatorname{sech}\), Parseval's identity, Mellin inversion with standard growth estimates for \(\Gamma\) and \(\zeta\), Bernoulli/zeta special values, and the quasimodular transformation of \(E_2\). No literature-priority claim is made for any formula.

**New material (P+C).** Within this direction we prove and/or put in closed form:
1. the Parseval representation (4.2) of the proper throat distance \(L\) and the exact exponential bound (5.7);
2. the self-contained proof (Lemma 4.1) of the Lambert/Eisenstein identity for \(T(\beta)\), hence of the classical length formula (4.12);
3. the all-order near-contact expansion (5.1)–(5.2) of \(S\), hence of the ADM mass, with explicit Bernoulli coefficients and a contour remainder;
4. the compactness asymptotics (5.10)–(5.12), including the exponential relation between \(\beta\) and \(M_{\mathrm{ADM}}/L\);
5. the exact far-separation \(q\)-series and the global strict monotonicity of \(M_{\mathrm{ADM}}\) and \(L\).

**What is not claimed.** We do not claim a dynamical merger, gravitational radiation, or a numerical-relativity evolution; the data are time-symmetric and momentarily static. We do not compute the individual throat areas, irreducible masses, or a numerical "binding energy" beyond the exact ADM mass and proper separation \(L\) (the present narrow slice stops at \(M_{\mathrm{ADM}}\) and \(L\)); we make no claim about the location/shape of a common outer apparent horizon. The high-precision checks are deterministic numerical corroboration of exact identities proved in the text, not interval-arithmetic certificates. We make no literature-priority claim: Misner data and its basic mass/length formulas are classical, and our contribution is the self-contained exact analysis and complete asymptotic expansion above.

## 8. Verification and reproducibility

`verify.py` (Python 3, sympy and mpmath, no network) prints all checks and ends with `ALL CHECKS PASSED`; the saved deterministic output is `verify_output.txt`. It verifies:
- the kernel equation \((\Delta_h-\frac14)K=0\) symbolically;
- the termwise Neumann cancellation at \(u=\beta\);
- the residues \(c_k\) against the Bernoulli formula for \(k=1,\ldots,5\);
- the divisor identity (4.11) for \(N\le120\);
- the \(T\)-identity (4.6), the two exact \(L\)-formulas (4.2)/(4.12), the \(E_2\) modular transformation, and direct quadrature of \(\int_{-\beta}^{\beta}\Phi(u,\pi)^2du\) at 70-digit precision;
- the equality of the bispherical and image conformal factors at three interior points and the ADM \(1/R\) coefficient;
- the near-contact expansion of \(S\) at \(\beta=0.1,0.05,0.02\), the exponential bound (5.7), and the compactness/inverse formulas;
- the far-separation \(q\)-series at \(\beta=4,5\), and the monotonicity/limit statements.

Byte-identical reruns were checked locally.
