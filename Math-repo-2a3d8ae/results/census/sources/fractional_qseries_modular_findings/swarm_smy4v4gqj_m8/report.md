# Conformal fractional GJMS operators on round spheres: exact spectra, zeta determinants, heat traces and fractional Green kernels

*Member m8, swarm smy4v4gqj (direction P7/d7).*

## 0. Summary of results

Let \(S^n\subset\mathbb R^{n+1}\) be the unit round sphere, \(n\ge2\), and let \(P_{2\gamma}\) (\(0<\gamma<n/2\)) denote the conformal fractional GJMS operator on \(S^n\). Its restriction to spherical harmonics of degree \(l\) is a scalar \(\lambda_{\gamma,l}\). We prove the following exact statements.

1. **The order-one conformal fractional Laplacian.** At \(\gamma=\tfrac12\),
   \[
   P_1=\sqrt{-\Delta_{S^n}+\frac{(n-1)^2}{4}},\qquad
   P_1Y_{l,m}=\Bigl(l+\frac{n-1}{2}\Bigr)Y_{l,m}.
   \]
   It is the order-one conformal fractional Laplacian (the normalized scattering / Dirichlet-to-Neumann operator associated with the hyperbolic ball in the Graham--Zworski normalization) and satisfies the stereographic identity
   \[
   P_1^{S^n}f=\Omega^{-\frac{n+1}{2}}(-\Delta_{\mathbb R^n})^{1/2}
   \bigl(\Omega^{\frac{n-1}{2}}f\bigr),\qquad
   \Omega(x)=\frac{2}{1+|x|^2}.
   \]
2. **Exact heat trace.** For every \(t>0\),
   \[
   K_n(t):=\operatorname{Tr} e^{-tP_1}
   =e^{-(n-1)t/2}\frac{1+e^{-t}}{(1-e^{-t})^n}
   =2^{1-n}\frac{\cosh(t/2)}{\sinh^n(t/2)}.
   \]
   Its Laurent expansion at \(t=0\) contains only powers \(t^{-n},t^{-n+2},t^{-n+4},\ldots\), starts with \(2t^{-n}\), and its constant term is the spectral zeta value \(\zeta_n(0)\).
3. **Exact spectral zeta and determinants.** With \(a=(n-1)/2\), \(d_l=\dim\mathcal H_l(S^n)\),
   \[
   \zeta_n(s):=\sum_{l=0}^{\infty}d_l\Bigl(l+a\Bigr)^{-s}
   \]
   has meromorphic continuation given by a finite Hurwitz-zeta combination:
   \[
   \zeta_n(s)=\sum_{r=0}^{n-1}C_{n,r}\,\zeta_H(s-r,a),
   \qquad
   P_n(m):=\frac{2m}{(n-1)!}\prod_{j=1}^{n-2}\Bigl(m+j-\frac{n-1}{2}\Bigr)
   =\sum_{r=0}^{n-1}C_{n,r}m^r,
   \]
   where the empty product for \(n=2\) is \(1\). In particular \(\zeta_n(0)=0\) for \(n\) odd, and for \(n\) even
   \[
   \zeta_n(0)=-\sum_{r=0}^{n-1}\frac{C_{n,r}}{r+1}B_{r+1}\Bigl(\frac{n-1}{2}\Bigr)
   =2^{1-n}[u^n]\frac{\cosh u}{(\sinh u/u)^n}.
   \]
   For example \(\zeta_2(0)=\tfrac1{12}\), \(\zeta_4(0)=-\tfrac{17}{2880}\), \(\zeta_6(0)=\tfrac{367}{483840}\), \(\zeta_8(0)=-\tfrac{27859}{232243200}\). The zeta-regularized determinant is
   \[
   \det\nolimits_\zeta P_1=\exp\Bigl(-\sum_{r=0}^{n-1}C_{n,r}\zeta_H'(-r,a)\Bigr),
   \]
   with the explicit values
   \[
   \det\nolimits_\zeta P_1(S^2)=2^{1/12}e^{\zeta_{\mathbb R}'(-1)},\qquad
   \det\nolimits_\zeta P_1(S^3)=e^{\zeta_{\mathbb R}(3)/(4\pi^2)},
   \]
   \[
   \det\nolimits_\zeta P_1(S^4)
   =2^{-11/2880}\exp\Bigl(\frac7{24}\zeta_{\mathbb R}'(-3)-\frac1{24}\zeta_{\mathbb R}'(-1)\Bigr).
   \]
4. **Fractional Green kernel.** As a spectral/distribution kernel,
   \[
   G_n(x,y)=\sum_{l=0}^{\infty}\frac1{l+a}\sum_{m=1}^{d_l}Y_{l,m}(x)\overline{Y_{l,m}(y)}
   =\frac{1}{a\,|S^n|}\,|x-y|^{-(n-1)}
   =\frac{\Gamma((n+1)/2)}{(n-1)\pi^{(n+1)/2}}\,|x-y|^{-(n-1)}.
   \]
   Thus \(P_1G_n(\cdot,y)=\delta_y\), and \(\int_{S^n}G_n(x,y)\,d\sigma(y)=\frac1a=\frac2{n-1}\). For \(n=2\) this is the ordinary kernel \(\frac1{2\pi}|x-y|^{-1}\).
5. **General fractional Weyl law.** For every \(0<\gamma<n/2\),
   \[
   \lambda_{\gamma,l}=l^{2\gamma}\Bigl(1+\frac{\gamma(n-1)}{l}+O(l^{-2})\Bigr),
   \]
   the spectral zeta \(\zeta_{n,\gamma}(s)=\sum_l d_l\lambda_{\gamma,l}^{-s}\) has a simple pole at \(s_0=n/(2\gamma)\) with residue \(1/(\gamma(n-1)!)\), and as \(t\downarrow0\)
   \[
   \operatorname{Tr}e^{-tP_{2\gamma}}
   =\frac{\Gamma(n/(2\gamma))}{\gamma(n-1)!}\,t^{-n/(2\gamma)}
   +O\!\left(t^{-(n-1)/(2\gamma)}\right).
   \]
6. **Exact Weyl-scaling of the determinant.** If the round metric is scaled by \(R^2\), the eigenvalues of \(P_1\) are multiplied by \(R^{-1}\), and
   \[
   \det\nolimits_\zeta P_{1,R^2g_{S^n}}=R^{-\zeta_n(0)}\det\nolimits_\zeta P_{1,g_{S^n}}.
   \]
   Hence the determinant is scale invariant in odd dimensions, while in even dimensions it has the exact scaling anomaly \(R^{-\zeta_n(0)}\).

The proofs of Theorems 2–4 and 5 and of the corollary are self-contained given standard special-function identities; the only geometric input is the standard spectral theorem for fractional GJMS operators on the round sphere (Import Fact A below), which is explicitly identified. Everything quoted symbolically or numerically is checked in `verify.py`.

---

## 1. Definitions and imported standard facts

### 1.1 The round sphere

Let \(S^n=\{X\in\mathbb R^{n+1}:|X|=1\}\) with the round metric induced from \(\mathbb R^{n+1}\). We use the nonnegative Laplace--Beltrami operator \(-\Delta_{S^n}\). It has eigenvalues
\[
l(l+n-1),\qquad l=0,1,2,\ldots,
\]
on the space \(\mathcal H_l(S^n)\) of spherical harmonics of degree \(l\). The standard dimension formula is
\[
d_l:=\dim\mathcal H_l(S^n)=\binom{l+n}{n}-\binom{l+n-2}{n}
=\frac{(2l+n-1)\,(l+n-2)!}{l!\,(n-1)!}. \tag{1.1}
\]
We write \(|S^n|=\dfrac{2\pi^{(n+1)/2}}{\Gamma((n+1)/2)}\) for its area and set
\[
a:=\frac{n-1}{2}. \tag{1.2}
\]
Since \(n\ge2\), we have \(a>0\).

### 1.2 Fractional GJMS operators: the imported spectral input

For \(0<\gamma<n/2\), the fractional GJMS operator \(P_{2\gamma}\) is the conformally covariant pseudodifferential operator of order \(2\gamma\) with principal symbol \(|\xi|^{2\gamma}\) associated with the Poincaré--Einstein ball and introduced by Graham--Zworski [GW03] via the scattering operator; equivalently it is a normalized/generalized Dirichlet-to-Neumann operator (see also [Juhl13], [CC16], [CG11]). At integer \(\gamma\), \(P_{2\gamma}\) is the classical GJMS operator. The following standard spectral statement is **imported** (see in particular [GW03], [Juhl13], and the explicit formula in [CS24]):

> **Imported Fact A (spectrum on the round sphere).** For \(0<\gamma<n/2\), the operator \(P_{2\gamma}\) on \((S^n,g_{S^n})\) preserves each \(\mathcal H_l(S^n)\) and acts there by the scalar
> \[
> \lambda_{\gamma,l}=\frac{\Gamma\bigl(l+\frac n2+\gamma\bigr)}
> {\Gamma\bigl(l+\frac n2-\gamma\bigr)}. \tag{1.3}
> \]
> Equivalently, \(P_{2\gamma}\) is diagonal in the spherical-harmonic basis with eigenvalues (1.3) and multiplicities \(d_l\) from (1.1). At \(\gamma=1\) this gives the conformal Laplacian \(P_2=-\Delta_{S^n}+\frac{n(n-2)}4\); at \(\gamma=\frac12\) it gives (1.4) below.

We do not reprove the geometric construction of \(P_{2\gamma}\). We record that at \(\gamma=\frac12\) the gamma ratio in (1.3) simplifies by \(\Gamma(z+\tfrac12)=(z-\tfrac12)\Gamma(z-\tfrac12)\) with \(z=l+\tfrac n2\):
\[
\lambda_{1/2,l}=l+\frac{n-1}{2}=l+a. \tag{1.4}
\]
Since the eigenvalues of \(\sqrt{-\Delta_{S^n}+a^2}\) are \(\sqrt{l(l+n-1)+a^2}=l+a\), we obtain the first identity in Theorem 1:
\[
P_1=\sqrt{-\Delta_{S^n}+\frac{(n-1)^2}{4}}. \tag{1.5}
\]
In particular \(P_1\) is positive with spectrum \(\{l+a:l\ge0\}\) and each eigenvalue has finite multiplicity.

For later use we also record the standard conformal stereographic formula for the order-one conformal fractional Laplacian (see [CG11], [CC16]). In stereographic coordinates \(x\in\mathbb R^n\), with
\[
\Omega(x)=\frac{2}{1+|x|^2},\qquad g_{S^n}=\Omega^2\,g_{\mathbb R^n},
\]
conformal covariance of \(P_1\) reads
\[
P_1^{S^n}f
=\Omega^{-\frac{n+1}{2}}(-\Delta_{\mathbb R^n})^{1/2}
\bigl(\Omega^{\frac{n-1}{2}}f\bigr). \tag{1.6}
\]
We also use the classical fractional-Laplacian identity (see e.g. [Dyda12]; it is the \(\gamma=\frac12\) case of the standard Poisson-kernel formula for fractional powers of the Laplacian)
\[
(-\Delta_{\mathbb R^n})^{1/2}(1+|x|^2)^{-\frac{n-1}{2}}
=(n-1)(1+|x|^2)^{-\frac{n+1}{2}}. \tag{1.7}
\]
As a consistency check, inserting (1.7) into (1.6) with \(f\equiv1\) gives
\[
P_1(1)=\Omega^{-\frac{n+1}{2}}(-\Delta)^{1/2}\Bigl(2^{\frac{n-1}{2}}(1+|x|^2)^{-\frac{n-1}{2}}\Bigr)
=\frac{n-1}{2}, \tag{1.8}
\]
which agrees with (1.4) for \(l=0\). The normalization is fixed by (1.3); in particular \(P_1\) is the fractional/scattering Dirichlet-to-Neumann operator, not the literal normal derivative of the unweighted harmonic extension (which would annihilate constants).

**Remark 1.1.** \(P_1\) is not the ordinary spectral fractional power \((-\Delta_{S^n})^{1/2}\); the curvature shift \(a^2\) is essential and is what makes it conformally covariant. The equation below is valid for all \(n\ge2\); \(n=1\) is intentionally excluded because \(a=0\) and \(P_1\) would have a zero mode.

---

## 2. Multiplicities and the exact heat trace of \(P_1\)

### Proposition 2.1 (generating function for spherical-harmonic dimensions)

For every \(n\ge2\),
\[
\sum_{l=0}^{\infty}d_l\,x^l=\frac{1+x}{(1-x)^n},\qquad |x|<1, \tag{2.1}
\]
with \(d_l\) given by (1.1).

**Proof.** Using the first expression in (1.1),
\[
\sum_{l\ge0}\binom{l+n}{n}x^l=\frac1{(1-x)^{n+1}},\qquad
\sum_{l\ge0}\binom{l+n-2}{n}x^l=\frac{x^2}{(1-x)^{n+1}},
\]
where the second sum starts at \(l=2\) (for \(n\ge2\) the binomial coefficients with \(l=0,1\) vanish). Subtracting gives (2.1). \(\square\)

### Theorem 2.2 (exact heat trace)

For every \(n\ge2\) and \(t>0\),
\[
K_n(t):=\operatorname{Tr}e^{-tP_1}
=\sum_{l=0}^{\infty}d_l e^{-t(l+a)}
=e^{-at}\frac{1+e^{-t}}{(1-e^{-t})^n}
=2^{1-n}\frac{\cosh(t/2)}{\sinh^n(t/2)}. \tag{2.2}
\]
Moreover, as \(t\downarrow0\),
\[
K_n(t)=\frac{2}{t^n}\left(1+\sum_{j\ge1}b_{n,j}t^{2j}\right), \tag{2.3}
\]
an even convergent Laurent series in \(t\), so only powers \(t^{-n},t^{-n+2},t^{-n+4},\ldots\) occur. The constant term is \(\zeta_n(0)\) (computed in Theorem 3.2); in particular it vanishes for odd \(n\).

**Proof.** By Proposition 2.1 with \(x=e^{-t}\), using \(a=(n-1)/2\),
\[
K_n(t)=e^{-at}\frac{1+e^{-t}}{(1-e^{-t})^n}.
\]
Use \(1+e^{-t}=2e^{-t/2}\cosh(t/2)\) and \(1-e^{-t}=2e^{-t/2}\sinh(t/2)\). The powers of \(e^{-t/2}\) cancel because \(e^{-at}e^{-t/2}/(e^{-t/2})^n=e^{-(a+n/2)t}e^{nt/2}=1\); hence
\[
K_n(t)=2^{1-n}\frac{\cosh(t/2)}{\sinh^n(t/2)}.
\]
Writing \(u=t/2\),
\[
K_n(2u)=2^{1-n}\frac{\cosh u}{\sinh^n u}
=2^{1-n}u^{-n}\frac{\cosh u}{(\sinh u/u)^n}
=\frac{2}{t^n}\frac{\cosh(t/2)}{\bigl(\sinh(t/2)/(t/2)\bigr)^n}.
\]
Since \(\cosh(t/2)\) and \(\sinh(t/2)/(t/2)\) are even power series in \(t\) with constant value \(1\), (2.3) follows. The identification of the constant term with \(\zeta_n(0)\) is recalled from the Mellin representation in §3 below. \(\square\)

**Remarks.**
- The leading term \(2t^{-n}\) is the Weyl law for the order-one operator \(P_1\) on \(S^n\): indeed \((2\pi)^{-n}|S^n||S^{n-1}|\Gamma(n)=2\) for all \(n\ge2\).
- At \(t\to\infty\), \(K_n(t)\sim 2^{1-n}e^{-at}(1+e^{-t})\to0\), consistent with \(P_1\) having positive spectrum.

---

## 3. Exact spectral zeta and determinants

### 3.1 Exact Hurwitz-zeta representation

Define
\[
\zeta_n(s):=\sum_{l=0}^{\infty}\frac{d_l}{(l+a)^s}=\operatorname{Tr}P_1^{-s}.
\]
The series converges absolutely and locally uniformly for \(\operatorname{Re}s>n\), since \(d_l\asymp \frac{2}{(n-1)!}l^{n-1}\) and \(l+a\asymp l\).

Set \(m=l+a\), so \(l=m-a\) and \(2l+n-1=2m\). From (1.1),
\[
d_l=\frac{(2l+n-1)(l+n-2)!}{l!(n-1)!}
=\frac{2m}{(n-1)!}\prod_{j=1}^{n-2}\bigl(l+j\bigr)
=\frac{2m}{(n-1)!}\prod_{j=1}^{n-2}\Bigl(m+j-\frac{n-1}{2}\Bigr).
\]
Thus \(d_l=P_n(m)\) with
\[
P_n(m):=\frac{2m}{(n-1)!}\prod_{j=1}^{n-2}\Bigl(m+j-\frac{n-1}{2}\Bigr)
=\sum_{r=0}^{n-1}C_{n,r}m^r. \tag{3.1}
\]
For \(n=2\), the empty product is \(1\) and \(P_2(m)=2m\); for \(n=3\), \(P_3(m)=m^2\); for \(n=4\), \(P_4(m)=\frac13m^3-\frac1{12}m\); for \(n=5\), \(P_5(m)=\frac1{12}(m^4-m^2)\).

### Theorem 3.1 (meromorphic continuation)

For every \(n\ge2\),
\[
\zeta_n(s)=\sum_{r=0}^{n-1}C_{n,r}\,\zeta_H(s-r,a),\qquad a=\frac{n-1}{2}, \tag{3.2}
\]
first for \(\operatorname{Re}s>n\), and then by analytic continuation as a meromorphic function on \(\mathbb C\). Its possible poles are simple and lie among \(s=r+1\), \(0\le r\le n-1\), with residue \(C_{n,r}\) at \(s=r+1\). In particular, the pole at \(s=n\) has residue
\[
\operatorname*{Res}_{s=n}\zeta_n(s)=\frac{2}{(n-1)!}, \tag{3.3}
\]
and \(\zeta_n\) is holomorphic at \(s=0\).

**Proof.** Insert \(m=l+a\), use \(d_l=\sum_r C_{n,r}(l+a)^r\), and sum termwise for \(\operatorname{Re}s>n\):
\[
\zeta_n(s)=\sum_{r=0}^{n-1}C_{n,r}\sum_{l=0}^{\infty}(l+a)^{r-s}
=\sum_{r=0}^{n-1}C_{n,r}\,\zeta_H(s-r,a).
\]
The Hurwitz zeta \(\zeta_H(w,a)\) has a simple pole at \(w=1\) with residue \(1\), giving the pole statement. Since \(r+1\ge1\) and \(C_{n,n-1}=2/(n-1)!\) (leading coefficient of \(P_n\)), (3.3) follows. \(\square\)

### Theorem 3.2 (values at zero and explicit examples)

We have
\[
\zeta_n(0)=\sum_{r=0}^{n-1}C_{n,r}\,\zeta_H(-r,a)
=-\sum_{r=0}^{n-1}\frac{C_{n,r}}{r+1}B_{r+1}(a). \tag{3.4}
\]
Furthermore:
- if \(n\) is odd, \(\zeta_n(0)=0\);
- if \(n\) is even,
  \[
  \zeta_n(0)=2^{1-n}[u^n]\frac{\cosh u}{(\sinh u/u)^n}; \tag{3.5}
  \]
- the first even-dimensional values are
  \[
  \zeta_2(0)=\frac1{12},\qquad
  \zeta_4(0)=-\frac{17}{2880},\qquad
  \zeta_6(0)=\frac{367}{483840},\qquad
  \zeta_8(0)=-\frac{27859}{232243200}. \tag{3.6}
  \]

**Proof.** Equation (3.4) is the standard value \(\zeta_H(-r,a)=-B_{r+1}(a)/(r+1)\) of the Hurwitz zeta at negative integers. For the constant term, recall the Mellin representation
\[
\zeta_n(s)=\frac1{\Gamma(s)}\int_0^\infty t^{s-1}K_n(t)\,dt,\qquad \operatorname{Re}s>n.
\]
Pushing the contour to the left picks up the poles of \(\Gamma(s)\) and, if \(K_n\) has a constant term in its Laurent expansion at \(t=0\), the value of \(\zeta_n(0)\) equals that constant term (the simple pole of \(\Gamma\) at \(s=0\) cancels against the factor \(1/\Gamma(s)\)). By (2.3) the Laurent series of \(K_n(t)\) contains only \(t^{-n+2j}\); it has a \(t^0\) term only for even \(n\). For even \(n=2k\), with \(u=t/2\),
\[
K_n(2u)=2^{1-n}u^{-n}\frac{\cosh u}{(\sinh u/u)^n},
\]
so the constant term is \(2^{1-n}[u^n]\cosh u/(\sinh u/u)^n\), proving (3.5). Formula (3.4) and expansion (3.5) both give (3.6); we verified both independently in `verify.py`. \(\square\)

### Theorem 3.3 (zeta determinants)

The zeta-regularized determinant is
\[
\det\nolimits_\zeta P_1:=\exp\bigl(-\zeta_n'(0)\bigr)
=\exp\Bigl(-\sum_{r=0}^{n-1}C_{n,r}\,\zeta_H'(-r,a)\Bigr). \tag{3.7}
\]
In the first three dimensions this evaluates to
\[
\det\nolimits_\zeta P_1(S^2)
=2^{1/12}\exp\bigl(\zeta_{\mathbb R}'(-1)\bigr), \tag{3.8}
\]
\[
\det\nolimits_\zeta P_1(S^3)
=\exp\Bigl(\frac{\zeta_{\mathbb R}(3)}{4\pi^2}\Bigr), \tag{3.9}
\]
\[
\det\nolimits_\zeta P_1(S^4)
=2^{-11/2880}\exp\Bigl(\frac7{24}\zeta_{\mathbb R}'(-3)-\frac1{24}\zeta_{\mathbb R}'(-1)\Bigr). \tag{3.10}
\]
Here \(\zeta_{\mathbb R}\) is the Riemann zeta function, and \(\zeta_{\mathbb R}'(-1)=\tfrac1{12}-\log A\), where \(A\) is the Glaisher--Kinkelin constant.

**Proof.** Formula (3.7) follows by differentiating (3.2) at \(s=0\). We spell out the three explicit cases.

*\(n=2\).* Here \(a=\tfrac12\), \(P_2(m)=2m\), and
\[
\zeta_2(s)=2\zeta_H(s-1,\tfrac12)=2(2^{s-1}-1)\zeta_{\mathbb R}(s-1).
\]
(We used the distribution relation \(\zeta_H(w,\tfrac12)=(2^w-1)\zeta_{\mathbb R}(w)\).) Differentiating at \(s=0\) and using \(\zeta(-1)=-\tfrac1{12}\) gives
\[
\zeta_2'(0)=2\Bigl[\frac{\log2}{2}\,\zeta(-1)-\frac12\,\zeta_{\mathbb R}'(-1)\Bigr]
=-\frac{\log2}{12}-\zeta_{\mathbb R}'(-1),
\]
which gives (3.8).

*\(n=3\).* Here \(a=1\), \(P_3(m)=m^2\), and
\[
\zeta_3(s)=\zeta_H(s-2,1)=\zeta_{\mathbb R}(s-2).
\]
Thus \(\zeta_3'(0)=\zeta_{\mathbb R}'(-2)=-\dfrac{\zeta_{\mathbb R}(3)}{4\pi^2}\), using the standard special value. Hence (3.9) follows.

*\(n=4\).* Here \(a=\tfrac32\), \(P_4(m)=\frac13m^3-\frac1{12}m\), so
\[
\zeta_4(s)=\frac13\zeta_H(s-3,\tfrac32)-\frac1{12}\zeta_H(s-1,\tfrac32).
\]
Using \(\zeta_H(w,\tfrac32)=\zeta_H(w,\tfrac12)-2^w\) and differentiating at \(w=-3,-1\) yields
\[
\zeta_4'(0)=\frac{11}{2880}\log2-\frac7{24}\zeta_{\mathbb R}'(-3)+\frac1{24}\zeta_{\mathbb R}'(-1).
\]
Then (3.10) follows from \(\det_\zeta P_1=e^{-\zeta_4'(0)}\). \(\square\)

For orientation, the first numerical values are
\[
\begin{array}{c|c|c}
n&\zeta_n'(0)&\det_\zeta P_1(S^n)\\ \hline
2& 0.10765887865378882\ldots&0.89793384859613133\ldots\\
3&-0.03044845705839327\ldots&1.03091675219739211\ldots\\
4&-0.00581386194389761\ldots&1.00583079523929108\ldots\\
5& 0.00320268904238849\ldots&0.99680243409543079\ldots\\
6& 0.00067847915063435\ldots&0.99932175096429890\ldots
\end{array}
\]
(the table is produced in `verify.py`).

**Remark 3.4 (scaling).** Let \(g_R=R^2g_{S^n}\) be the round metric of radius \(R>0\). Under this constant conformal change \(P_{1,g_R}=R^{-1}P_{1,g_{S^n}}\) because \(P_{2\gamma}\) has order \(2\gamma\) (at \(\gamma=\frac12\), order \(1\)). Hence
\[
\zeta_{g_R}(s)=R^{s}\zeta_{g_{S^n}}(s),
\]
and therefore
\[
\det\nolimits_\zeta P_{1,g_R}
=R^{-\zeta_n(0)}\det\nolimits_\zeta P_{1,g_{S^n}}. \tag{3.11}
\]
In odd dimensions \(\zeta_n(0)=0\), so the determinant is scale invariant; in even dimensions the anomaly is the rational number in (3.6). For example, on \(S^2\) the determinant scales as \(R^{-1/12}\), and on \(S^4\) as \(R^{17/2880}\).

**Remark 3.5 (two-dimensional constant).** The constant \(\zeta_{\mathbb R}'(-1)=\tfrac1{12}-\log A\) is the same constant that appears in the Kronecker limit formula and hence in the zeta determinant of flat tori; this is a meeting point with modular forms, although the present theorem concerns the spherical operator \(P_1\) and does not use any unproved eta-product identity.

---

## 4. The fractional Green kernel of \(P_1\)

Since \(a=(n-1)/2>0\), \(P_1\) is invertible. Its Green function is the distribution kernel of \(P_1^{-1}\). We compute it exactly.

### Theorem 4.1 (Green kernel)

Let \(n\ge2\), \(a=(n-1)/2\), and let \(x,y\in S^n\) be distinct points. Then, as the spectral kernel of \(P_1^{-1}\) (in the distributional sense for \(n\ge3\), and as a locally integrable function for \(n=2\)),
\[
G_n(x,y)
:=\sum_{l=0}^{\infty}\frac1{l+a}\sum_{m=1}^{d_l}Y_{l,m}(x)\overline{Y_{l,m}(y)}
=c_n\,|x-y|^{-(n-1)}, \tag{4.1}
\]
where \(\{Y_{l,m}\}_{m=1}^{d_l}\) is any orthonormal basis of \(\mathcal H_l(S^n)\) and
\[
c_n=\frac{1}{a\,|S^n|}
=\frac{\Gamma\bigl(\frac{n+1}{2}\bigr)}
{(n-1)\pi^{(n+1)/2}}. \tag{4.2}
\]
Equivalently,
\[
P_1\,G_n(\cdot,y)=\delta_y\quad\text{on }S^n,\qquad
\int_{S^n}G_n(x,y)\,d\sigma(y)=\frac1a=\frac{2}{n-1}. \tag{4.3}
\]
In particular,
\[
G_2(x,y)=\frac{1}{2\pi}|x-y|^{-1},\qquad
G_3(x,y)=\frac{1}{2\pi^2}|x-y|^{-2},\qquad
G_4(x,y)=\frac{1}{4\pi^2}|x-y|^{-3}. \tag{4.4}
\]

**Proof.** Set \(F(t)=|x-y|^{-(n-1)}\) for \(t=x\cdot y\), so \(F(t)=(2-2t)^{-\frac{n-1}{2}}\), and let \(\alpha=a=(n-1)/2\). For fixed \(x\), the rotation-invariant function \(y\mapsto F(x\cdot y)\) expands in spherical harmonics; by the Funk--Hecke theorem, every \(Y\in\mathcal H_l(S^n)\) is an eigenfunction of the integral operator with kernel \(F\):
\[
\int_{S^n}F(x\cdot y)Y(y)\,d\sigma(y)=\mu_l Y(x), \tag{4.5}
\]
where, with \(C_l^\alpha\) the Gegenbauer polynomial,
\[
\mu_l=\frac{|S^{n-1}|}{C_l^\alpha(1)}
\int_{-1}^1 F(t)C_l^\alpha(t)(1-t^2)^{\alpha-\frac12}\,dt
=\frac{|S^{n-1}|}{C_l^\alpha(1)}J_l. \tag{4.6}
\]
We use the classical Gegenbauer beta integral
\[
J_l:=2^{-\alpha}\int_{-1}^{1}(1-t)^{-\frac12}(1+t)^{\alpha-\frac12}C_l^\alpha(t)\,dt
=\frac{\sqrt{\pi}\,\Gamma(\alpha+\frac12)}{\Gamma(\alpha)}
\,\frac{\Gamma(l+2\alpha)}{\Gamma(2\alpha)\,l!\,(l+\alpha)}. \tag{4.7}
\]
(Identity (4.7) can be obtained by substituting \(t=1-2u\) and applying the beta integral for a terminating \({}_3F_2\); it is standard. It is checked numerically to high precision in `verify.py` for \(n=2,\dots,5\), \(0\le l\le3\).) Since
\[
C_l^\alpha(1)=\frac{(2\alpha)_l}{l!}=\frac{\Gamma(l+2\alpha)}{\Gamma(2\alpha)l!},
\]
(4.6) and (4.7) give
\[
\mu_l=\frac{|S^{n-1}|\sqrt{\pi}\,\Gamma(\alpha+\frac12)}
{\Gamma(\alpha)}\frac1{l+\alpha}.
\]
Now \(|S^{n-1}|=\frac{2\pi^{n/2}}{\Gamma(n/2)}=\frac{2\pi^{\alpha+\frac12}}{\Gamma(\alpha+\frac12)}\) and \(|S^n|=\frac{2\pi^{\alpha+1}}{\Gamma(\alpha+1)}\), so the prefactor is
\[
\frac{2\pi^{\alpha+\frac12}}{\Gamma(\alpha+\frac12)}
\cdot \sqrt{\pi}\,\Gamma(\alpha+\tfrac12)\frac1{\Gamma(\alpha)}
=\frac{2\pi^{\alpha+1}}{\Gamma(\alpha)}
=\alpha\,|S^n|.
\]
Hence
\[
\mu_l=\frac{\alpha|S^n|}{l+\alpha}. \tag{4.8}
\]
Multiplication by \(c_n=1/(\alpha|S^n|)\) gives \(c_n\mu_l=1/(l+\alpha)\), which are precisely the eigenvalues of \(P_1^{-1}\) on \(\mathcal H_l(S^n)\) by (1.4). Since the spherical harmonics form a complete orthogonal basis of \(L^2(S^n)\), the two kernels have the same action on every harmonic subspace; by density/spectral theorem they define the same operator. This proves (4.1)--(4.2). Equation (4.3) follows by applying \(P_1\) to the constant \(1\) (which picks eigenvalue \(a\) on \(l=0\)), or by integrating (4.1) over \(y\) and using the l=0 term \(1/a\). \(\square\)

**Remark 4.2.** For \(n=2\), \(F(t)=(2-2t)^{-1/2}\) is integrable on \(S^2\), so (4.1) is an ordinary integral kernel. For \(n\ge3\), \(|x-y|^{-(n-1)}\) is not locally integrable near the diagonal; (4.1) is understood in the distributional sense (as the spectral kernel of the elliptic pseudodifferential operator \(P_1^{-1}\), or equivalently as the Abel-summed spherical-harmonic expansion).

---

## 5. General fractional order \(\gamma\): leading Weyl law and zeta residue

We now return to \(0<\gamma<n/2\), with eigenvalues \(\lambda_{\gamma,l}\) from (1.3). This section proves the general fractional Weyl scaling identity stated in the summary.

### Lemma 5.1 (eigenvalue asymptotic)

For fixed \(0<\gamma<n/2\),
\[
\lambda_{\gamma,l}
=\frac{\Gamma(l+\frac n2+\gamma)}{\Gamma(l+\frac n2-\gamma)}
=l^{2\gamma}\Bigl(1+\frac{\gamma(n-1)}{l}+O(l^{-2})\Bigr),\qquad l\to\infty. \tag{5.1}
\]

**Proof.** Put \(z=l+n/2\). Stirling's formula with \(\pm\gamma\) shifts gives
\[
\frac{\Gamma(z+\gamma)}{\Gamma(z-\gamma)}
=z^{2\gamma}\Bigl(1-\frac{\gamma}{z}+O(z^{-2})\Bigr)
=z^{2\gamma}\exp\Bigl(-\frac{\gamma}{z}+O(z^{-2})\Bigr),
\]
because \(B_2(\gamma)-B_2(-\gamma)=-2\gamma\). Replacing \(z=l+n/2\) yields
\[
z^{2\gamma}=l^{2\gamma}\Bigl(1+\frac{\gamma n}{l}+O(l^{-2})\Bigr),
\qquad z^{-1}=l^{-1}(1+O(l^{-1})),
\]
and multiplying gives \(1+\gamma(n-1)/l+O(l^{-2})\). (For \(\gamma=1\) this gives \(l^2+(n-1)l+O(1)\equiv(l+n/2)(l+n/2-1)\); for \(\gamma=\frac12\) it gives exactly \(l+(n-1)/2\).) \(\square\)

### Theorem 5.2 (zeta residue and fractional Weyl law)

Let \(0<\gamma<n/2\), \(d_l\) as in (1.1), and
\[
\zeta_{n,\gamma}(s):=\sum_{l=0}^{\infty}d_l\,\lambda_{\gamma,l}^{-s}.
\]
The series converges for \(\operatorname{Re}s>n/(2\gamma)\) and has meromorphic continuation to \(\operatorname{Re}s>(n-1)/(2\gamma)\) with a simple pole at \(s_0=n/(2\gamma)\),
\[
\operatorname*{Res}_{s=n/(2\gamma)}\zeta_{n,\gamma}(s)
=\frac{1}{\gamma\,(n-1)!}. \tag{5.2}
\]
Moreover, as \(t\downarrow0\),
\[
\operatorname{Tr}e^{-tP_{2\gamma}}
=\sum_{l=0}^{\infty}d_l e^{-t\lambda_{\gamma,l}}
=\frac{\Gamma\bigl(\frac{n}{2\gamma}\bigr)}
{\gamma\,(n-1)!}\,t^{-\frac{n}{2\gamma}}
+O\Bigl(t^{-\frac{n-1}{2\gamma}}\Bigr). \tag{5.3}
\]

**Proof.** From (1.1), \(d_l=\frac{2}{(n-1)!}l^{n-1}+O(l^{n-2})\). Combining this with (5.1) gives, for fixed \(s\),
\[
d_l\lambda_{\gamma,l}^{-s}
=\frac{2}{(n-1)!}l^{n-1-2\gamma s}+O\bigl(l^{n-2-2\gamma s}\bigr).
\]
The error series converges for \(\operatorname{Re}s>(n-1)/(2\gamma)\), while the main sum is \(\frac{2}{(n-1)!}\zeta_{\mathbb R}(2\gamma s-n+1)\), which has a simple pole at \(2\gamma s-n+1=1\), i.e. \(s=n/(2\gamma)\), with residue \(\frac{2}{(n-1)!}\cdot\frac1{2\gamma}=\frac1{\gamma(n-1)!}\). This proves (5.2).

For the heat trace, let \(a_0=2/(n-1)!\) and compare \(e^{-t\lambda_{\gamma,l}}\) with \(e^{-t l^{2\gamma}}\). By (5.1), \(\lambda_{\gamma,l}-l^{2\gamma}=O(l^{2\gamma-1})\), so for large \(l\) and small \(t>0\),
\[
e^{-t\lambda_{\gamma,l}}-e^{-t l^{2\gamma}}
=O\bigl(t\,l^{2\gamma-1}e^{-c t l^{2\gamma}}\bigr)
\]
(with, say, \(c=\frac12\)). Summing and using Laplace's method,
\[
\sum_{l\ge1} t\,l^{n+2\gamma-2}e^{-c t l^{2\gamma}}
=O\Bigl(t^{-\frac{n-1}{2\gamma}}\Bigr).
\]
The small \(l\) terms contribute \(O(1)\), which is negligible compared with \(t^{-n/(2\gamma)}\). Next, replacing \(d_l\) by \(a_0 l^{n-1}\) gives an error
\[
\sum_{l\ge1}O(l^{n-2})e^{-t l^{2\gamma}}
=O\Bigl(t^{-\frac{n-1}{2\gamma}}\Bigr).
\]
Finally, the standard Laplace asymptotic for the Riemann sum gives
\[
a_0\sum_{l\ge1} l^{n-1}e^{-t l^{2\gamma}}
=a_0\int_0^\infty x^{n-1}e^{-t x^{2\gamma}}\,dx
+O\Bigl(t^{-\frac{n-1}{2\gamma}}\Bigr).
\]
The integral is evaluated by \(u=t x^{2\gamma}\):
\[
a_0\int_0^\infty x^{n-1}e^{-t x^{2\gamma}}\,dx
=\frac{2}{(n-1)!}\frac1{2\gamma}\,\Gamma\Bigl(\frac{n}{2\gamma}\Bigr)t^{-\frac{n}{2\gamma}}
=\frac{\Gamma(\frac{n}{2\gamma})}{\gamma(n-1)!}\,t^{-\frac{n}{2\gamma}}.
\]
This gives (5.3). (For \(\gamma=\frac12\), the exact formula (2.2) shows that the error is actually much smaller: only powers \(t^{-n+2j}\) occur.) \(\square\)

**Remark 5.3.** The leading coefficient in (5.3) is the fractional Weyl constant for a classical pseudodifferential operator of order \(2\gamma\) on an \(n\)-manifold: for the round sphere it equals \(\Gamma(n/(2\gamma))/(\gamma(n-1)!)\). For \(\gamma=1\) it gives \(\Gamma(n/2)/(n-1)!\), the standard leading heat-trace coefficient of the second-order conformal Laplacian; for \(\gamma=\frac12\) it specializes to \(2\), in agreement with (2.3).

**Remark 5.4 (scope).** We have not claimed an explicit formula for \(\det_\zeta P_{2\gamma}\) for non-half-integer \(\gamma\). Such a formula would require the analytic continuation and special values of the Barnes-type zeta function associated with the Gamma ratio \(\lambda_{\gamma,l}\); the exact determinant computation above is special to \(\gamma=\frac12\), where the eigenvalues are linear in \(l\).

---

## 6. Verification

The file `verify.py` performs deterministic symbolic and numerical checks of all quoted formulas:

- (1.1) against the binomial dimension formula;
- generating function (2.1) and polynomial identity (3.1);
- exact heat trace formula (2.2) against direct spectral sums at several \(t\);
- expansion (2.3), the Bernoulli expression and the explicit values (3.6);
- the Hurwitz-zeta identity (3.2) at positive integers;
- the closed determinant formulas (3.8)--(3.10), including \(\zeta_{\mathbb R}'(-1)=\frac1{12}-\log A\) and \(\zeta_{\mathbb R}'(-2)=-\zeta_{\mathbb R}(3)/(4\pi^2)\);
- the Funk--Hecke/Gegenbauer integral (4.7)--(4.8) for \(n=2,\dots,5\), \(l=0,\dots,3\);
- the fractional-Laplacian Poisson-kernel constant in (1.7)--(1.8);
- the eigenvalue asymptotic (5.1) and the fractional heat-trace leading term (5.3) for non-half-integer \(\gamma\).

The saved output is `verify_output.txt`; it ends with `ALL CHECKS PASSED (22 checks)`.

---

## References (see also `sources.md`)

- [GW03] C. R. Graham and M. Zworski, *Scattering matrix in conformal geometry*, Invent. Math. **152** (2003), 89--118.
- [CG11] S.-Y. A. Chang and M. d. M. González, *Fractional Laplacian in conformal geometry*, Adv. Math. **226** (2011), 1410--1432.
- [Juhl13] A. Juhl, *Explicit formulas for GJMS-operators and \(Q\)-curvatures*, Geom. Funct. Anal. **23** (2013), 1278--1370.
- [CC16] J. S. Case and S.-Y. A. Chang, *On fractional GJMS operators*, Comm. Pure Appl. Math. **69** (2016), 1017--1061.
- [CS24] X. Chen and Y. Shi, *Green functions for GJMS operators on spheres, Gegenbauer polynomials and rigidity theorems*, arXiv:2401.02087 (2024).
- [Dyda12] B. Dyda, *Fractional calculus for power functions and eigenvalues of the fractional Laplacian*, Fract. Calc. Appl. Anal. **15** (2012), 536--555.
- [DLMF] NIST Digital Library of Mathematical Functions, chapters 18 (orthogonal polynomials), 24 (Bernoulli polynomials), 25 (zeta and related functions).
