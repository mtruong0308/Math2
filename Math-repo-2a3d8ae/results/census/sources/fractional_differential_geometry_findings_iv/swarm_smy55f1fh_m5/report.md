# Spectral fractional Laplacian and Green resistance on a compact quantum star graph: exact junction constants and sharp metricity range

**Member:** `m5` — **swarm:** `smy55f1fh` — **direction:** `d6` (Target P6 / Part V open point 4, continuous metric graphs).

**Status.** Complete, self-contained theorem with proof, explicit constants, and deterministic verification in `verify.py` (saved output in `verify_output.txt`, ending in `ALL CHECKS PASSED`). No claim of literature priority is made. Classical, archived, and new material are separated in `sources.md`.

---

## 0. Result in one page

Let \(d\ge2\), \(\ell>0\). The **compact quantum star graph** \(\Gamma=\Gamma_{d,\ell}\) consists of \(d\) closed intervals \(e_1,\dots,e_d\), each of length \(\ell\), glued at one common vertex \(v\); the coordinate on each edge is \(x\in[0,\ell]\), measured from \(v\), and the other endpoint is a leaf. Let
\[
L=-\frac{d^2}{dx^2}\quad\text{on each edge}
\]
with domain
\[
\mathcal D(L)=\left\{f=(f_1,\dots,f_d):\ f_j\in H^2(0,\ell),\
f_j(0)\ \text{independent of }j,\
\sum_{j=1}^d f_j'(0)=0,\
f_j'(\ell)=0\right\}.
\tag{0.1}
\]
Thus \(L\) is the nonnegative self-adjoint Kirchhoff (Neumann-at-leaves) Laplacian of the metric graph. For \(s>0\), \(L^s\) is defined by the Borel functional calculus of \(L\) (with \(0^s=0\) on constants). For \(s>\frac12\), let
\[
G_s((j,x),(k,y)):=\sum_{\nu\ge1}\lambda_\nu^{-s}\varphi_\nu(j,x)\varphi_\nu(k,y)
\tag{0.2}
\]
be the kernel of the inverse \(L^{-s}\) on mean-zero functions (the **spectral fractional Green kernel**), where \(\{(\lambda_\nu,\varphi_\nu)\}_{\nu\ge1}\) is the positive spectral data of \(L\). Define the **fractional Green resistance**
\[
R_s\bigl((j,x),(k,y)\bigr):=G_s((j,x),(j,x))+G_s((k,y),(k,y))-2G_s((j,x),(k,y)).
\tag{0.3}
\]
For points at the vertex we write \(x=0\); the value is independent of the chosen edge \(j\).

We prove five explicit statements.

**1. Exact spectral and kernel data (Proposition 1.1 and Theorem A).** The spectrum of \(L\) is
\[
0;\qquad \lambda_n^{S}=\left(\frac{n\pi}{\ell}\right)^2\ (n\ge1,\ \text{multiplicity }1);\qquad
\lambda_m^{A}=\left(\frac{(m+\frac12)\pi}{\ell}\right)^2\ (m\ge0,\ \text{multiplicity }d-1),
\tag{0.4}
\]
with explicit orthonormal eigenfunctions (1.3). For \(s>\frac12\) and \(p=2s>1\), put
\[
F_p(\theta):=\sum_{n=1}^{\infty}\frac{\cos(n\pi\theta)}{n^p},\qquad
H_p(\varphi):=\sum_{m=0}^{\infty}\frac{\cos\bigl((m+\frac12)\pi\varphi\bigr)}{(m+\frac12)^p}
=2^pF_p(\varphi/2)-F_p(\varphi).
\tag{0.5}
\]
Then, for \(a=x/\ell\), \(b=y/\ell\),
\[
\boxed{\ G_s((j,x),(k,y))
=\frac{\ell^{2s-1}}{\pi^{2s}}\left\{
\frac{F_p(a-b)+F_p(a+b)}{d}
+\left(\delta_{jk}-\frac1d\right)\bigl(H_p(a-b)-H_p(a+b)\bigr)
\right\}. \ }
\tag{0.6}
\]
At the junction,
\[
\boxed{\ G_s(v,v)=\frac{2\zeta(2s)\,\ell^{2s-1}}{d\,\pi^{2s}},\qquad
G_s(v,v)<\infty\iff s>\frac12 .\ }
\tag{0.7}
\]

**2. Exact short-scale junction constants (Theorem B).** Let \(\frac12<s<1\), \(\alpha:=2s-1\in(0,1)\), and
\[
c_s:=\frac{\Gamma(\frac12-s)}{2^{2s}\sqrt{\pi}\,\Gamma(s)}
=\frac{\Gamma(1-2s)\sin(\pi s)}{\pi}<0\quad\left(\frac12<s<\frac32,\ s\ne1\right),
\tag{0.8}
\]
with \(c_1=-\frac12\) by continuity. Then, uniformly over \(j,k\in\{1,\dots,d\}\), as \(x,y\downarrow0\),
\[
\boxed{\ G_s((j,x),(k,y))-G_s(v,v)
=c_s\Bigl[\delta_{jk}|x-y|^{\alpha}+\Bigl(\frac2d-\delta_{jk}\Bigr)(x+y)^{\alpha}\Bigr]
+O\bigl((x+y)^2\bigr). \ }
\tag{0.9}
\]
Thus the reflection matrix of the junction is \(R_{jk}=\frac2d-\delta_{jk}\): the diagonal entry is \(\frac2d-1\), each off-diagonal entry is \(\frac2d\). For \(d=2\) this is the Neumann interval; for \(d>2\) it is a genuine degree-dependent nonlocal constant.

**3. Short-scale fractional resistance and the vertex constant (Theorem C).** With \(\Phi_{d,\alpha}^{\mathrm{diff}}\), \(\Phi_{d,\alpha}^{\mathrm{same}}\) defined in (0.17), for \(x,y>0\), \(t=x/(x+y)\),
\[
R_s((j,x),(k,y))=-2c_s(x+y)^\alpha
\begin{cases}
\Phi^{\mathrm{diff}}_{d,\alpha}(t)+O((x+y)^{2-\alpha}),&j\ne k,\\[1mm]
\Phi^{\mathrm{same}}_{d,\alpha}(t)+O((x+y)^{2-\alpha}),&j=k,
\end{cases}
\tag{0.10}
\]
where the \(O\)-terms are uniform in the edges and in \(t=x/(x+y)\) on compact subsets of \([0,1]\) (for \(j=k\), away from the point \(t=\frac12\) where the leading term vanishes identically). In particular, uniformly in \(j\),
\[
\boxed{\ R_s(v,(j,x))=-2c_s\,C_{d,s}\,x^{\alpha}+O(x^2),\qquad
C_{d,s}:=\frac2d+\left(1-\frac2d\right)2^{2s-2}. \ }
\tag{0.11}
\]
For \(d=2\), \(C_{2,s}=1\); for \(d>2\) and \(\frac12<s<1\),
\[
\frac12+\frac1d<C_{d,s}<1.
\tag{0.12}
\]
By contrast, at every interior point \(x_0\in(0,\ell)\) of an edge the leading constant is \(1\):
\[
R_s(x_0,x_0+r)=-2c_s|r|^{\alpha}+O(r^2)\qquad(r\to0).
\tag{0.13}
\]
Hence a Kirchhoff vertex of degree \(d>2\) lowers the short-scale fractional resistance by the exact factor \(C_{d,s}\), while a degree-\(2\) junction is invisible at leading order. At \(s=1\), \(C_{d,1}=1\) and the vertex effect disappears; indeed \(R_1\) is exactly the tree distance (Corollary 6.1).

**4. Sharp metricity range (Theorem E).** For every \(d\ge2\), \(\ell>0\):
\[
\boxed{\ R_s\text{ is a metric on }\Gamma\iff \frac12<s\le1.\ }
\tag{0.14}
\]
For \(s>\frac12\), \(R_s\) is finite, symmetric, vanishes on the diagonal and is strictly positive off it. For \(\frac12<s<1\), the triangle inequality is proved by a positive integral representation of \(R_s\) in terms of the resolvent resistance \(R_t\); for \(s=1\), \(R_1\) equals the tree distance; for every \(s>1\), an explicit three-point perturbation near an interior point violates the triangle inequality.

**5. Interior diagonal singularity and failure above order \(1\) (Theorem G).** Fix \(x_0\in(0,\ell)\) and \(r\to0\). Then
\[
R_s(x_0,x_0+r)=
\begin{cases}
-2c_s|r|^{2s-1}+O(r^2),&1<s<\frac32,\\[1mm]
\dfrac{1}{\pi}\,r^2\log\dfrac{1}{|r|}+O(r^2),&s=\frac32,\\[2mm]
A_s(x_0)\,r^2+o(r^2),&s>\frac32,
\end{cases}
\tag{0.15}
\]
where
\[
A_s(x)=\ell^{2s-3}\pi^{2-2s}\left\{
\frac1d\Bigl[\zeta(2s-2)-F_{2s-2}\Bigl(\frac{2x}{\ell}\Bigr)\Bigr]
+\Bigl(1-\frac1d\Bigr)\Bigl[H_{2s-2}(0)+H_{2s-2}\Bigl(\frac{2x}{\ell}\Bigr)\Bigr]
\right\}>0.
\tag{0.16}
\]
For \(1<s<\frac32\) the leading exponent \(2s-1>1\) is convex; at \(s=\frac32\) the \(r^2\log(1/r)\) term is convex; for \(s>\frac32\) the quadratic coefficient is strictly positive. Thus \(R_s\) fails the triangle inequality for every \(s>1\).

The definitions of the angular profiles in (0.10) are
\[
\begin{aligned}
\Phi^{\mathrm{diff}}_{d,\alpha}(t)&:=2^{\alpha-1}\Bigl(1-\frac2d\Bigr)
\bigl(t^\alpha+(1-t)^\alpha\bigr)+\frac2d,\\
\Phi^{\mathrm{same}}_{d,\alpha}(t)&:=|2t-1|^\alpha
+\Bigl(1-\frac2d\Bigr)\Bigl[2^{\alpha-1}\bigl(t^\alpha+(1-t)^\alpha\bigr)-1\Bigr].
\end{aligned}
\tag{0.17}
\]

The rest of the report proves all these statements.

---

## 1. The quantum star graph: spectrum and eigenfunctions

### 1.1 Conventions

Let \(d\ge2\), \(\ell>0\). The Hilbert space is \(L^2(\Gamma)=\bigoplus_{j=1}^d L^2(0,\ell)\) with
\[
\langle f,g\rangle_\Gamma=\sum_{j=1}^d\int_0^\ell f_j(x)\overline{g_j(x)}\,dx,\qquad
\operatorname{Vol}(\Gamma)=d\ell .
\]
The quadratic form of \(L\) is
\[
\mathfrak q(f)=\sum_{j=1}^d\int_0^\ell |f_j'(x)|^2\,dx
\]
on \(H^1(\Gamma):=\{f_j\in H^1(0,\ell): f_j(0)\text{ independent of }j\}\). Its form domain imposes continuity at \(v\) and no condition at the leaves except \(H^1\). The associated self-adjoint operator is (0.1): the Kirchhoff condition \(\sum_j f_j'(0)=0\) and Neumann conditions \(f_j'(\ell)=0\). All inner products are real in the spectral computations; complex notation is used only when convenient. Constants are in the kernel of \(L\), with normalized constant vector \(\varphi_0=(d\ell)^{-1/2}\).

### 1.2 Proposition 1.1 (complete spectral data)

Let \(d\ge2\), \(\ell>0\). Choose any orthonormal basis \(\{w^{(a)}\}_{a=1}^{d-1}\) of the hyperplane
\[
\mathcal H:=\Bigl\{w\in\mathbb R^d:\ \sum_{j=1}^d w_j=0\Bigr\}\subset\mathbb R^d
\tag{1.1}
\]
with respect to the standard inner product, so that
\[
\sum_{a=1}^{d-1}w^{(a)}_j w^{(a)}_k=\delta_{jk}-\frac1d .
\tag{1.2}
\]
The following list is a complete orthonormal eigenbasis of \(L\) in \(L^2(\Gamma)\), with nonnegative eigenvalues:
\[
\begin{aligned}
&\varphi_0(j,x)=\frac1{\sqrt{d\ell}}, &&\lambda_0=0,\\
&\varphi_n^{S}(j,x)=\sqrt{\frac{2}{d\ell}}\,\cos\!\Bigl(\frac{n\pi x}{\ell}\Bigr),
 &&\lambda_n^{S}=\Bigl(\frac{n\pi}{\ell}\Bigr)^2,\quad n=1,2,\dots,\\
&\varphi_{m,a}^{A}(j,x)=\sqrt{\frac{2}{\ell}}\;w^{(a)}_j\,
 \sin\!\Bigl(\frac{(m+\frac12)\pi x}{\ell}\Bigr),
 &&\lambda_m^{A}=\Bigl(\frac{(m+\frac12)\pi}{\ell}\Bigr)^2,\quad m=0,1,\dots,\ a=1,\dots,d-1 .
\end{aligned}
\tag{1.3}
\]

**Proof.** A direct check of the eigenvalue equation and the boundary conditions: \(\varphi_n^S\) has derivative \(0\) at \(x=0\) and at \(x=\ell\), and takes the common value \(\sqrt{2/(d\ell)}\) at \(v\); \(\varphi_{m,a}^A\) vanishes at \(v\) and its derivative at \(v\) on edge \(j\) is \(\sqrt{2/\ell}\,w^{(a)}_j (m+\frac12)\pi/\ell\), whose sum over \(j\) is zero by (1.1); its derivative at \(\ell\) is zero because \(\cos((m+\frac12)\pi)=0\). Orthogonality follows from standard trigonometric integrals:
\[
\int_0^\ell\cos\frac{n\pi x}{\ell}\cos\frac{n'\pi x}{\ell}\,dx=\frac{\ell}{2}\delta_{nn'}\quad(n,n'\ge1),
\]
\[
\int_0^\ell\sin\frac{(m+\frac12)\pi x}{\ell}\sin\frac{(m'+\frac12)\pi x}{\ell}\,dx=\frac{\ell}{2}\delta_{mm'},
\]
and the symmetric and antisymmetric families are orthogonal because their traces at \(v\) differ (nonzero common trace vs. zero) and by parity. Normalization follows from (1.2). Completeness follows from the standard spectral theorem for the self-adjoint Sturm--Liouville/quantum-graph operator defined by the closed form \(\mathfrak q\); equivalently, the Weyl counting function of the list satisfies
\[
N(\Lambda):=\#\{\nu:\lambda_\nu\le\Lambda\}
=1+\Big\lfloor\frac{\ell\sqrt\Lambda}{\pi}\Big\rfloor
+(d-1)\#\Bigl\{m\ge0:\Bigl(m+\frac12\Bigr)\le\frac{\ell\sqrt\Lambda}{\pi}\Bigr\}
=\frac{d\ell}{\pi}\sqrt\Lambda+O(1)
\tag{1.4}
\]
as \(\Lambda\to\infty\), which is the one-dimensional Weyl law for the total length \(d\ell\). \(\square\)

In particular, the spectral zeta series \(\sum_{\nu\ge1}\lambda_\nu^{-s}\) converges exactly when
\[
\sum_{n\ge1}n^{-2s}<\infty\iff s>\frac12.
\tag{1.5}
\]
This is the spectral-dimension-one threshold.

---

## 2. The Fourier--polylogarithm functions and the exact Green kernel

### 2.1 Lemma 2.1 (the functions \(F_p\), \(H_p\))

For \(p>1\) and \(\theta\in\mathbb R\), define
\[
F_p(\theta):=\sum_{n=1}^\infty \frac{\cos(n\pi\theta)}{n^p},\qquad
H_p(\varphi):=\sum_{m=0}^\infty\frac{\cos((m+\frac12)\pi\varphi)}{(m+\frac12)^p}.
\tag{2.1}
\]
Then:
1. Both series converge absolutely and uniformly, \(F_p\) is even and \(2\)-periodic, \(H_p\) is even and \(4\)-periodic, and
   \[
   F_p(0)=\zeta(p),\qquad H_p(0)=\sum_{m=0}^\infty\frac1{(m+\frac12)^p}=(2^p-1)\zeta(p).
   \tag{2.2}
   \]
2. The identity
   \[
   H_p(\varphi)=2^pF_p(\varphi/2)-F_p(\varphi),\qquad H_p(\varphi)=\sum_{m=0}^\infty\frac{\cos((m+\frac12)\pi\varphi)}{(m+\frac12)^p}
   \tag{2.3}
   \]
   holds.
3. For \(1<p<2\), as \(\theta\to0\),
   \[
   F_p(\theta)=\zeta(p)+c_p^{(0)}|\theta|^{p-1}
   -\frac{\pi^2\zeta(p-2)}2\,\theta^2+O(\theta^4),
   \tag{2.4}
   \]
   \[
   H_p(\theta)=(2^p-1)\zeta(p)+c_p^{(0)}|\theta|^{p-1}+O(\theta^2),
   \tag{2.5}
   \]
   where
   \[
   c_p^{(0)}:=\Gamma(1-p)\sin\!\Bigl(\frac{\pi p}{2}\Bigr)\pi^{p-1}.
   \tag{2.6}
   \]
4. For \(p=2\), for \(|\theta|\le2\),
   \[
   F_2(\theta)=\pi^2\Bigl(\frac16-\frac{|\theta|}{2}+\frac{\theta^2}{4}\Bigr),\qquad
   H_2(\theta)=\frac{\pi^2}{2}\bigl(1-|\theta|\bigr).
   \tag{2.7}
   \]
5. For \(p=3\), as \(\theta\to0\),
   \[
   F_3(\theta)=\zeta(3)-\frac{\pi^2}{2}\theta^2\log\frac1{|\theta|}
   +C_3\theta^2+O\bigl(\theta^4\log(1/|\theta|)\bigr),
   \qquad C_3:=\frac{\pi^2}{2}\log\pi-\frac{3\pi^2}{4},
   \tag{2.8}
   \]
   \[
   H_3(\theta)=7\zeta(3)-\frac{\pi^2}{2}\theta^2\log\frac1{|\theta|}+O(\theta^2).
   \tag{2.9}
   \]
6. For \(p>3\), \(F_p\) and \(H_p\) are \(C^2\) and, as \(\theta\to0\),
   \[
   F_p(\theta)=\zeta(p)-\frac{\pi^2\zeta(p-2)}2\,\theta^2+o(\theta^2),
   \qquad
   H_p(\theta)=(2^p-1)\zeta(p)+O(\theta^2).
   \tag{2.10}
   \]
   (More precisely, the first remainder is \(O(|\theta|^{p-1})\) for non-integer \(3<p<5\), \(O(\theta^4)\) for even integer \(p\ge4\) or non-integer \(p>5\), and \(O(\theta^4\log(1/|\theta|))\) for odd integer \(p\ge5\); in every case it is \(o(\theta^2)\).)

**Proof.** Absolute convergence of (2.1) for \(p>1\) is immediate. For (2.3), expand the even and odd terms of \(2^pF_p(\varphi/2)\):
\[
2^p\sum_{n\ge1}\frac{\cos(n\pi\varphi/2)}{n^p}
=\sum_{\substack{n=2r\\r\ge1}}\frac{2^p\cos(r\pi\varphi)}{(2r)^p}
+\sum_{m\ge0}\frac{2^p\cos((m+\frac12)\pi\varphi)}{(2m+1)^p}
=F_p(\varphi)+H_p(\varphi),
\]
because \(2^p/(2r)^p=r^{-p}\) and \(2^p/(2m+1)^p=(m+\frac12)^{-p}\). This proves (2.3); (2.2) follows at \(\varphi=0\) using \(\zeta(p)(1-2^{-p})2^p=(2^p-1)\zeta(p)\).

We use the classical Jonquière expansion of the polylogarithm: for \(p\notin\mathbb N\) and \(|\theta|<2\pi\),
\[
\operatorname{Li}_p(e^{i\theta})
=\Gamma(1-p)(-i\theta)^{p-1}
+\sum_{k=0}^{\infty}\zeta(p-k)\frac{(i\theta)^k}{k!},
\tag{2.11}
\]
with the principal power (see sources.md). Taking real parts for the argument \(\pi\theta\) with \(|\pi\theta|<2\pi\), i.e. \(|\theta|<2\), gives
\[
F_p(\theta)=\operatorname{Re}\operatorname{Li}_p(e^{i\pi\theta})
=\Gamma(1-p)\sin\!\Bigl(\frac{\pi p}{2}\Bigr)\pi^{p-1}|\theta|^{p-1}
+\sum_{r=0}^{\infty}\zeta(p-2r)\frac{(-1)^r(\pi\theta)^{2r}}{(2r)!}.
\tag{2.12}
\]
For \(1<p<2\) the series is \(\zeta(p)-\frac{\pi^2}{2}\zeta(p-2)\theta^2+O(\theta^4)\), which is (2.4); combining (2.4) with (2.3) and \(2^p2^{-(p-1)}-1=1\) gives (2.5).

For \(p=2\), (2.7) is the classical second Bernoulli-polynomial Fourier identity
\(\sum_{n\ge1}\cos(2\pi n x)/n^2=\pi^2B_2(x)\), \(B_2(x)=x^2-x+\frac16\), at \(x=|\theta|/2\in[0,1]\); the formula for \(H_2\) follows from (2.3). For \(p=3\), put \(x=\pi|\theta|\) and use
\[
\operatorname{Cl}_2(x):=\sum_{n=1}^\infty\frac{\sin(nx)}{n^2}
=-\int_0^x\log\!\bigl(2\sin(t/2)\bigr)\,dt
=-x\log x+x+O(x^3).
\]
Then \(F_3'(\theta)=-\pi\operatorname{Cl}_2(\pi|\theta|)\) for \(\theta>0\) (and the analogous even derivative for \(\theta<0\)); integrating from \(0\) to \(|\theta|\) gives
\[
F_3(\theta)-F_3(0)
=\int_0^{|\theta|}\pi^2 s\log(\pi s)\,ds-\pi^2\int_0^{|\theta|}s\,ds+O(\theta^4)
=-\frac{\pi^2}{2}\theta^2\log\frac1{|\theta|}
+C_3\theta^2+O(\theta^4\log(1/|\theta|)),
\]
which is (2.8). Formula (2.9) follows from (2.3), since the \(2^3F_3(\theta/2)\) term contributes the same leading singular \(-\frac{\pi^2}{2}\theta^2\log(1/|\theta|)\) and only \(O(\theta^2)\) additional terms. For \(p>3\), (2.12) shows directly that \(F_p\) is \(C^2\) with \(F_p''(0)=-\pi^2\zeta(p-2)\); \(H_p\) is \(C^2\) by (2.3). \(\square\)

### 2.2 Theorem A (exact kernel formula)

Let \(d\ge2\), \(\ell>0\), \(s>\frac12\), \(p=2s\), and \(a=x/\ell\), \(b=y/\ell\). Then (0.6) and (0.7) hold. In particular \(G_s\) is continuous (indeed \(C^\infty\) off the diagonal and continuous across the diagonal) on \(\Gamma\times\Gamma\).

**Proof.** By Proposition 1.1,
\[
\begin{aligned}
G_s((j,x),(k,y))
&=\sum_{n\ge1}\Bigl(\frac{\ell}{n\pi}\Bigr)^{2s}
 \frac{2}{d\ell}\cos\frac{n\pi x}{\ell}\cos\frac{n\pi y}{\ell}\\
&\quad+\sum_{m\ge0}\Bigl(\frac{\ell}{(m+\frac12)\pi}\Bigr)^{2s}
 \frac{2}{\ell}\sum_{a=1}^{d-1}w^{(a)}_j w^{(a)}_k
 \sin\frac{(m+\frac12)\pi x}{\ell}\sin\frac{(m+\frac12)\pi y}{\ell}.
\end{aligned}
\]
Using \(\cos A\cos B=\frac12[\cos(A-B)+\cos(A+B)]\), the identity (1.2), and \(\sin A\sin B=\frac12[\cos(A-B)-\cos(A+B)]\), we obtain
\[
\begin{aligned}
G_s((j,x),(k,y))
&=\frac{\ell^{2s-1}}{\pi^{2s}}\Biggl[
\frac1d\bigl(F_p(a-b)+F_p(a+b)\bigr)\\
&\hspace{34mm}+\Bigl(\delta_{jk}-\frac1d\Bigr)\bigl(H_p(a-b)-H_p(a+b)\bigr)
\Biggr],
\end{aligned}
\]
which is (0.6). At \(a=b=0\), use \(F_p(0)=\zeta(p)\) and \(H_p(0)-H_p(0)=0\); hence
\[
G_s(v,v)=\frac{\ell^{2s-1}}{\pi^{2s}}\frac{2\zeta(p)}{d}
=\frac{2\zeta(2s)\ell^{2s-1}}{d\pi^{2s}},
\]
which is (0.7). Since \(\zeta(2s)\) has its first pole at \(2s=1\) on the real line, \(G_s(v,v)<\infty\) iff \(s>\frac12\). (The same threshold follows from (1.5) for the full kernel because \(|\varphi_\nu|\) is bounded on the compact graph.) \(\square\)

---

## 3. Short-scale kernel constants at the junction

### 3.1 Theorem B (short-scale expansion of \(G_s\))

Let \(\frac12<s<1\), \(\alpha=2s-1\in(0,1)\), \(p=2s\in(1,2)\), and define \(c_s\) by (0.8). Then, uniformly for \(j,k\in\{1,\dots,d\}\), as \(x,y\downarrow0\),
\[
G_s((j,x),(k,y))-G_s(v,v)
=c_s\Bigl[\delta_{jk}|x-y|^{\alpha}+\Bigl(\frac2d-\delta_{jk}\Bigr)(x+y)^{\alpha}\Bigr]
+O\bigl((x+y)^2\bigr).
\tag{3.1}
\]
The error depends only on \(d,\ell,s\).

**Proof.** Put \(a=x/\ell\), \(b=y/\ell\). For \(x,y\) sufficiently small, \(a-b\) and \(a+b\) lie in the range of validity of Lemma 2.1(3). Let \(\zeta=\zeta(p)\), \(H_0=(2^p-1)\zeta(p)\), and \(c_p^{(0)}\) as in (2.6). Then
\[
\begin{aligned}
F_p(a-b)&=\zeta+c_p^{(0)}|a-b|^{p-1}+O\bigl((a-b)^2\bigr),\\
F_p(a+b)&=\zeta+c_p^{(0)}(a+b)^{p-1}+O\bigl((a+b)^2\bigr),\\
H_p(a-b)&=H_0+c_p^{(0)}|a-b|^{p-1}+O\bigl((a-b)^2\bigr),\\
H_p(a+b)&=H_0+c_p^{(0)}(a+b)^{p-1}+O\bigl((a+b)^2\bigr).
\end{aligned}
\]
Substituting into (0.6) gives the constant term \(\frac{\ell^{p-1}}{\pi^p}\frac{2\zeta(p)}d=G_s(v,v)\), and
\[
G_s((j,x),(k,y))-G_s(v,v)
=\frac{\ell^{p-1}}{\pi^p}\,c_p^{(0)}
\Bigl[\delta_{jk}|a-b|^{p-1}+\Bigl(\frac2d-\delta_{jk}\Bigr)(a+b)^{p-1}\Bigr]
+O\bigl((a+b)^2\bigr).
\]
Now \(a\pm b=(x\pm y)/\ell\), so the prefactor times \(|a\pm b|^{p-1}\) equals
\[
\frac{c_p^{(0)}}{\pi^p}|x\pm y|^{p-1}.
\]
By definition of \(c_p^{(0)}\),
\[
\frac{c_p^{(0)}}{\pi^p}
=\Gamma(1-p)\sin\!\Bigl(\frac{\pi p}{2}\Bigr)\pi^{p-1-p}
=\Gamma(1-2s)\sin(\pi s)\pi^{-1}.
\]
Using the duplication and reflection formulas (see sources.md) this equals
\[
\frac{\Gamma(\frac12-s)}{2^{2s}\sqrt{\pi}\,\Gamma(s)}=c_s .
\]
Also \(O((a+b)^2)=O((x+y)^2)\). This proves (3.1). The sign \(c_s<0\) for \(\frac12<s<1\) follows from \(\Gamma(\frac12-s)<0\) (argument in \((-\frac12,0)\)) and \(\Gamma(s)>0\). \(\square\)

**Remark 3.1.** For \(d=2\) the matrix \(\delta_{jk}\mapsto \frac2d-\delta_{jk}\) is \((1-\delta_{jk})=1-\delta_{jk}\), i.e. reflection with coefficient \(1\) for different edges and \(0\) for the same edge; this is exactly the Neumann interval/full-line method of images. For \(d>2\) the diagonal reflection coefficient becomes \(\frac2d-1<0\), and the off-diagonal one is \(\frac2d\in(0,1)\); this is the precise sense in which the junction changes the short-scale kernel constants.

---

## 4. Fractional Green resistance: short scales, positivity and finiteness

### 4.1 Definition and basic consequences

For \(s>\frac12\) define \(R_s:\Gamma\times\Gamma\to\mathbb R\) by (0.3), with \(R_s(x,x)=0\). Because \(G_s\) is symmetric and continuous, \(R_s\) is symmetric and continuous. Moreover, from the eigenfunction expansion and the fact that \(\sum \lambda_\nu^{-s}\varphi_\nu(x)\varphi_\nu(y)\) converges absolutely,
\[
R_s(x,y)=\sum_{\nu\ge1}\lambda_\nu^{-s}\bigl(\varphi_\nu(x)-\varphi_\nu(y)\bigr)^2
\ge0 .
\tag{4.1}
\]
If \(x\ne y\) and \(R_s(x,y)=0\), then \(\varphi_\nu(x)=\varphi_\nu(y)\) for every \(\nu\ge1\). Also \(\varphi_0(x)=\varphi_0(y)\) because \(\varphi_0\) is constant. For every \(f\in\mathcal D(L)\), its eigenfunction expansion converges uniformly on \(\Gamma\): indeed, with \(c_\nu=\langle f,\varphi_\nu\rangle\), one has \(\sum_\nu\lambda_\nu^2|c_\nu|^2=\|Lf\|_2^2<\infty\), \(\sup_\nu\|\varphi_\nu\|_\infty<\infty\), and \(\sum_{\nu\ge1}\lambda_\nu^{-2}<\infty\) by (1.4), so \(\sum_\nu|c_\nu|\|\varphi_\nu\|_\infty\le(\sum\nu\lambda_\nu^2|c_\nu|^2)^{1/2}(\sum\nu\lambda_\nu^{-2})^{1/2}<\infty\). Hence \(f(x)-f(y)=\sum_\nu c_\nu(\varphi_\nu(x)-\varphi_\nu(y))=0\) for every \(f\in\mathcal D(L)\). Choosing \(f\in\mathcal D(L)\) with \(f(x)=0\), \(f(y)=1\) (possible on the connected graph) gives a contradiction. Hence
\[
R_s(x,y)>0\qquad(x\ne y),\qquad R_s(x,x)=0.
\tag{4.2}
\]
Thus for every \(s>\frac12\), \(R_s\) is a finite symmetric positive kernel on \(\Gamma\times\Gamma\).

### 4.2 Theorem C (short-scale resistance constants)

Let \(\frac12<s<1\), \(\alpha=2s-1\), \(c_s\) as in (0.8). Then (0.10) and (0.11) hold.

**Proof.** From (3.1) applied to \((j,x),(j,x)\), \((k,y),(k,y)\) and \((j,x),(k,y)\), we get
\[
G_s((j,x),(j,x))-G_s(v,v)
=c_s\Bigl(\frac2d-1\Bigr)(2x)^\alpha+O(x^2),
\]
\[
G_s((k,y),(k,y))-G_s(v,v)
=c_s\Bigl(\frac2d-1\Bigr)(2y)^\alpha+O(y^2),
\]
\[
G_s((j,x),(k,y))-G_s(v,v)
=c_s\Bigl[\delta_{jk}|x-y|^\alpha+\Bigl(\frac2d-\delta_{jk}\Bigr)(x+y)^\alpha\Bigr]+O\bigl((x+y)^2\bigr).
\]
Since \(G_s(v,v)\) cancels in the combination (0.3),
\[
\begin{aligned}
R_s((j,x),(k,y))
=c_s\Bigl[\Bigl(\frac2d-1\Bigr)2^\alpha(x^\alpha+y^\alpha)
&-2\delta_{jk}|x-y|^\alpha
-2\Bigl(\frac2d-\delta_{jk}\Bigr)(x+y)^\alpha\Bigr]
+O\bigl((x+y)^2\bigr).
\end{aligned}
\tag{4.3}
\]
For \(j\ne k\) (\(\delta_{jk}=0\)) this is
\[
R_s=c_s\Bigl[-\Bigl(1-\frac2d\Bigr)2^\alpha(x^\alpha+y^\alpha)
-\frac4d(x+y)^\alpha\Bigr]+O\bigl((x+y)^2\bigr).
\]
Since \(c_s<0\), this equals
\[
-2c_s(x+y)^\alpha\left[
2^{\alpha-1}\Bigl(1-\frac2d\Bigr)\bigl(t^\alpha+(1-t)^\alpha\bigr)+\frac2d
\right]+O\bigl((x+y)^2\bigr),
\]
with \(t=x/(x+y)\); this is \(\Phi^{\mathrm{diff}}_{d,\alpha}\).

For \(j=k\) (\(\delta_{jk}=1\)),
\[
R_s=c_s\Bigl[-\Bigl(1-\frac2d\Bigr)2^\alpha(x^\alpha+y^\alpha)
-2|x-y|^\alpha
+2\Bigl(1-\frac2d\Bigr)(x+y)^\alpha\Bigr]+O\bigl((x+y)^2\bigr),
\]
which, using again \(c_s<0\), becomes
\[
-2c_s(x+y)^\alpha\left[
|2t-1|^\alpha
+\Bigl(1-\frac2d\Bigr)\Bigl(2^{\alpha-1}(t^\alpha+(1-t)^\alpha)-1\Bigr)
\right]+O\bigl((x+y)^2\bigr),
\]
namely \(\Phi^{\mathrm{same}}_{d,\alpha}\). The \(O\)-terms in (0.10) are \(O(r^2)=O(r^\alpha r^{2-\alpha})\) with \(r=x+y\); dividing by \(r^\alpha\), the error is \(O(r^{2-\alpha})\), uniform as long as \(t\) stays away from the singularity of \(\Phi\) (and for \(j=k\), away from \(t=\frac12\) where the leading term vanishes). This proves (0.10).

Finally set \(y=0\) (the vertex). Both formulas give, at \(t=1\),
\[
\Phi^{\mathrm{diff}}_{d,\alpha}(1)=\Phi^{\mathrm{same}}_{d,\alpha}(1)
=2^{\alpha-1}\Bigl(1-\frac2d\Bigr)+\frac2d
=\frac2d+\Bigl(1-\frac2d\Bigr)2^{2s-2}=C_{d,s}.
\]
Since \(R_s\) is continuous up to the vertex, (0.11) follows. The bounds (0.12) are elementary: for \(d=2\), \(C_{2,s}=1\); for \(d>2\), \(2^{2s-2}\in(\frac12,1)\) when \(\frac12<s<1\), hence
\[
\frac12+\frac1d=\frac2d+\Bigl(1-\frac2d\Bigr)\frac12
<C_{d,s}<\frac2d+\Bigl(1-\frac2d\Bigr)\cdot1=1.
\]
The interior statement (0.13) follows from (4.3) with \(y=x_0\) and \(x=x_0+r\) after shifting the base point away from the vertex; equivalently, the leading singularity of \(G_s\) at a regular point is \(c_s|x-y|^\alpha\) with coefficient \(1\), so \(R_s=2G_s(x,x)-2G_s(x,y)=-2c_s|x-y|^\alpha+O(r^2)\). \(\square\)

---

## 5. The resolvent resistance and why \(R_s\) is a metric for \(\frac12<s<1\)

### 5.1 The resolvent kernel on a star graph

For \(t>0\), put \(\mu=\sqrt t\) and write
\[
h_t(z):=\cosh\mu(\ell-z),\qquad p_t(z):=\sinh(\mu z),\qquad
S:=\sinh(\mu\ell),\qquad C:=\cosh(\mu\ell).
\tag{5.1}
\]
Let \(G_t((j,x),(k,y))\) be the kernel of \((L+t)^{-1}\) on \(\Gamma\) (including the constant mode). Solving \((-d^2+\mu^2)u=\delta_y\) with Kirchhoff/Neumann conditions gives the exact formula
\[
G_t((j,x),(k,y))=
\begin{cases}
\dfrac{h_t(x)h_t(y)}{d\mu S C},&j\ne k,\\[3mm]
\dfrac{h_t(x_>)\,[\,h_t(x_<)+dS\,p_t(x_<)\,]}{d\mu S C},&j=k,
\end{cases}
\tag{5.2}
\]
where \(x_>=\max(x,y)\), \(x_<=\min(x,y)\). In particular \(G_t\) is symmetric, continuous on \(\Gamma\times\Gamma\), and strictly positive.

**Proof of (5.2).** Fix a source \(y\) on edge \(k\). On every edge \(j\ne k\) the function \(u_j(x)=G_t((j,x),(k,y))\) solves \((-d^2+\mu^2)u=0\) and satisfies \(u_j'(\ell)=0\), so \(u_j(x)=D_j h_t(x)\). At \(x=0\) continuity gives \(D_j=D\) independent of \(j\). On the source edge \(k\), for \(x<y\) write \(u_k(x)=D h_t(x)+E p_t(x)\) (the value at \(x=0\) is \(D C\), same as the other edges); the derivative at the vertex is \(D h_t'(0)+E p_t'(0)=-D\mu S+E\mu\). Kirchhoff at the vertex gives
\[
0=dD h_t'(0)+E p_t'(0)=-dD\mu S+E\mu\implies E=dD S.
\]
For \(x>y\), \(u_k(x)=C_1h_t(x)\). Continuity at \(y\) and the derivative jump \(u_k'(y+)-u_k'(y-)=-1\) give
\[
C_1=D\Bigl(1+dS\frac{p_t(y)}{h_t(y)}\Bigr).
\]
The jump equation yields
\[
-1=dD S\Bigl(\frac{p_t(y)h_t'(y)}{h_t(y)}-p_t'(y)\Bigr).
\]
Using \(h_t'(y)=-\mu\sinh\mu(\ell-y)\), \(p_t'(y)=\mu\cosh(\mu y)\), and the addition formula gives
\[
\frac{p_t(y)h_t'(y)}{h_t(y)}-p_t'(y)
=-\mu\frac{\sinh(\mu y)\sinh(\mu(\ell-y))+\cosh(\mu y)\cosh(\mu(\ell-y))}{\cosh(\mu(\ell-y))}
=-\mu\frac{\cosh(\mu\ell)}{h_t(y)}.
\]
Hence
\[
D=\frac{h_t(y)}{d\mu S C}.
\]
Substituting into \(u_j=D h_t(x)\) for \(j\ne k\) gives the first line of (5.2). For \(j=k\), if \(x>y\),
\[
u_k(x)=C_1h_t(x)
=\frac{h_t(y)+dS p_t(y)}{d\mu S C}\,h_t(x),
\]
and if \(x<y\), \(u_k(x)=D(h_t(x)+dS p_t(x))\). Both are the second line with \(x_>,x_<\) interchanged. \(\square\)

Define the **resolvent resistance**
\[
R_t(x,y):=G_t(x,x)+G_t(y,y)-2G_t(x,y)
=\sum_{\nu\ge1}\frac{\bigl(\varphi_\nu(x)-\varphi_\nu(y)\bigr)^2}{\lambda_\nu+t}.
\tag{5.3}
\]
(The constant mode cancels.) By (5.2), \(R_t\) is continuous and symmetric, and \(R_t(x,x)=0\).

### 5.2 Lemma 5.1 (the resolvent resistance is a metric for every \(t>0\))

For every \(t>0\) and all \(x,y,z\in\Gamma\),
\[
R_t(x,z)\le R_t(x,y)+R_t(y,z).
\tag{5.4}
\]
Moreover \(R_t(x,y)>0\) for \(x\ne y\).

**Proof.** First, (5.2) gives \(G_t(w,z)>0\) for all \(w,z\). Also \(w\mapsto G_t(w,z)\) attains its strict maximum at \(w=z\). Indeed, \(w\mapsto u(w)=G_t(w,z)\) solves \((-d^2+t)u=0\) away from \(z\), satisfies Kirchhoff at \(v\) and Neumann at leaves. If \(u\) had a maximum at a point \(m\ne z\):
- at an interior point \(m\) of an edge, \(u''(m)\le0\) at a maximum, while \(u''(m)=t u(m)>0\) because \(u>0\), a contradiction;
- at a leaf, with inward coordinate \(s=\ell-x\), \(u'(m)=0\) and \(u''(m)=t u(m)>0\), so \(u(m-s)=u(m)+\frac12 t u(m)s^2+o(s^2)>u(m)\), contradiction;
- at the vertex \(v\), for each incident edge \(j\), \(f_j(x):=u_j(x)-u(v)\le0\), \(f_j(0)=0\), hence \(f_j'(0)\le0\); the Kirchhoff condition \(\sum f_j'(0)=0\) forces \(f_j'(0)=0\). Then \(f_j''(0)=u_j''(0)=t u(v)>0\) (again \(u(v)>0\)), so \(f_j(x)=\frac12 t u(v)x^2+o(x^2)>0\) for small \(x>0\), contradiction.
Thus the maximum is at \(z\). If equality \(u(m)=u(z)\) held at some \(m\ne z\), the same local argument would force \(u\) constant on the connected graph, contradicting \((-d^2+t)u=\delta_z\). Hence
\[
G_t(w,z)<G_t(z,z)\qquad(w\ne z).
\tag{5.5}
\]

Now fix distinct interior points \(x,y,z\) not at vertices or leaves (the general case follows by continuity). Put
\[
H(w):=G_t(w,z)-G_t(w,y).
\]
Then \((-d^2+t)H=\delta_z-\delta_y\), and
\[
R_t(x,y)+R_t(y,z)-R_t(x,z)=2\bigl(H(x)-H(y)\bigr).
\tag{5.6}
\]
Indeed, expanding the definitions and using symmetry of \(G_t\),
\[
\begin{aligned}
R_t(x,y)+R_t(y,z)-R_t(x,z)
&=2\bigl(G_t(y,y)+G_t(x,z)-G_t(x,y)-G_t(y,z)\bigr)\\
&=2\bigl(H(x)-H(y)\bigr).
\end{aligned}
\]
It remains to show \(H(x)\ge H(y)\) for every \(x\), i.e. that \(H\) attains its minimum at \(y\).

Integrating \((-d^2+t)H=\delta_z-\delta_y\) over \(\Gamma\) and using Kirchhoff at \(v\) and Neumann at leaves gives
\[
t\int_\Gamma H\,d\mathrm{vol}=0\implies \int_\Gamma H=0.
\]
So \(H\) is not identically zero and attains a negative global minimum. By (5.5), \(H(y)=G_t(y,z)-G_t(y,y)<0\) and \(H(z)=G_t(z,z)-G_t(z,y)>0\). Let \(m\) be a global minimum of \(H\). Since the minimum is negative, \(m\ne z\). Suppose \(m\ne y\). Then \(m\) is not a source, so \((-d^2+t)H=0\) near \(m\):
- an interior point cannot be a minimum because \(H''(m)\ge0\) but \(H''(m)=tH(m)<0\);
- a leaf cannot be a minimum because \(H'(\ell)=0\) and \(H''(\ell)=tH(\ell)<0\), giving \(H(\ell-s)<H(\ell)\) for small \(s>0\);
- at the vertex \(v\), put \(f_j(x):=H_j(x)-H(v)\ge0\), \(f_j(0)=0\), so \(f_j'(0)\ge0\); Kirchhoff gives \(\sum f_j'(0)=0\), hence \(f_j'(0)=0\). Since \((-d^2+t)H=0\) on the edge near \(0\), \(H_j''(0)=tH(v)<0\), so \(f_j(x)=\frac12 tH(v)x^2+o(x^2)<0\) for small \(x>0\), contradiction.
Thus the minimum is at \(y\). Consequently \(H(x)\ge H(y)\) for all \(x\), and (5.6) gives (5.4).

Finally, strict positivity \(R_t(x,y)>0\) for \(x\ne y\) follows from (5.3): if \(R_t(x,y)=0\), then \(\varphi_\nu(x)=\varphi_\nu(y)\) for all \(\nu\ge1\) and also for \(\nu=0\); the uniform eigenfunction expansion of functions in \(\mathcal D(L)\) used in §4.1 then gives \(f(x)=f(y)\) for all \(f\in\mathcal D(L)\), impossible for \(x\ne y\). \(\square\)

### 5.3 The integral representation of \(R_s\)

For \(0<s<1\) and \(\lambda>0\),
\[
\lambda^{-s}=\frac{\sin(\pi s)}{\pi}\int_0^\infty \frac{t^{-s}}{\lambda+t}\,dt.
\tag{5.7}
\]
Combining this with (4.1) and Tonelli's theorem (all summands are nonnegative) gives, for every \(x\ne y\),
\[
R_s(x,y)=\frac{\sin(\pi s)}{\pi}\int_0^\infty t^{-s}R_t(x,y)\,dt\in[0,\infty].
\tag{5.8}
\]
We now check the convergence for \(\frac12<s<1\).
- As \(t\downarrow0\), \(1/(\lambda_\nu+t)\uparrow1/\lambda_\nu\), so by monotone convergence \(R_t(x,y)\uparrow R_1(x,y)\) for \(x\ne y\). This limit is finite (indeed equal to the tree distance; see §6.1 below). In particular \(R_t(x,y)\le R_1(x,y)\) for all \(t>0\), so \(\int_0^1 t^{-s}R_t(x,y)\,dt<\infty\) because \(s<1\).
- As \(t\to\infty\), the spectral bounds \(|\varphi_\nu|\le C\) and (1.4) give
  \[
  G_t(w,w)=\frac1{d\ell t}+\sum_{\nu\ge1}\frac{\varphi_\nu(w)^2}{\lambda_\nu+t}
  \le \frac1{d\ell t}+C\sum_{n\ge1}\frac1{(n\pi/\ell)^2+t}
  \le C_t t^{-1/2}\qquad(t\ge1)
  \]
  for a constant \(C_t\) depending only on \(d,\ell\). Since \(G_t\ge0\),
  \[
  R_t(x,y)\le G_t(x,x)+G_t(y,y)\le C' t^{-1/2}\qquad(t\ge1).
  \]
  Hence \(\int_1^\infty t^{-s}R_t(x,y)\,dt\le C'\int_1^\infty t^{-s-1/2}\,dt<\infty\) exactly when \(s>\frac12\).
Thus (5.8) is a finite identity for \(\frac12<s<1\).

### 5.4 Proof of metricity for \(\frac12<s<1\)

Let \(x,y,z\in\Gamma\). By Lemma 5.1, \(R_t(x,z)\le R_t(x,y)+R_t(y,z)\) for every \(t>0\). Multiply by \(t^{-s}\sin(\pi s)/\pi>0\), integrate over \(t\in(0,\infty)\) and use (5.8):
\[
R_s(x,z)\le R_s(x,y)+R_s(y,z).
\]
Together with (4.2), this proves that \(R_s\) is a metric for every \(\frac12<s<1\). \(\square\)

---

## 6. Order one and above: tree distance and failure of metricity

### 6.1 Corollary 6.1 (order \(1\): exact tree distance)

Let \(d_\Gamma\) be the path metric on the star graph: if \(x,y\) lie on the same edge then \(d_\Gamma=|x-y|\); if they lie on different edges then \(d_\Gamma=x+y\); if one is the vertex then \(d_\Gamma=x\). Then
\[
\boxed{\ R_1\bigl((j,x),(k,y)\bigr)=d_\Gamma\bigl((j,x),(k,y)\bigr).\ }
\tag{6.1}
\]
In particular \(R_1\) is a metric.

**Proof.** From (5.2) and (5.3),
\[
R_t=\frac{(h_t(x)-h_t(y))^2+dS\bigl(h_t(x)p_t(x)+h_t(y)p_t(y)\bigr)
-2dS\,\mathbf 1_{j=k}\,h_t(x_>)p_t(x_<)}{d\mu S C},
\]
where \(x_>=\max(x,y)\), \(x_<=\min(x,y)\). Letting \(\mu\downarrow0\) (i.e. \(t\downarrow0\)), using
\[
h_t(x)=1+O(\mu^2),\quad p_t(x)=\mu x+O(\mu^3),\quad
S=\mu\ell+O(\mu^3),\quad C=1+O(\mu^2),
\]
the numerator is \(d\mu^2\ell(x+y)\) if \(j\ne k\), and \(d\mu^2\ell|x-y|\) if \(j=k\), up to \(O(\mu^4)\). Dividing by \(d\mu S C=d\mu^2\ell+O(\mu^4)\) gives, as \(\mu\downarrow0\),
\[
\lim_{t\downarrow0}R_t((j,x),(k,y))=
\begin{cases}
x+y,&j\ne k,\\
|x-y|,&j=k,
\end{cases}
\]
which is \(d_\Gamma\). On the other hand, by monotone convergence in (5.3),
\(\lim_{t\downarrow0}R_t=R_1\) for \(x\ne y\). This proves (6.1); the diagonal values are \(0\). \(\square\)

### 6.2 Theorem G (interior diagonal singularity for \(s>1\))

Fix an edge \(j\), a point \(x_0\in(0,\ell)\), and let \(r\to0\) with \(x_0+r\in(0,\ell)\). Then (0.15)--(0.16) hold.

**Proof.** Let \(a_0=x_0/\ell\), \(b=a_0+h\) with \(h=r/\ell\). For \(j=k\), (0.6) gives
\[
G_s((j,x),(j,y))=\frac{\ell^{p-1}}{\pi^p}K_p(a,b),
\]
where
\[
K_p(a,b):=\frac{F_p(a-b)+F_p(a+b)}{d}
+\Bigl(1-\frac1d\Bigr)\bigl(H_p(a-b)-H_p(a+b)\bigr).
\tag{6.2}
\]
Then
\[
R_s((j,x_0),(j,x_0+r))
=\frac{\ell^{p-1}}{\pi^p}\Bigl(K_p(a_0,a_0)+K_p(a_0+h,a_0+h)-2K_p(a_0,a_0+h)\Bigr).
\tag{6.3}
\]

*(i) \(1<s<\frac32\) (\(2<p<3\)).* By Lemma 2.1(3), near \(a=b\),
\[
F_p(a-b)=\zeta(p)+c_p^{(0)}|a-b|^{p-1}+S_F(a-b),\qquad
H_p(a-b)=H_p(0)+c_p^{(0)}|a-b|^{p-1}+S_H(a-b),
\]
where \(S_F,S_H\) are \(C^2\) near \(0\) (their Taylor series begin with constants and quadratic terms), while \(F_p(a+b)\) and \(H_p(a+b)\) are \(C^\infty\) near \(a+b=2a_0\in(0,2)\) because the polylogarithm is analytic away from \(1\bmod 2\pi i\). Hence \(K_p(a,b)\) can be decomposed near the diagonal as
\[
K_p(a,b)=S(a,b)+c_p^{(0)}|a-b|^{p-1},
\tag{6.4}
\]
where \(S\) is symmetric and \(C^2\) near \((a_0,a_0)\). Since \(S\) is symmetric, \(S(a_0,a_0)+S(b,b)-2S(a_0,b)=O(|b-a_0|^2)\). Substituting into (6.3) yields
\[
R_s=\frac{\ell^{p-1}}{\pi^p}\left[-2c_p^{(0)}\Bigl|\frac r\ell\Bigr|^{p-1}+O(r^2)\right]
=-2c_s|r|^{p-1}+O(r^2),
\]
because \(c_p^{(0)}/\pi^p=c_s\). Since \(p-1=2s-1\in(1,2)\), this is (0.15) in the range \(1<s<\frac32\).

*(ii) \(s=\frac32\) (\(p=3\)).* By Lemma 2.1(5),
\[
F_3(a-b)=\zeta(3)-\frac{\pi^2}{2}|a-b|^2\log\frac1{|a-b|}+O(|a-b|^2),
\]
\[
H_3(a-b)=7\zeta(3)-\frac{\pi^2}{2}|a-b|^2\log\frac1{|a-b|}+O(|a-b|^2),
\]
and again \(F_3(a+b),H_3(a+b)\) are smooth near \(2a_0\in(0,2)\). Thus
\[
K_3(a,b)=S(a,b)-\frac{\pi^2}{2}|a-b|^2\log\frac1{|a-b|},\qquad S\in C^2.
\]
Substituting into (6.3), the smooth symmetric part contributes \(O(r^2)\), while the singular part contributes
\[
\frac{\ell^2}{\pi^3}\left[-2\left(-\frac{\pi^2}{2}\frac{r^2}{\ell^2}\log\frac{\ell}{|r|}\right)\right]
=\frac{r^2}{\pi}\log\frac{\ell}{|r|}
=\frac{r^2}{\pi}\log\frac1{|r|}+O(r^2),
\]
which proves the second line of (0.15).

*(iii) \(s>\frac32\) (\(p>3\)).* By Lemma 2.1(6), \(F_p\) and \(H_p\) are \(C^2\), so \(K_p\) is \(C^2\) in a neighbourhood of \((a_0,a_0)\). Symmetry \(K_p(a,b)=K_p(b,a)\) gives at the diagonal
\[
K_{p,1}(a_0,a_0)=K_{p,2}(a_0,a_0),\qquad
K_{p,11}(a_0,a_0)=K_{p,22}(a_0,a_0).
\]
Taylor expansion of (6.3) in \(h=r/\ell\) therefore gives
\[
K_p(a_0,a_0)+K_p(a_0+h,a_0+h)-2K_p(a_0,a_0+h)
=K_{p,12}(a_0,a_0)h^2+o(h^2).
\tag{6.5}
\]
Now \(F_p''(\theta)=-\pi^2F_{p-2}(\theta)\), \(H_p''(\theta)=-\pi^2H_{p-2}(\theta)\) (differentiate the uniformly convergent Fourier series twice, using \(p-2>1\)). Hence
\[
\partial_a\partial_b K_p(a,b)\big|_{a=b=a_0}
=\pi^2\left\{
\frac1d\Bigl[\zeta(p-2)-F_{p-2}(2a_0)\Bigr]
+\Bigl(1-\frac1d\Bigr)\Bigl[H_{p-2}(0)+H_{p-2}(2a_0)\Bigr]
\right\}.
\]
Multiplying by \(\ell^{p-1}/\pi^p\cdot\ell^{-2}=\ell^{p-3}/\pi^p\) and putting \(p=2s\) gives (0.16). Positivity \(A_s(x_0)>0\) follows from the spectral identity
\[
A_s(x)=\frac12\partial_r^2R_s(x,x+r)\big|_{r=0}
=\sum_{\nu\ge1}\lambda_\nu^{-s}\bigl(\varphi_\nu'(x)\bigr)^2>0
\tag{6.6}
\]
(equivalently, divide (4.1) by \(r^2\) and let \(r\to0\); for each \(\nu\) the quotient tends to \(\lambda_\nu^{-s}\varphi_\nu'(x_0)^2\). To justify the interchange, split the sum at \(\lambda_\nu\sim r^{-2}\): below the split one uses \(|\varphi_\nu'|\le C\nu\) and \(\sum_{\nu\le r^{-1}}\nu^{2-2s}<\infty\) for \(s>\frac32\), while above the split one uses \(|\varphi_\nu(x_0)-\varphi_\nu(x_0+r)|\le\min(2\|\varphi_\nu\|_\infty,r\|\varphi_\nu'\|_\infty)\) and the tail \(r^{-2}\sum_{\nu>r^{-1}}\nu^{-2s}=O(r^{2s-3})\to0\).) The final series is a sum of nonnegative terms, and at least one derivative \(\varphi_\nu'(x_0)\) is nonzero (take an antisymmetric \(m=0\) eigenfunction with \(w^{(a)}_j\ne0\); its derivative contains \(\cos(\pi x_0/(2\ell))\ne0\) for \(x_0\in(0,\ell)\)). This proves (0.15) for \(s>\frac32\). \(\square\)

### 6.3 Failure of the triangle inequality for every \(s>1\)

Fix \(x_0\in(0,\ell)\), and let \(r>0\) be small. By Theorem G and its proof, the expansions are uniform for the three base points \(x_0-r,x_0,x_0+r\) in a fixed compact subinterval of \((0,\ell)\). Consider the triple \(x_0-r,x_0,x_0+r\).

- If \(1<s<\frac32\), let \(\alpha=2s-1\in(1,2)\). Then
  \[
  R_s(x_0,x_0\pm r)=-2c_s r^\alpha+O(r^2),\qquad
  R_s(x_0-r,x_0+r)=-2c_s(2r)^\alpha+O(r^2),
  \]
  with \(-2c_s>0\). The triangle inequality \(R_s(x_0-r,x_0+r)\le R_s(x_0-r,x_0)+R_s(x_0,x_0+r)\) would imply
  \[
  (-2c_s)(2^\alpha-2)r^\alpha\le O(r^2),
  \]
  impossible as \(r\downarrow0\) since \(\alpha>1\) and \(2^\alpha-2>0\).
- If \(s=\frac32\),
  \[
  R_s(x_0,x_0\pm r)=\frac{r^2}{\pi}\log\frac1r+O(r^2),\qquad
  R_s(x_0-r,x_0+r)=\frac{(2r)^2}{\pi}\log\frac1{2r}+O(r^2).
  \]
  Then
  \[
  R_s(x_0-r,x_0+r)-R_s(x_0-r,x_0)-R_s(x_0,x_0+r)
  =\frac{2r^2}{\pi}\log\frac1r-\frac{4r^2}{\pi}\log 2+O(r^2)>0
  \]
  for sufficiently small \(r>0\).
- If \(s>\frac32\), by (0.15) and continuity of \(A_s\),
  \[
  R_s(x_0,x_0\pm r)=A_s(x_0)r^2+o(r^2),\qquad
  R_s(x_0-r,x_0+r)=4A_s(x_0)r^2+o(r^2).
  \]
  Since \(A_s(x_0)>0\), the left side exceeds the sum of the two other sides for small \(r\).

Hence \(R_s\) fails the triangle inequality for every \(s>1\). \(\square\)

### 6.4 End of the proof of Theorem E (exact metricity range)

For \(\frac12<s<1\), metricity was proved in §5.4. At \(s=1\), \(R_1=d_\Gamma\) by Corollary 6.1, a metric. For \(s>1\), metricity fails by §6.3. For \(s\le\frac12\), the diagonal Green value \(G_s(v,v)\) is infinite by (0.7), so \(R_s\) is not a finite function on \(\Gamma\times\Gamma\) (and in particular not a metric). This proves (0.14). \(\square\)

---

## 7. Comparison with the interval and the circle; scope and limitations

### 7.1 Comparison

1. **Interval / circle.** For \(d=2\), the star \(\Gamma_{2,\ell}\) is the interval of length \(2\ell\) with Neumann endpoints at the two leaves (the vertex is its midpoint). Then \(C_{2,s}=1\), and (0.11) reduces to the regular interior formula (0.13). For the spectral fractional Green resistance on the circle \(S^1\), the archived Part VII and the accepted reports show the metricity range \(\frac12<s\le1\); the continuous star graph has the same range (Theorem E) but different short-scale constants at a vertex of degree \(d>2\): the factor \(C_{d,s}=\frac2d+(1-\frac2d)2^{2s-2}<1\).

2. **Order one.** At \(s=1\), \(R_1\) is exactly the tree distance on every star, independently of the degree, so \(C_{d,1}=1\). The vertex-dependent lowering is therefore a genuinely fractional phenomenon, strongest (among \(s\in(\frac12,1)\)) as \(s\downarrow\frac12\), where \(C_{d,\frac12}=\frac12+\frac1d\).

3. **Discrete versus continuous graphs.** The archived Part V treated discrete graph Laplacians \(L^s\) on finite graphs and compared discrete cycles with the circle spectrally. Here we work on a genuine one-dimensional metric graph with Kirchhoff conditions; the spectral dimension is still one, yielding the same finiteness threshold \(s=\frac12\) and the same metricity threshold \(s=1\), while the local junction constants (0.11) are new and depend on the degree.

### 7.2 Scope and limitations

- The exact spectral and polylogarithmic formulas (0.4)--(0.7), the short-scale constants (0.9)--(0.13), and the metricity range (0.14) are proved for the **compact star graph** with \(d\) equal edges of length \(\ell\), Kirchhoff condition at the unique vertex, and Neumann conditions at the leaves. General compact metric graphs (with several vertices, cycles, and non-commensurable edge lengths) are not treated; the heat-kernel/resolvent metricity argument (Lemma 5.1) applies on any compact metric graph with Kirchhoff conditions and \(t>0\), but the exact closed-form kernel and the explicit length-scale constants are star-specific.
- For \(s\le\frac12\), we prove that \(G_s(v,v)=\infty\); we do not attempt to define a renormalized resistance. For \(s>1\), we prove failure of the triangle inequality near regular interior points; we do not classify the exact set of triples that satisfy or violate it.
- No claim is made about heat-trace asymptotics, spectral zeta determinants, fractional curvature, or about the discrete graph Laplacian on the star (the discrete star has finite spectrum and is covered by archived Part V).
- No statement about non-Kirchhoff vertex conditions (delta or Dirichlet) or about higher-dimensional analogues is made.

---

## 8. Verification summary

The deterministic script `verify.py` (output saved in `verify_output.txt`) checks, using high-precision arithmetic and explicit trigonometric sums:

1. the eigenfunction formulas (1.3) (eigenvalue equation, boundary conditions, orthonormality);
2. the exact kernel formula (0.6) against direct spectral sums and the vertex value (0.7);
3. the small-argument expansions of \(F_p,H_p\) in Lemma 2.1, including the \(p=2\) Bernoulli formula and the \(p=3\) logarithmic coefficient;
4. the short-scale kernel expansion (3.1) and the \(O((x+y)^2)\) remainder;
5. the angular profiles (0.10) and the degree constant (0.11), including the degree-\(2\) reduction \(C_{2,s}=1\);
6. the screened kernel formula (5.2), the maximum property (5.5), and the metricity (5.4) of \(R_t\) on random deterministic triples;
7. the integral identity (5.8) by numerical quadrature, and metricity of \(R_s\) for \(\frac12<s\le1\) on deterministic triples;
8. the exact order-one identity (6.1);
9. the diagonal singularity (0.15) for \(1<s<\frac32\), \(s=\frac32\), and \(s>\frac32\), and explicit triangle-inequality violations for sample \(s>1\).

Every check passes; the saved output ends with `ALL CHECKS PASSED`.
