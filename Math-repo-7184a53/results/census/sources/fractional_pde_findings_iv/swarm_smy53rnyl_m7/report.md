# Zero optimal time radius of positivity for the time-fractional diffusion-wave equation on an interval: boundary-layer kernel negativity from the Mittag--Leffler Fourier cusp

**Member:** `m7` (swarm `smy53rnyl`, direction `d8`; target P2(ii), positivity-preserving cone / optimal time radius).
**Status:** complete analytic proof of Theorems A--B below; deterministic numerical corroboration in `verify.py` (21/21 checks, output ends in `ALL CHECKS PASSED`).

---

## 1. Setting and main results

Fix \(\alpha\in(1,2)\). On the interval \((0,\pi)\) consider the time-fractional diffusion-wave problem with the Dirichlet Laplacian \(A_D=-d^2/dx^2\),
\[
  {}^C D_{0+}^{\alpha}u + A_Du=0,\qquad t>0,
  \qquad u(\cdot,0)=u_0,\quad u_t(\cdot,0)=0,
  \qquad u(0,t)=u(\pi,t)=0 .
\tag{1.1}
\]
For \(u_0\in L^2(0,\pi)\) let \(C_\alpha(t)u_0:=u(\cdot,t)\) be its spectral (mild) solution operator (archived Theorem 2.2 of Part II, see `sources.md`). Thus, with \(\phi_k(x)=\sqrt{2/\pi}\sin(kx)\) and \(\lambda_k=k^2\),
\[
  C_\alpha(t)u_0=\sum_{k=1}^{\infty}
   E_\alpha(-k^2t^\alpha)\langle u_0,\phi_k\rangle\,\phi_k ,
\tag{1.2}
\]
and the solution has the integral representation
\[
  (C_\alpha(t)u_0)(x)=\int_0^\pi K_t(x,y)\,u_0(y)\,dy,
\qquad
  K_t(x,y)=\frac{2}{\pi}\sum_{k=1}^{\infty}
   E_\alpha(-k^2t^\alpha)\sin(kx)\sin(ky).
\tag{1.3}
\]
Here \(E_\alpha(z)=\sum_{n\ge0}z^n/\Gamma(\alpha n+1)\) is the Mittag--Leffler function.

Let
\[
  \mathcal N=\{u_0\in L^2(0,\pi): u_0\ge0\text{ a.e.}\},
  \qquad
  \mathcal P_t=\{u_0\in L^2(0,\pi): C_\alpha(t)u_0\ge0\text{ a.e.}\}.
\]
Thus \(\mathcal P_t\) is the positivity-preserving cone at time \(t\). Following the open point 3 of Part II (archive `smy3j7b6h/m3`), define the uniform positivity time radius
\[
  T_*(\alpha):=\sup\Bigl\{T\ge0:\ \mathcal N\subset\mathcal P_t
  \ \text{for every }t\in(0,T]\Bigr\}.
\tag{1.4}
\]
Part II proved the sharp first-mode threshold \(t_c(\alpha,\pi)=(x_c(\alpha))^{1/\alpha}\) for the single eigenmode \(\phi_1\) and left the behaviour of \(\mathcal P_t\) for general nonnegative data open. Our answer is:

> **Theorem A (zero uniform time radius).** For every \(\alpha\in(1,2)\),
> \[
>   T_*(\alpha)=0.
> \]
> More precisely, with \(z_0(\alpha)>0\) from Theorem B, for every \(z\in(0,z_0(\alpha)]\) there is \(h_0(\alpha,z)>0\) such that, for every \(0<h<h_0\), putting \(t=h^{2/\alpha}\) and \(x_h=\frac{zh}{2}\), the Dirichlet kernel (1.3) is strictly negative on the diagonal:
> \[
>   K_{h^{2/\alpha}}(x_h,x_h)\le -\frac{c_0\,z}{16\pi h}<0,
>   \qquad c_0:=-\frac{\pi}{\Gamma(1-\alpha)}>0.
> \tag{1.5}
> \]
> Consequently, for every sufficiently small \(h>0\) there is \(u_0\in C_c^\infty(0,\pi)\) with \(u_0\ge0\), \(u_0\not\equiv0\), such that
> \[
>   \bigl(C_\alpha(h^{2/\alpha})u_0\bigr)(x_h)<0.
> \tag{1.6}
> \]
> In particular \(\mathcal N\not\subset\mathcal P_t\) for \(t\) arbitrarily close to \(0\), so no positive uniform time radius exists. The same conclusion holds on every interval \((0,L)\) after rescaling.

The key mechanism is a cusp (linear \(| \eta|\) term with positive slope) at the origin of the Fourier transform of \(f(\xi)=E_\alpha(-\xi^2)\).

> **Theorem B (Mittag--Leffler Fourier cusp).** Let \(1<\alpha<2\), \(f(\xi):=E_\alpha(-\xi^2)\) (\(\xi\in\mathbb R\)), and
> \[
>   \widehat f(\eta):=\int_{\mathbb R} f(\xi)\,e^{-i\eta\xi}\,d\xi,\qquad
>   A:=\frac{1}{\Gamma(1-\alpha)}<0.
> \tag{1.7}
> \]
> Then \(f\in L^1(\mathbb R)\) is even, \(\widehat f\in C_0(\mathbb R)\cap L^1(\mathbb R)\) is even, and there is a finite constant \(C_R=C_R(\alpha)\ge0\) such that, as \(\eta\to0\),
> \[
>   \widehat f(\eta)=\widehat f(0)+c_0|\eta|+O(\eta^2),
>   \qquad c_0:=-\pi A=-\frac{\pi}{\Gamma(1-\alpha)}>0.
> \tag{1.8}
> \]
> More explicitly, with \(R(\xi):=f(\xi)-A/(1+\xi^2)\), one has
> \[
>   \widehat f(\eta)=\widehat f(0)+A\pi\bigl(e^{-|\eta|}-1\bigr)
>      +\bigl(\widehat R(\eta)-\widehat R(0)\bigr),
>   \qquad
>   \bigl|\widehat R(\eta)-\widehat R(0)\bigr|\le C_R\eta^2 .
> \tag{1.9}
> \]
> Hence, for every \(0<|\eta|\le z_0:=\min\bigl(1,\frac{c_0}{4C_R}\bigr)\) (any \(z_0\in(0,1]\) if \(C_R=0\)),
> \[
>   \widehat f(\eta)\ge \widehat f(0)+\frac{c_0}{4}|\eta|> \widehat f(0).
> \tag{1.10}
> \]
> Moreover there is \(M=M(\alpha)<\infty\) such that
> \[
>   |\widehat f(\eta)|\le \frac{M}{1+\eta^2}\qquad(\eta\in\mathbb R).
> \tag{1.11}
> \]

---

## 2. Proofs

### 2.1 Preliminaries from the archive

We use the following archived facts from Part II (`smy3j7b6h/m3/report.md`):

* **(F1) Real integral representation** (Lemma 3.1 there). For \(1<\alpha<2\) and \(x>0\),
  \[
    E_\alpha(-x)=\frac{2}{\alpha}e^{\,x^{1/\alpha}\cos(\pi/\alpha)}
      \cos\!\bigl(x^{1/\alpha}\sin(\pi/\alpha)\bigr)
      +\frac{x\sin(\pi\alpha)}{\pi}\int_0^\infty
      \frac{r^{\alpha-1}e^{-r}}
        {r^{2\alpha}+2x r^\alpha\cos(\pi\alpha)+x^2}\,dr .
    \tag{2.1}
  \]
* **(F2) Exact asymptotic** (Lemma 3.2 and Proposition 4.2 there). As \(x\to+\infty\),
  \[
    E_\alpha(-x)=\frac{1}{x\,\Gamma(1-\alpha)}+O(x^{-2}).
    \tag{2.2}
  \]
* **(F3) Spectral solution** (Theorem 2.2 there): for \(u_0\in L^2(0,\pi)\) and zero initial velocity, (1.2) defines the unique spectral mild solution of (1.1).

All other analytic ingredients are proved below. No numerical value enters the proof; `verify.py` only corroborates the statements.

### 2.2 The Fourier cusp: proof of Theorem B

Put \(f(\xi)=E_\alpha(-\xi^2)\) for \(\xi\in\mathbb R\). It is even and continuous (indeed entire in \(\xi\)); (F2) with \(x=\xi^2\) gives
\[
  f(\xi)=\frac{A}{\xi^2}+O(\xi^{-4}),\qquad |\xi|\to\infty,
  \qquad A=\frac{1}{\Gamma(1-\alpha)}<0,
\tag{2.3}
\]
so \(f\in L^1(\mathbb R)\). We also need derivative decay. Starting from (F1) with \(x=\xi^2\), set \(\theta=\pi/\alpha\) and make the substitution \(r=\xi^{2/\alpha}u\) in the integral. Since \(r^{\alpha-1}dr=\xi^2u^{\alpha-1}du\) and
\[
  r^{2\alpha}+2\xi^2r^\alpha\cos(\pi\alpha)+\xi^4
   =\xi^4\bigl(u^{2\alpha}+2u^\alpha\cos(\pi\alpha)+1\bigr),
\]
we obtain, for \(\xi>0\),
\[
  f(\xi)=T_1(\xi)+T_2(\xi),
\tag{2.4}
\]
where
\[
  T_1(\xi)=\frac{2}{\alpha}e^{\,\xi^{2/\alpha}\cos\theta}
     \cos\!\bigl(\xi^{2/\alpha}\sin\theta\bigr),
\qquad
  T_2(\xi)=\frac{\sin(\pi\alpha)}{\pi}\int_0^\infty
     \frac{u^{\alpha-1}e^{-\lambda u}}{q(u)}\,du,
\tag{2.5}
\]
with \(\lambda:=\xi^{2/\alpha}\) and
\[
  q(u):=u^{2\alpha}+2u^\alpha\cos(\pi\alpha)+1.
\]
For \(t=u^\alpha\ge0\),
\[
  q(u)=(t+\cos\pi\alpha)^2+\sin^2(\pi\alpha)\ge \sin^2(\pi\alpha)>0.
\tag{2.6}
\]
Since \(\cos\theta=\cos(\pi/\alpha)<0\), \(T_1\) and all its derivatives decay faster than any power of \(\xi^{-1}\) as \(\xi\to+\infty\).

Differentiating (2.5) under the integral is justified by (2.6) and the exponential decay \(e^{-\lambda u}\). For \(j=0,1,2\), every term in \(\partial_\xi^j[e^{-\lambda u}]\) is a polynomial in \(u\) whose coefficient of \(u^m\) is a product of derivatives \(\lambda^{(r)}\), and \(\lambda^{(r)}/\lambda=O(\xi^{-r})\). Using
\[
  \int_0^\infty u^{\alpha-1+m}e^{-\lambda u}\,du
   =\Gamma(\alpha+m)\lambda^{-\alpha-m},
\]
we get
\[
  T_2^{(j)}(\xi)=O(\xi^{-2-j}),\qquad j=0,1,2,\qquad \xi\to+\infty.
\tag{2.7}
\]
In particular \(T_2(\xi)=O(\xi^{-2})\), and expanding \(1/q(u)=1+O(u^\alpha)\) for small \(u\) (with the tail \(u\ge\delta\) giving \(O(e^{-\lambda\delta})\)) gives
\[
  T_2(\xi)=\frac{\sin(\pi\alpha)}{\pi}\Gamma(\alpha)\xi^{-2}+O(\xi^{-4})
   =A\,\xi^{-2}+O(\xi^{-4}),
\]
where \(\Gamma(\alpha)\Gamma(1-\alpha)=\pi/\sin(\pi\alpha)\) was used. This recovers (2.3). From (2.4), (2.7) and the exponential decay of \(T_1\), we obtain
\[
  f,\ f',\ f''\in L^1(\mathbb R),
  \qquad f^{(j)}(\xi)=O(\xi^{-2-j})\quad(j=0,1,2,\ |\xi|\to\infty).
\tag{2.8}
\]
Hence \(\widehat f\) is continuous and tends to \(0\) at infinity (Riemann--Lebesgue); two integrations by parts using (2.8) give, for some finite \(M_1\),
\[
  \widehat f(\eta)=\frac{1}{(i\eta)^2}\int_{\mathbb R}f''(\xi)e^{-i\eta\xi}\,d\xi,
  \qquad |\widehat f(\eta)|\le \frac{M_1}{\eta^2}\quad(\eta\ne0).
\tag{2.9}
\]
Together with the boundedness of \(\widehat f\) this yields (1.11) for a (possibly larger) \(M\); in particular \(\widehat f\in L^1(\mathbb R)\).

Now set
\[
  R(\xi):=f(\xi)-\frac{A}{1+\xi^2}.
\]
By (2.3) and the expansion \(A/(1+\xi^2)=A\xi^{-2}-A\xi^{-4}+O(\xi^{-6})\),
\[
  R(\xi)=O(\xi^{-4})\quad(|\xi|\to\infty),\qquad R\text{ continuous and even},
\]
so \(\xi^2R\in L^1(\mathbb R)\) and \(R\in L^1(\mathbb R)\). Therefore \(\widehat R\in C^2(\mathbb R)\) with
\[
  \widehat R''(\eta)=-\int_{\mathbb R}\xi^2R(\xi)e^{-i\eta\xi}\,d\xi,\qquad
  |\widehat R''(\eta)|\le \int_{\mathbb R}\xi^2|R(\xi)|\,d\xi=:C'_R ,
\]
and \(\widehat R'(0)=0\) because \(\widehat R\) is even. Taylor's formula gives
\[
  \bigl|\widehat R(\eta)-\widehat R(0)\bigr|\le \frac{C'_R}{2}\,\eta^2
   =:C_R\eta^2 .
\tag{2.10}
\]
Finally, the classical Fourier transform \(\int_{\mathbb R}e^{-i\eta\xi}(1+\xi^2)^{-1}d\xi=\pi e^{-|\eta|}\) gives
\[
  \widehat f(\eta)=\widehat R(\eta)+A\pi e^{-|\eta|}.
\]
Subtracting the value at \(\eta=0\), and noting that \(A<0\) so that \(c_0=-A\pi>0\),
\[
  \widehat f(\eta)-\widehat f(0)
   =\bigl[\widehat R(\eta)-\widehat R(0)\bigr]
     +c_0\bigl(1-e^{-|\eta|}\bigr).
\tag{2.11}
\]
For \(0\le u\le1\) one has \(\frac{u}{2}\le1-e^{-u}\le u\). Hence (2.10)--(2.11) yield, for \(0\le u\le1\),
\[
  \widehat f(u)-\widehat f(0)\ge \frac{c_0}{2}u-C_Ru^2,
  \qquad
  \widehat f(u)-\widehat f(0)\le c_0u+C_Ru^2.
\]
This proves (1.8), and (1.10) follows by taking \(0<u\le z_0=\min(1,c_0/(4C_R))\). Theorem B is proved. \(\square\)

### 2.3 Poisson summation and the Dirichlet image formula

Let \(h>0\). For \(k\in\mathbb Z\) we have \(f(hk)=O(k^{-2})\), so
\[
  S_h(\theta):=\sum_{k\in\mathbb Z} f(hk)e^{ik\theta}
\]
converges uniformly on \(\mathbb R\). On the other hand \(\widehat f(\eta)=O(\eta^{-2})\), so
\[
  T_h(\theta):=\frac1h\sum_{m\in\mathbb Z}
     \widehat f\!\left(\frac{\theta+2\pi m}{h}\right)
\]
also converges uniformly. Both are continuous \(2\pi\)-periodic functions. For \(n\in\mathbb Z\),
\[
  \frac{1}{2\pi}\int_{-\pi}^{\pi}S_h(\theta)e^{-in\theta}d\theta=f(hn),
\]
while, splitting the \(\theta\)-integral over translates of \([-\pi,\pi]\) and substituting \(\eta=(\theta+2\pi m)/h\),
\[
  \frac{1}{2\pi}\int_{-\pi}^{\pi}T_h(\theta)e^{-in\theta}d\theta
   =\frac{1}{2\pi}\int_{\mathbb R}\widehat f(\eta)e^{-inh\eta}d\eta
   =f(hn),
\]
by Fourier inversion (valid since \(f,\widehat f\in L^1\)). The Fourier coefficients of \(S_h-T_h\) form an absolutely convergent sequence; hence all coefficients vanish and \(S_h\equiv T_h\).

Because \(f\) is even and \(S_h(\theta)=1+2\sum_{k\ge1}f(hk)\cos(k\theta)\),
\[
\begin{aligned}
  K_t(x,y)
   &=\frac{2}{\pi}\sum_{k\ge1}f(hk)\sin(kx)\sin(ky)
     =\frac{1}{\pi}\sum_{k\ge1}f(hk)\bigl[\cos(k(x-y))-\cos(k(x+y))\bigr] \\
   &=\frac{1}{2\pi}\bigl[S_h(x-y)-S_h(x+y)\bigr],
\end{aligned}
\]
and therefore
\[
  K_t(x,y)=\frac{1}{2\pi h}\sum_{m\in\mathbb Z}
  \left[
    \widehat f\!\left(\frac{x-y+2\pi m}{h}\right)
   -\widehat f\!\left(\frac{x+y+2\pi m}{h}\right)
  \right],
  \qquad h=t^{\alpha/2}.
\tag{2.12}
\]
The series in (2.12) is uniformly convergent, and (2.3) shows that the spectral series (1.3) is uniformly convergent in \((x,y)\), so \(K_t\) is continuous on \([0,\pi]^2\).

### 2.4 Boundary-layer negativity: proof of (1.5)

Fix \(z\in(0,z_0]\), with \(z_0\le1\) from Theorem B, and let \(0<h\le1\). Put
\[
  x_h=y_h:=\frac{zh}{2}\in(0,\pi/2).
\]
Then \(x_h-y_h=0\) and \(x_h+y_h=zh\). Formula (2.12) reads
\[
  K_{h^{2/\alpha}}(x_h,x_h)
   =\frac{1}{2\pi h}\sum_{m\in\mathbb Z}
    \left[
      \widehat f\!\left(\frac{2\pi m}{h}\right)
     -\widehat f\!\left(z+\frac{2\pi m}{h}\right)
    \right].
\tag{2.13}
\]
The \(m=0\) term is negative by (1.10):
\[
  \widehat f(0)-\widehat f(z)\le -\frac{c_0}{4}z.
\tag{2.14}
\]
For \(m\ne0\), using (1.11) and \(|z|\le1\), \(2\pi|m|/h\ge 2\pi/h\), and for \(h\le1\),
\[
  \left|z+\frac{2\pi m}{h}\right|\ge \frac{2\pi|m|}{h}-1\ge \frac{\pi|m|}{h}.
\]
Therefore
\[
  \left|\widehat f\!\left(\frac{2\pi m}{h}\right)\right|
    \le \frac{Mh^2}{4\pi^2m^2},
  \qquad
  \left|\widehat f\!\left(z+\frac{2\pi m}{h}\right)\right|
    \le \frac{Mh^2}{\pi^2m^2}.
\]
Since \(\sum_{m\ne0}m^{-2}=\pi^2/3\), the sum over \(m\ne0\) of the two
\(\widehat f\)-terms in the bracket of (2.13) is at most
\[
  Mh^2\left(\frac{1}{4\pi^2}+\frac{1}{\pi^2}\right)
   \sum_{m\ne0}\frac{1}{m^2}
  =\frac{5}{12}Mh^2.
\tag{2.15}
\]
Choose
\[
  h_0:=h_0(\alpha,z):=\min\left\{1,\sqrt{\frac{3c_0z}{10M}}\right\}>0 .
\]
Then for \(0<h<h_0\), (2.15) is at most \(c_0z/8\), and (2.13)--(2.14) give
\[
  K_{h^{2/\alpha}}(x_h,x_h)
   \le \frac{1}{2\pi h}\left(-\frac{c_0z}{4}+\frac{c_0z}{8}\right)
   =-\frac{c_0z}{16\pi h}<0.
\]
Taking e.g. \(z=\frac12z_0\) proves (1.5). \(\square\)

### 2.5 From the kernel to the cone: proof of Theorem A

Because \(K_t\) is continuous on \([0,\pi]^2\) and \(K_t(x_h,x_h)<0\), there is \(\delta>0\) with \(0<x_h-\delta<x_h+\delta<\pi\) such that
\[
  K_t(x_h,y)<0\qquad\text{for all }|y-x_h|<\delta,
\]
where \(t=h^{2/\alpha}\). Choose any nonzero \(\psi\in C_c^\infty(x_h-\delta,x_h+\delta)\) with \(\psi\ge0\). Then \(\psi\) vanishes near \(0,\pi\), so it is a smooth Dirichlet-compatible datum; by (1.2)--(1.3),
\[
  \bigl(C_\alpha(t)\psi\bigr)(x_h)
   =\int_0^\pi K_t(x_h,y)\psi(y)\,dy<0.
\]
Thus \(\psi\in\mathcal N\setminus\mathcal P_t\), and this happens for every \(t=h^{2/\alpha}\) with \(0<h<h_0\), i.e. for a sequence \(t\downarrow0\).

Given any \(T>0\), choose \(0<h<\min\{h_0,T^{\alpha/2}\}\). Then \(t=h^{2/\alpha}\in(0,T)\) and \(\mathcal N\not\subset\mathcal P_t\). Hence no \(T>0\) satisfies the defining property in (1.4), and \(T_*(\alpha)=0\). This proves Theorem A. \(\square\)

### 2.6 Scaling to a general interval

For \((0,L)\), set \(X=\pi x/L\), \(Y=\pi y/L\). The Dirichlet Laplacian eigenfunctions are \((\frac{2}{L})^{1/2}\sin(k\pi x/L)\), and
\[
  K_t^{(L)}(x,y)=\frac{\pi}{L}\,
    K_{\pi t^{\alpha/2}/L}^{(0,\pi)}(X,Y),
\]
where \(K_h^{(0,\pi)}\) denotes (1.3) with the parameter \(h=\pi t^{\alpha/2}/L\) (and time \(h^{2/\alpha}\)). Applying (1.5) with \(z=z_0(\alpha)/2\) at \(X_h=\frac{z}{2}\frac{\pi t^{\alpha/2}}{L}\), i.e. at
\[
  x_h=\frac{L}{\pi}X_h=\frac{z}{2}\,t^{\alpha/2},
\]
gives \(K_t^{(L)}(x_h,x_h)<0\) for all sufficiently small \(t\). The same continuity and bump argument then yields nonnegative smooth initial data with negative solution and hence zero uniform positivity time radius on \((0,L)\).

---

## 3. Deterministic numerical corroboration

`verify.py` (fixed 80-digit `mpmath` precision, fixed Gauss--Legendre grids, no randomness) checks 21 assertions and ends with `ALL CHECKS PASSED`. The main checks are:

1. **Cusp constants.** For \(\alpha=5/4,3/2,7/4\), it verifies \(A=1/\Gamma(1-\alpha)<0\), \(c_0=-\pi/\Gamma(1-\alpha)>0\), and the identity \(c_0=-\pi A\).
2. **Mittag--Leffler values.** It compares the series/asymptotic evaluator with independent quadrature of (F1) at five points; maximum discrepancy is \(<10^{-15}\) (in fact \(7\times10^{-63}\), \(2\times10^{-29}\), \(7\times10^{-17}\) for the three orders).
3. **Fourier cusp.** Using fixed Gauss--Legendre quadrature on \((0,100)\) after subtracting \(A/(1+\xi^2)\), it verifies \(\widehat f(0)=\pi/\Gamma(1-\alpha/2)\) and
   \[
     \frac{\widehat f(\eta)-\widehat f(0)}{\eta}\longrightarrow c_0>0
     \qquad(\eta\to0^+)
   \]
   numerically: for \(\alpha=3/2\), slopes at \(\eta=0.02,0.05\) are \(0.89422,0.90624\) against \(c_0=0.88623\); for \(\alpha=5/4\) the slopes are \(0.63715,0.63124\) against \(c_0=0.64092\); for \(\alpha=7/4\) the slopes are \(0.66361,0.68497\) against \(c_0=0.64988\). It also checks \(\widehat f(1/2)>\widehat f(0)\).
4. **Poisson image formula.** At \(\alpha=3/2,h=0.2,x=y=0.05\) (\(z=1/2\)), the spectral sum gives \(K=-0.4230229460\), while the \(m=0\) image term \(\frac{1}{2\pi h}(\widehat f(0)-\widehat f(1/2))=-0.4230227995\); the \(1.5\times10^{-7}\) difference is the quadrature accuracy of the independent transform, and higher image terms are negligible.
5. **Kernel negativity and exact \(1/h\) scaling.** Evaluating the spectral tail rigorously with polylogarithms gives, at \(x_h=z h/2\) with \(z=1/2\),
   \[
   \begin{array}{c|c|c}
   \alpha & h & h\,K_{h^{2/\alpha}}(x_h,x_h)\\ \hline
   5/4 & 0.1,\ 0.05 & -0.03913930092\\
   3/2 & 0.2,\ 0.1,\ 0.05 & -0.08460458920\\
   7/4 & 0.1,\ 0.05 & -0.09444646269
   \end{array}
   \]
   All are strictly below the analytic bound \(-c_0z/(16\pi)\) and agree to 10 digits across \(h\), corroborating the boundary-layer \(1/h\) law. For \(\alpha=3/2,h=0.1\), \(K_t(x_h,y)<0\) at \(y=0.8x_h,x_h,1.2x_h\), confirming the continuity argument used for (1.6).

Numerical evidence here is only corroboration: Theorems A and B are proved analytically in Section 2 without using any floating-point input.

---

## 4. Scope and limitations

* We prove \(T_*(\alpha)=0\), not a full pointwise characterisation of the cone \(\mathcal P_t\) for a fixed \(t>0\). The theorem identifies a concrete boundary layer \(x_h=O(h)=O(t^{\alpha/2})\) in which \(K_t\) is negative of order \(h^{-1}\), and hence \(u_0\in\mathcal N\) cannot be arbitrary near that layer. The exact membership criterion for signed data remains the integral inequality (1.3).
* The result is stated for the Dirichlet spectral Laplacian on an interval and zero initial velocity. The same small-time cusp mechanism applies to general domains in the interior/image formula (with boundary curvature corrections), but we do not carry out the multidimensional version here.
* The counterexample datum \(\psi\) depends on \(h\) (hence on \(t\)); for each fixed smooth nonnegative \(u_0\) one has \(C_\alpha(t)u_0\to u_0\) as \(t\downarrow0\), so positivity holds for small time for that fixed datum. This is compatible with \(T_*=0\), because the radius quantifies over all nonnegative data at each \(t\).
* We do not claim anything about whether \(\mathcal P_t\) might contain \(\mathcal N\) at some isolated intermediate time \(t>0\); the zero-radius conclusion only uses the arbitrarily small \(t\) regime. (In fact the kernel is also negative for large times by the archived algebraic tail, but intermediate times are not needed.)
* No literature-priority claim is made.

---

## 5. Files

* `report.md` — this file (complete proof).
* `sources.md` — separation of archived, classical, and new inputs.
* `verify.py`, `verify_output.txt` — deterministic checks (21/21, ending in `ALL CHECKS PASSED`).
