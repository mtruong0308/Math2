# Fractional Laplacian on the circle, Jacobi theta kernels, and fractional Lambert series

**Member m7, packet P6, swarm smy4v4gqj.**

All identities below are unconditional unless explicitly marked as asymptotic. The numerical signatures are checked in `verify.py`; the final line of `verify_output.txt` is `ALL CHECKS PASSED`. Imported standard facts are listed in `sources.md`.

## 0. Conventions

Let \(\mathbb T=\mathbb R/\mathbb Z\). For \(f\in L^1(\mathbb T)\) write
\[
  f(x)=\sum_{n\in\mathbb Z}\widehat f(n)e^{2\pi i n x},
  \qquad
  \widehat f(n)=\int_0^1 f(x)e^{-2\pi i n x}\,dx .
\]
The circle Laplacian \(\Delta_{\mathbb T}=\partial_x^2\) has eigenvalue \(-(2\pi n)^2\) on \(e^{2\pi i n x}\).
For \(s>0\) define the **spectral fractional Laplacian**
\[
  L_s:=(-\Delta_{\mathbb T})^{s/2},
  \qquad
  \widehat{L_s f}(n)=(2\pi|n|)^s\widehat f(n);
\]
the zero mode is annihilated for every \(s>0\). For \(0<s<2\) this agrees on smooth periodic functions with the periodic Riesz integral operator of Theorem 1.

We also use the theta kernel (heat kernel on the line, periodized with period \(1\))
\[
  \vartheta(x,t):=\sum_{n\in\mathbb Z}e^{-\pi t(x+n)^2},
  \qquad t>0,\quad x\in\mathbb R .
\]
The Jacobi theta \((\cdot;\cdot)_\infty\), Hurwitz zeta \(\zeta(w,a)\), polylogarithm \(\operatorname{Li}_\nu\), and Bernoulli polynomial \(B_2(x)=x^2-x+\tfrac16\) are standard. Whenever \(\vartheta\) or \(\Theta\) is positive, logarithms are the real ones; no branch ambiguity occurs.

---

## 1. Riesz representation, periodic kernel, and the critical kernel \(s=1\)

### Theorem 1.1 (integral representation and kernel)
Let \(0<s<2\) and put
\[
  a_s:=\frac{2^s\Gamma\!\left(\frac{1+s}{2}\right)}
              {\sqrt{\pi}\,|\Gamma(-s/2)|}
      =\frac{s\,2^{s-1}\Gamma\!\left(\frac{1+s}{2}\right)}
             {\sqrt{\pi}\,\Gamma(1-s/2)}.
\tag{1.1}
\]
Then for every \(f\in C^\infty(\mathbb T)\) and \(x\in\mathbb R\),
\[
  L_s f(x)
  =a_s\,\operatorname{PV}\!\int_{\mathbb R}
      \frac{f(x)-f(x-u)}{|u|^{1+s}}\,du
  =a_s\,\operatorname{PV}\!\int_{-1/2}^{1/2}
      \bigl(f(x)-f(x-u)\bigr)K_s(u)\,du ,
\tag{1.2}
\]
where
\[
  K_s(u):=\sum_{k\in\mathbb Z}|u+k|^{-1-s},
  \qquad u\in\mathbb R\setminus\mathbb Z .
\tag{1.3}
\]
The periodic series \(K_s(u)\) converges absolutely for \(u\notin\mathbb Z\) and \(s>0\). At rational points \(u=r/N\), \(1\le r\le N-1\),
\[
  K_s(r/N)=\zeta\!\left(1+s,\frac rN\right)
          +\zeta\!\left(1+s,1-\frac rN\right).
\tag{1.4}
\]
In particular \(a_1=1/\pi\), \(K_1(u)=\pi^2\csc^2(\pi u)\), and
\[
  L_1 f(x)
  =\pi\,\operatorname{PV}\!\int_{-1/2}^{1/2}
      \frac{f(x)-f(x-u)}{\sin^2(\pi u)}\,du
  =H(f')(x),
\tag{1.5}
\]
where the periodic Hilbert transform \(H\) has Fourier multiplier \(-i\operatorname{sgn}(n)\). Moreover, for \(u\in(0,1)\),
\[
  K_1(u)=\pi^2\csc^2(\pi u)
  =\sum_{k\in\mathbb Z}\frac1{(u+k)^2}.
\tag{1.6}
\]

**Proof.** The Fourier transform of the one-dimensional Riesz kernel gives, for \(0<s<2\),
\[
  a_s\int_{\mathbb R}\frac{1-e^{-i\xi u}}{|u|^{1+s}}\,du=|\xi|^s.
\tag{1.7}
\]
Indeed, splitting into real and imaginary parts,
\[
  a_s\int_{\mathbb R}\frac{1-\cos(\xi u)}{|u|^{1+s}}\,du
  =a_s\,\frac{\pi|\xi|^s}{\Gamma(1+s)\sin(\pi s/2)}=|\xi|^s,
\]
using
\(\int_0^\infty (1-\cos v)v^{-1-s}\,dv=\frac{\pi}{2\Gamma(1+s)\sin(\pi s/2)}\)
and
\(|\Gamma(-s/2)|=2\Gamma(1-s/2)/s\) together with the reflection formula.
For a periodic exponential \(f(x)=e^{2\pi i n x}\), (1.2) therefore gives the multiplier \((2\pi|n|)^s\). To pass from the line integral to the circle integral, write \(u=z+k\), \(z\in[-1/2,1/2]\), and use periodicity of \(f\); this produces \(K_s(z)\). Formula (1.4) follows by splitting \(k\ge0\) and \(k\le-1\):
\[
  \sum_{k\ge0}(k+r/N)^{-1-s}
  +\sum_{j\ge1}(j-r/N)^{-1-s}
  =\zeta(1+s,r/N)+\zeta(1+s,1-r/N).
\]
At \(s=1\), (1.4) and the Hurwitz reflection identity
\(\zeta(2,z)+\zeta(2,1-z)=\pi^2\csc^2(\pi z)\) give (1.6); \(a_1=1/\pi\) gives (1.5). The Hilbert-transform representation is immediate from the Fourier multipliers. \(\square\)

**Remark.** For \(s=1\), the kernel in (1.5) is also obtained by periodizing the real-line Cauchy/Riesz kernel \(\pi^{-1}|u|^{-2}\) (finite part). This is the critical order because the generator is the square root of the Laplacian.

---

## 2. Fractional Laplacian of the Jacobi theta kernel

### Theorem 2.1 (dual fractional theta identity)
Let \(t>0\), \(x\in\mathbb R\), and \(s>0\). Then
\[
  \vartheta(x,t)
  =t^{-1/2}\sum_{m\in\mathbb Z}e^{-\pi m^2/t}e^{2\pi i m x},
\tag{2.1}
\]
and, for the spectral fractional Laplacian \(L_s\),
\[
  \boxed{\;
  L_s\vartheta(x,t)
  =(2\pi)^s t^{-1/2}
    \sum_{m\in\mathbb Z}|m|^s e^{-\pi m^2/t}e^{2\pi i m x}
  \;}
\tag{2.2}
\]
where the \(m=0\) term is \(0\) because \(s>0\). The series in (2.2) converges absolutely and locally uniformly in \(t>0\), \(x\in\mathbb C\). For \(0<s<2\), (2.2) is equivalently the integral formula (1.2) applied to \(\vartheta(\cdot,t)\).

In particular:
\[
  L_2\vartheta(x,t)=-\partial_x^2\vartheta(x,t),
  \qquad
  \lim_{s\to0^+}L_s\vartheta(x,t)
  =\vartheta(x,t)-t^{-1/2},
\tag{2.3}
\]
and at \(x=0\)
\[
  L_s\vartheta(0,t)
  =(2\pi)^s t^{-1/2}F_s(1/t),
  \qquad
  F_s(u):=2\sum_{m=1}^{\infty}m^s e^{-\pi m^2u}.
\tag{2.4}
\]

**Proof.** The Fourier coefficient of \(\vartheta(\cdot,t)\) at \(m\) is
\[
  \widehat\vartheta(m,t)
  =\int_0^1\sum_{n\in\mathbb Z}e^{-\pi t(x+n)^2}e^{-2\pi i m x}\,dx
  =\int_{\mathbb R}e^{-\pi t y^2}e^{-2\pi i m y}\,dy
  =t^{-1/2}e^{-\pi m^2/t},
\]
which is Poisson summation (or the Gaussian Fourier transform). This proves (2.1). Applying the Fourier multiplier \((2\pi|m|)^s\) gives (2.2). The statements (2.3) are immediate from the Fourier series: \(s=2\) gives the multiplier \((2\pi m)^2\); as \(s\to0^+\) every nonzero mode tends to \(1\) while the zero mode stays \(0\). \(\square\)

**Corollary 2.2 (fractional Laplacian of a single Gaussian).** For \(s>0\) and \(t>0\),
\[
  (-\Delta_{\mathbb R})^{s/2}\!\left(e^{-\pi t x^2}\right)\big|_{x=0}
  =2^s\pi^{(s-1)/2}\Gamma\!\left(\frac{1+s}{2}\right)t^{s/2}.
\tag{2.5}
\]
This is exactly the leading \(t\to\infty\) coefficient of \(L_s\vartheta(0,t)\) in (6.4) below.

**Proof.** With the Fourier convention \(\widehat f(\xi)=\int_{\mathbb R}e^{-i\xi y}f(y)dy\),
\(\widehat{e^{-\pi t y^2}}(\xi)=t^{-1/2}e^{-\xi^2/(4\pi t)}\), and
\[
  (-\Delta_{\mathbb R})^{s/2}f(0)
  =\frac1{2\pi}\int_{\mathbb R}|\xi|^s\widehat f(\xi)\,d\xi.
\]
Substituting \(v=\xi^2/(4\pi t)\) and using \(\Gamma((1+s)/2)\) gives (2.5). \(\square\)

---

## 3. Balakrishnan representation, fractional heat kernels, and the critical \(s=1\) Lambert identity

Let \(A:=-\Delta_{\mathbb T}\). For \(0<\beta<1\) one has the spectral Balakrishnan formula
\[
  A^\beta f=\frac{\beta}{\Gamma(1-\beta)}
  \int_0^\infty (f-e^{-uA}f)u^{-1-\beta}\,du ,
\tag{3.1}
\]
valid for \(f\in C^\infty(\mathbb T)\); for an eigenvalue \(\lambda>0\), both sides equal \(\lambda^\beta\).

### Theorem 3.1 (heat-smoothed theta and Balakrishnan)
For \(0<s<2\), put \(\beta=s/2\). Then for \(t>0\), \(x\in\mathbb R\),
\[
  e^{-uA}\vartheta(x,t)
  =(1+4\pi u t)^{-1/2}
    \sum_{n\in\mathbb Z}
      \exp\!\left(-\frac{\pi t(x+n)^2}{1+4\pi u t}\right)
\tag{3.2}
\]
and
\[
  L_s\vartheta(x,t)
  =\frac{s/2}{\Gamma(1-s/2)}
    \int_0^\infty
      \frac{\vartheta(x,t)-e^{-uA}\vartheta(x,t)}
           {u^{1+s/2}}\,du .
\tag{3.3}
\]
Both (3.2) and (3.3) converge absolutely for the indicated parameters.

**Proof.** On Fourier modes, \(e^{-uA}\) multiplies the \(m\)-th coefficient of \(\vartheta\) by \(e^{-(2\pi m)^2u}\), giving
\[
  e^{-uA}\vartheta(x,t)
  =t^{-1/2}\sum_m e^{-\pi m^2(1/t+4\pi u)}e^{2\pi i m x}.
\]
Applying Poisson summation in the \(m\)-variable with parameter \(a=1/t+4\pi u\) yields (3.2). Combining with (3.1) gives (3.3). \(\square\)

### Theorem 3.2 (periodized fractional heat kernels)
For \(0<s\le2\) and \(v>0\), define
\[
  p_v^{(s)}(y):=\frac1{2\pi}\int_{\mathbb R}e^{-v|\xi|^s}e^{iy\xi}\,d\xi ,
  \qquad
  P_v^{(s)}(x):=\sum_{n\in\mathbb Z}p_v^{(s)}(x+n).
\tag{3.4}
\]
Then \(P_v^{(s)}\) is the heat kernel of \(e^{-vL_s}\) on \(\mathbb T\):
\[
  \boxed{\;
  P_v^{(s)}(x)
  =\sum_{m\in\mathbb Z}e^{-v(2\pi|m|)^s}e^{2\pi i m x}
  =1+2\sum_{m=1}^{\infty}e^{-v(2\pi m)^s}\cos(2\pi m x).
  \;}
\tag{3.5}
\]
Two special cases are exact:
\[
  s=2:\qquad
  P_v^{(2)}(x)=\frac1{2\sqrt{\pi v}}
    \sum_{n\in\mathbb Z}e^{-(x+n)^2/(4v)}
  =(4\pi v)^{-1/2}\vartheta\!\left(x,\frac1{4\pi v}\right),
\tag{3.6}
\]
\[
  s=1:\qquad
  p_v^{(1)}(y)=\frac{v}{\pi(y^2+v^2)} ,
  \qquad
  P_v^{(1)}(x)
  =\frac{\sinh(2\pi v)}{\cosh(2\pi v)-\cos(2\pi x)} .
\tag{3.7}
\]
Equivalently, for every \(v>0\) and \(a\in\mathbb R\),
\[
  \boxed{\;
  \frac{v}{\pi}\sum_{n\in\mathbb Z}\frac1{v^2+(n+a)^2}
  =\frac{\sinh(2\pi v)}{\cosh(2\pi v)-\cos(2\pi a)}
  =1+2\sum_{m=1}^{\infty}e^{-2\pi v m}\cos(2\pi m a).
  \;}
\tag{3.8}
\]
At \(a=0\) this is the coth/Lambert identity
\[
  \frac{v}{\pi}\sum_{n\in\mathbb Z}\frac1{v^2+n^2}
  =\coth(\pi v)=1+2\sum_{m=1}^{\infty}e^{-2\pi v m}.
\tag{3.9}
\]

**Proof.** For (3.5), periodization and Poisson summation give the Fourier coefficients
\(\int_{\mathbb T}P_v^{(s)}(x)e^{-2\pi i m x}dx
=\widehat{p_v^{(s)}}(2\pi m)=e^{-v|2\pi m|^s}\). The formula for \(p_v^{(1)}\) is the Fourier transform of \(e^{-v|\xi|}\), and \(p_v^{(2)}\) is the Gaussian. Formula (3.8) follows either from the partial-fraction expansion of \(\cot\) with \(a+iv\), or from the Fourier series in (3.5) with \(s=1\). \(\square\)

### Theorem 3.3 (fractional heat semigroup acting on theta)
For all \(s,v,t>0\) and \(x\in\mathbb R\),
\[
  e^{-vL_s}\vartheta(x,t)
  =t^{-1/2}\sum_{m\in\mathbb Z}
    e^{-v(2\pi|m|)^s}e^{-\pi m^2/t}e^{2\pi i m x}.
\tag{3.10}
\]
For \(s=1\), completing the square gives the one-sided/shifted theta (partial-theta) formula
\[
  \boxed{\;
  e^{-vL_1}\vartheta(x,t)
  =\frac1{\sqrt t}\left[
    1+e^{\pi v^2t}\sum_{m=1}^{\infty}
      e^{-\pi(m+vt)^2/t}
      \bigl(e^{2\pi i m x}+e^{-2\pi i m x}\bigr)
  \right].
  \;}
\tag{3.11}
\]
In particular, at \(x=0\),
\[
  e^{-vL_1}\vartheta(0,t)
  =\frac1{\sqrt t}\left[
    1+2e^{\pi v^2t}\sum_{m=1}^{\infty}e^{-\pi(m+vt)^2/t}
  \right].
\tag{3.12}
\]

**Proof.** Multiply the Fourier coefficient \(t^{-1/2}e^{-\pi m^2/t}\) by \(e^{-v(2\pi|m|)^s}\). For \(s=1\), split \(m\ge1\) and \(m\le-1\), use
\[
  \pi\frac{m^2}{t}+2\pi v m
  =\frac{\pi(m+vt)^2}{t}-\pi v^2t ,
\]
and retain the \(m=0\) term separately; this gives (3.11). \(\square\)

---

## 4. Fractional Green kernel on the circle and fractional action on Poisson kernels

### Theorem 4.1 (Green kernel and polylogarithm)
For \(s>0\) and \(x\notin\mathbb Z\), define
\[
  G_s(x):=\sum_{m\in\mathbb Z\setminus\{0\}}
    \frac{e^{2\pi i m x}}{(2\pi|m|)^s}.
\tag{4.1}
\]
The series converges pointwise for \(s>0\) (absolutely for \(s>1\)) and
\[
  \boxed{\;
  G_s(x)=\frac{2}{(2\pi)^s}\operatorname{Re}\operatorname{Li}_s(e^{2\pi i x})
  \;}
\tag{4.2}
\]
with the usual boundary value of the polylogarithm. Distributively on \(\mathbb T\),
\[
  L_sG_s=\delta_0-1 .
\tag{4.3}
\]
The critical and second-order cases are
\[
  G_1(x)=-\frac1\pi\log\bigl(2|\sin\pi x|\bigr),
  \qquad
  G_2(x)=\frac12 B_2(x)
  =\frac12\left(x^2-x+\frac16\right)\quad(0<x<1).
\tag{4.4}
\]

**Proof.** Pair \(m\) and \(-m\) in (4.1): this gives
\(2(2\pi)^{-s}\sum_{m\ge1}m^{-s}\cos(2\pi m x)
=2(2\pi)^{-s}\operatorname{Re}\operatorname{Li}_s(e^{2\pi ix})\).
Fourier coefficients of the right-hand side are \((2\pi|m|)^{-s}\) for \(m\ne0\) and \(0\) for \(m=0\), so applying \(L_s\) gives \(1\) at every \(m\ne0\) and \(0\) at \(m=0\), which is \(\delta_0-1\). The \(s=1\) formula uses \(\operatorname{Li}_1(z)=-\log(1-z)\), and the \(s=2\) formula uses
\(\operatorname{Re}\operatorname{Li}_2(e^{2\pi ix})=\pi^2B_2(x)\). \(\square\)

### Theorem 4.2 (fractional Laplacian of the Poisson kernel)
For \(0<r<1\), let
\[
  P_r(x):=1+\sum_{m\ne0}r^{|m|}e^{2\pi i m x}
  =1+2\sum_{m=1}^{\infty}r^m\cos(2\pi m x)
  =\frac{1-r^2}{1-2r\cos(2\pi x)+r^2}.
\tag{4.5}
\]
Then for every \(s>0\),
\[
  \boxed{\;
  L_sP_r(x)
  =2(2\pi)^s\operatorname{Re}\operatorname{Li}_{-s}(r e^{2\pi i x}),
  \;}
\tag{4.6}
\]
and on mean-zero functions
\[
  L_s^{-1}(P_r-1)(x)
  =2(2\pi)^{-s}\operatorname{Re}\operatorname{Li}_s(r e^{2\pi i x}).
\tag{4.7}
\]
At \(x=0\) and \(s=1\), (4.6) is rational:
\[
  L_1P_r(0)=4\pi\frac r{(1-r)^2}.
\tag{4.8}
\]

**Proof.** The series defining \(P_r\) converges absolutely for \(r<1\). Applying the multiplier \((2\pi|m|)^s\) to its nonzero Fourier coefficients gives
\[
  2(2\pi)^s\sum_{m=1}^{\infty}m^s r^m\cos(2\pi m x),
\]
which is the real part of the polylogarithm \(\operatorname{Li}_{-s}\). Formula (4.7) applies the multiplier \((2\pi|m|)^{-s}\) to the same coefficients. For \(s=1\), \(\operatorname{Li}_{-1}(z)=z/(1-z)^2\), giving (4.8). \(\square\)

---

## 5. Fractional Laplacian of \(\log\vartheta\) and fractional Lambert series

Recall the Jacobi triple product in the form
\[
  \Theta(x,Q):=\sum_{m\in\mathbb Z}Q^{m^2}e^{2\pi i m x}
  =\prod_{n=1}^{\infty}(1-Q^{2n})
   (1+Q^{2n-1}e^{2\pi i x})(1+Q^{2n-1}e^{-2\pi i x}),
  \qquad 0<Q<1.
\tag{5.1}
\]

### Theorem 5.1 (fractional Lambert expansion)
Let \(t>0\), \(x\in\mathbb R\), and set \(Q:=e^{-\pi/t}\in(0,1)\). Then
\[
  \vartheta(x,t)=t^{-1/2}\Theta(x,Q),
\tag{5.2}
\]
and for every \(s>0\),
\[
  \log\Theta(x,Q)
  =\log(Q^2;Q^2)_\infty
   +2\sum_{k=1}^{\infty}\frac{(-1)^{k-1}}{k}
      \frac{Q^k}{1-Q^{2k}}\cos(2\pi k x).
\tag{5.3}
\]
Since \(L_s\) annihilates constants, \(L_s\log\vartheta(x,t)=L_s\log\Theta(x,Q)\). Therefore
\[
  \boxed{\;
  L_s\log\vartheta(x,t)
  =2(2\pi)^s\sum_{k=1}^{\infty}
      (-1)^{k-1}k^{s-1}
      \frac{Q^k}{1-Q^{2k}}\cos(2\pi k x).
  \;}
\tag{5.4}
\]
At \(x=0\), (5.4) is a fractional Lambert series with exact divisor-sum coefficients:
\[
  L_s\log\vartheta(0,t)
  =2(2\pi)^s\sum_{n=1}^{\infty}
     \left(\sum_{\substack{k\mid n\\ n/k\ \mathrm{odd}}}
       (-1)^{k-1}k^{s-1}\right)Q^n.
\tag{5.5}
\]
At \(s=1\) it simplifies further to
\[
  \boxed{\;
  L_1\log\vartheta(0,t)
  =4\pi\sum_{j=0}^{\infty}\frac{Q^{2j+1}}{1+Q^{2j+1}}.
  \;}
\tag{5.6}
\]
For \(s=2\), (5.4) equals the local expression
\(-\partial_x^2\log\vartheta(x,t)\).

**Proof.** The equality (5.2) is Poisson summation in the form (2.1). Taking the real logarithm of (5.1),
\[
  \log\Theta(x,Q)=\log(Q^2;Q^2)_\infty
   +\sum_{n\ge1}\log(1+Q^{2n-1}e^{2\pi i x})
   +\sum_{n\ge1}\log(1+Q^{2n-1}e^{-2\pi i x}).
\]
Using \(\log(1+z)=\sum_{k\ge1}(-1)^{k-1}z^k/k\), summing the geometric series in \(n\), and pairing the two conjugates gives (5.3). Multiplication by \((2\pi k)^s\) gives (5.4). The coefficient identity in (5.5) follows by expanding \((1-Q^{2k})^{-1}=\sum_{j\ge0}Q^{2kj}\). At \(s=1\), summing over \(k\) first in
\(\sum_{k\ge1}(-1)^{k-1}Q^{k(2j+1)}\) gives
\(\sum_{j\ge0}Q^{2j+1}/(1+Q^{2j+1})\), which is (5.6). \(\square\)

**Remark.** The right-hand side of (5.4) is the fractional (\(k^{s-1}\)) Lambert series associated with the logarithmic derivative of the theta product. It is a concrete q-series consequence of applying the circle fractional Laplacian in the variable of the theta function, not a termwise formal manipulation: for fixed \(Q<1\), the coefficients are exponentially summable even after multiplying by \(k^s\).

---

## 6. Mellin-Barnes representation, rational twists, and cusp asymptotics

For real or complex \(a\) and \(u>0\), define
\[
  F_{s,a}(u):=\sum_{m\in\mathbb Z\setminus\{0\}}
    |m|^s e^{-\pi m^2u}e^{2\pi i m a}
  =2\sum_{m=1}^{\infty}m^s e^{-\pi m^2u}\cos(2\pi m a).
\tag{6.1}
\]
In particular \(F_{s,0}=F_s\) from (2.4). For real \(a\),
\[
  L_s\vartheta(a,t)=(2\pi)^s t^{-1/2}F_{s,a}(1/t).
\tag{6.2}
\]

### Theorem 6.1 (Mellin transform, rational twists, and cusp asymptotics)
Let \(s>0\), \(a\in\mathbb R\). For \(\operatorname{Re}z>(s+1)/2\),
\[
  \int_0^\infty u^{z-1}F_{s,0}(u)\,du
  =2\Gamma(z)\pi^{-z}\zeta(2z-s).
\tag{6.3}
\]
For \(u\to0^+\), for every integer \(N\ge0\),
\[
  \boxed{\;
  F_{s,0}(u)
  =\pi^{-(s+1)/2}\Gamma\!\left(\frac{s+1}{2}\right)u^{-(s+1)/2}
   +2\sum_{k=0}^{N}\frac{(-1)^k\pi^k}{k!}\zeta(-s-2k)u^k
   +O_{s,N}(u^{N+1}).
  \;}
\tag{6.4}
\]
Equivalently, as \(t\to\infty\),
\[
  L_s\vartheta(0,t)
  =(2\pi)^s\left[
     \pi^{-(s+1)/2}\Gamma\!\left(\frac{s+1}{2}\right)t^{s/2}
     +2\sum_{k=0}^{N}\frac{(-1)^k\pi^k}{k!}\zeta(-s-2k)t^{-k-1/2}
   \right]
   +O(t^{-N-3/2}).
\tag{6.5}
\]
If \(s=2j\) is a positive even integer, all \(\zeta(-2j-2k)=0\), so (6.4)–(6.5) reduce to their first term plus an error smaller than every power; indeed the exact remainder is exponentially small.

For a rational \(a=r/N\) with \(1\le r\le N-1\), let
\[
  C_{r/N}(w):=\sum_{m=1}^{\infty}\frac{\cos(2\pi m r/N)}{m^w}.
\tag{6.6}
\]
It extends to an entire function of \(w\), and
\[
  C_{r/N}(w)
  =\frac{N^{-w}}2\sum_{j=1}^{N}
    \left(e^{2\pi i rj/N}+e^{-2\pi i rj/N}\right)
    \zeta\!\left(w,\frac jN\right).
\tag{6.7}
\]
For such \(a=r/N\),
\[
  \boxed{\;
  F_{s,r/N}(u)
  =2\sum_{k=0}^{N}\frac{(-1)^k\pi^k}{k!}
      C_{r/N}(-s-2k)u^k+O_{s,N,r}(u^{N+1}),
  \;}
\tag{6.8}
\]
and hence, with \(u=1/t\),
\[
  L_s\vartheta(r/N,t)
  =2(2\pi)^s\sum_{k=0}^{N}\frac{(-1)^k\pi^k}{k!}
      C_{r/N}(-s-2k)t^{-k-1/2}
    +O(t^{-N-3/2}).
\tag{6.9}
\]
In particular, for \(r/N=1/2\) one has
\[
  C_{1/2}(w)=(2^{1-w}-1)\zeta(w),
\tag{6.10}
\]
so the leading term of (6.9) is
\[
  L_s\vartheta(1/2,t)
  \sim 2(2\pi)^s(2^{1+s}-1)\zeta(-s)t^{-1/2}
  \qquad(t\to\infty).
\tag{6.11}
\]
Finally, as \(t\to0^+\) (equivalently \(u\to\infty\)),
\[
  F_{s,a}(u)=2e^{-\pi u}\cos(2\pi a)+O_{s,a}(e^{-4\pi u}),
  \qquad
  L_s\vartheta(x,t)=O\!\left(t^{-1/2}e^{-\pi/t}\right)\quad(t\to0^+).
\tag{6.12}
\]

**Proof sketch of (6.4) and (6.8).** Integrating termwise in the half-plane \(\operatorname{Re}z>(s+1)/2\) gives
\[
  \int_0^\infty u^{z-1}F_{s,0}(u)\,du
  =2\Gamma(z)\pi^{-z}\sum_{m=1}^{\infty}m^{s-2z}
  =2\Gamma(z)\pi^{-z}\zeta(2z-s).
\]
Mellin inversion is
\[
  F_{s,0}(u)=\frac1{2\pi i}\int_{c-i\infty}^{c+i\infty}
  2\pi^{-z}\Gamma(z)\zeta(2z-s)u^{-z}\,dz ,
  \qquad c>(s+1)/2.
\]
The integrand has a simple pole at \(z_0=(s+1)/2\) with residue
\(\pi^{-z_0}\Gamma(z_0)\), and simple poles of \(\Gamma\) at \(z=-k\) with residues \((-1)^k/k!\); shifting the contour to the left and using standard Stirling/zeta bounds yields (6.4).
For \(a=r/N\ne0\), the same computation gives the Mellin integrand
\(2\pi^{-z}\Gamma(z)C_{r/N}(2z-s)\). The Hurwitz formula (6.7) shows that the pole at \(w=1\) cancels because
\(\sum_{j=1}^{N}e^{2\pi i rj/N}=0\); hence \(C_{r/N}\) is entire, and shifting the contour across the poles of \(\Gamma\) alone gives (6.8). The \(u\to\infty\) statement follows from the nearest nonzero Gaussian terms \(m=\pm1\). \(\square\)

**Interpretation.** Formula (6.5) exhibits a two-scale cusp expansion at the integer points: the leading \(t^{s/2}\) term is precisely the fractional Laplacian of the single Gaussian at the origin, see (2.5). At a nonintegral rational point \(r/N\), the \(t^{-(s+1)/2}\) fractional-power term is absent because the mean of the periodic cosine is zero; the leading term is \(t^{-1/2}\), with the exact coefficient given by the Dirichlet series \(C_{r/N}(-s)\). At \(x=1/2\), this coefficient reduces to the single zeta value (6.11). For \(s=2\), the odd twist series is exponentially small as it must be, since at \(x=1/2\) the nearest Gaussian is at distance \(1/2\).

---

## 7. Holomorphic fractional theta and the obstruction to classical modularity

Define, for \(\tau\in\mathbb H\) and \(s>0\),
\[
  \mathcal F_s(\tau):=\sum_{m\in\mathbb Z\setminus\{0\}}
    |m|^s e^{\pi i\tau m^2}
  =2\sum_{m=1}^{\infty}m^s q^{m^2},
  \qquad q=e^{\pi i\tau}.
\tag{7.1}
\]
This is holomorphic on \(\mathbb H\), and \(\mathcal F_s(iu)=F_{s,0}(u)\) for \(u>0\) (hence it is the holomorphic function whose boundary/asymptotic behavior is computed in Theorem 6.1). Its \(q\)-expansion is
\[
  \mathcal F_s(\tau)=2q+2\cdot2^s q^4+2\cdot3^s q^9+\cdots .
\tag{7.2}
\]
For \(s=2j\) with \(j\in\mathbb Z_{\ge1}\),
\[
  \mathcal F_{2j}(\tau)
  =(\pi i)^{-j}\frac{\partial^j}{\partial\tau^j}
    \left(\sum_{m\in\mathbb Z}e^{\pi i\tau m^2}\right).
\tag{7.3}
\]

### Theorem 7.1 (no scalar \(S\)-modular weight)
For every \(s>0\), there do **not** exist \(C\in\mathbb C\setminus\{0\}\) and \(k\in\mathbb C\) such that
\[
  \mathcal F_s(-1/\tau)=C(-i\tau)^k\mathcal F_s(\tau)
  \qquad\text{for all }\tau\in\mathbb H .
\tag{7.4}
\]
In particular, \(\mathcal F_s\) is not a holomorphic scalar modular form (of any complex weight, with any one-dimensional multiplier) under a group containing the inversion \(\tau\mapsto-1/\tau\), for any \(s>0\). By contrast, adding the zero mode and taking \(s=0\) gives the classical theta \(\sum_{m\in\mathbb Z}e^{\pi i\tau m^2}\); and for positive even integers \(s=2j\), (7.3) identifies the fractional moment with a derivative of theta, which is quasimodular rather than a pure scalar modular form.

**Proof.** Suppose (7.4) holds. Put \(\tau=it\) with \(t>0\), and let \(t\to0^+\). On the one hand, \(\tau'=i/t\) has imaginary part \(1/t\to+\infty\), so by (7.2) (with \(q=e^{-\pi/t}\))
\[
  \mathcal F_s(i/t)=2e^{-\pi/t}+O(e^{-4\pi/t}).
\]
On the other hand, (6.4) with \(u=t\) gives
\[
  \mathcal F_s(it)=A_s t^{-(s+1)/2}+O(1),
  \qquad
  A_s:=\pi^{-(s+1)/2}\Gamma\!\left(\frac{s+1}{2}\right)>0.
\]
Equation (7.4) at \(\tau=it\) reads
\[
  \mathcal F_s(i/t)=C\,t^k\mathcal F_s(it)
  =C A_s\,t^{k-(s+1)/2}(1+o(1)).
\]
The left side decays exponentially like \(e^{-\pi/t}\), whereas the right side is a nonzero complex multiple of a power of \(t\); these cannot agree as \(t\to0^+\). Contradiction. \(\square\)

**Remark.** Theorem 7.1 does not assert that fractional theta moments have no mock/modular completion—it only rules out a one-dimensional scalar modular transformation. The fractional powers \(|m|^s\) break the polynomial Jacobi invariance of theta; the correct replacement is the Mellin-Barnes asymptotics and the rational-twist zeta expansions of Section 6. For \(s=2\), the classical theta transformation still acts on the derivative vector \((\theta,\theta',\theta'')\) (quasimodular/vector-valued), consistent with the failure of a pure scalar relation.

---

## 8. Summary of the exact identities and their verification

The main identities proved above are:
- Riesz/periodic representation and \(K_s(r/N)\) in Hurwitz zeta, including \(L_1=\pi\,\mathrm{PV}\!\int(f(x)-f(x-u))/\sin^2(\pi u)\,du\) (Theorem 1.1);
- Poisson/dual fractional theta identity and the single-Gaussian formula (Theorem 2.1, Corollary 2.2);
- Balakrishnan formula, periodized fractional heat kernels, and the \(s=1\) coth/Lambert/Cauchy identity (Theorems 3.1–3.3);
- fractional Green kernel \(G_s=2(2\pi)^{-s}\operatorname{Re}\operatorname{Li}_s(e^{2\pi ix})\) and fractional action on Poisson kernels (Theorems 4.1–4.2);
- fractional Laplacian of \(\log\vartheta\) as a fractional Lambert series, with divisor-sum coefficients and the \(s=1\) odd-index simplification (Theorem 5.1);
- Mellin-Barnes expansion, rational-twist asymptotics, and the \(x=1/2\) zeta coefficient (Theorem 6.1);
- the non-modularity obstruction for \(\mathcal F_s\) (Theorem 7.1).

The companion script `verify.py` checks every displayed numerical constant, low-order coefficient, rational/special value, and representative identity of the report (52 independent checks). It uses mpmath at 60 decimal digits and deterministic arithmetic only. The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.
