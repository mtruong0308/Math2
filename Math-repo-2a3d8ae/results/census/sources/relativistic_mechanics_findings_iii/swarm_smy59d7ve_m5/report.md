# Orders \(1<\alpha<2\) and general periodic forcing for the driven linearised relativistic fractional oscillator

Member `m5` of swarm `smy59d7ve`; direction `d7`.

## Scope and summary

This report is a narrow continuation of the archived linearised Part V oscillator
\[
\ddot x(t)+a\,{}^{C}D_{0+}^{\alpha}x(t)+\omega^{2}x(t)=F\cos(\Omega t),
\qquad a,\omega,F,\Omega>0,
\tag{0.1}
\]
of archived report `m2` (swarm `smy3daw2a`, Part V) and of its periodically forced
\(0<\alpha<1\) solution in archived follow-up report `m5` (swarm `smy587bzq`).
It settles the following explicitly open points:

* orders \(1<\alpha<2\) for the linearised driven Caputo oscillator
  (Part V, Open problem 3; and the "not claimed" list of `smy587bzq/m5`);
* non-sinusoidal periodic forcing in the translation-invariant periodic (Weyl)
  formulation (Part V, Open problem 5; and `smy587bzq/m5`).

All proofs below are self-contained.  We do **not** treat the nonlinear
finite-amplitude oscillator, proper-time derivatives, the Riemann--Liouville
initial-value problem with lower limit \(0\), or orders \(\alpha\ge2\).

Let
\[
D(s):=s^{2}+a\,s^{\alpha}+\omega^{2}
\tag{0.2}
\]
on the slit plane \(\mathbb C\setminus(-\infty,0]\), with the principal power
\(s^{\alpha}=|s|^{\alpha}e^{i\alpha\arg s}\), \(|\arg s|<\pi\).

The new results are:

1. **General \(T\)-periodic forcing and sharp \(L^{2}\) response bound (all \(0<\alpha<2\)).**
   For every \(f\in L^{2}(\mathbb T)\) (and every \(T\)-periodic distribution)
   the equation
   \[
   p''+a\,{}^{W}D^{\alpha}p+\omega^{2}p=f(t),\qquad T=\frac{2\pi}{\Omega},
   \tag{0.3}
   \]
   with the translation-invariant periodic (Weyl) derivative
   \({}^{W}D^{\alpha}e^{in\Omega t}=(in\Omega)^{\alpha}e^{in\Omega t}\), has a
   unique periodic distribution solution
   \[
   p(t)=\sum_{n\in\mathbb Z}\frac{f_n}{D(in\Omega)}e^{in\Omega t},
   \qquad
   f_n=\frac1T\int_0^T f(t)e^{-in\Omega t}\,dt.
   \tag{0.4}
   \]
   Here \(D(in\Omega)\ne0\) for every \(n\in\mathbb Z\) whenever \(0<\alpha<2\).
   For \(f\in L^{2}(\mathbb T)\),
   \[
   \|p\|_{L^{2}}\le
   \Big(\max_{n\in\mathbb Z}\frac1{|D(in\Omega)|}\Big)\|f\|_{L^{2}},
   \tag{0.5}
   \]
   the maximum is attained, and the bound is sharp (a pure harmonic at an
   maximizing mode---or a real cosine or sine at that frequency---gives
   equality).  If \(f\in C^{\infty}(\mathbb T)\), then
   \(p\in C^{\infty}(\mathbb T)\); dividing by \(D(in\Omega)\sim-(n\Omega)^{2}\)
   gains two derivatives.

2. **Sinusoidal response and global attraction for \(1<\alpha<2\).**
   For \(f=F\cos(\Omega t)\), the unique periodic response is
   \[
   p(t)=\Re\frac{F\,e^{i\Omega t}}{D(i\Omega)},\qquad
   R(\Omega):=\max_{t\in\mathbb R}|p(t)|
   =\frac{F}{\sqrt{(\omega^{2}-\Omega^{2}+a\Omega^{\alpha}\cos(\pi\alpha/2))^{2}
   +(a\Omega^{\alpha}\sin(\pi\alpha/2))^{2}}}.
   \tag{0.6}
   \]
   For every \((x_0,v_0)\in\mathbb R^{2}\), the Caputo initial-value problem
   (0.1), with
   \({}^{C}D_{0+}^{\alpha}x=I_{0+}^{2-\alpha}x''\), has a unique global solution
   \(x\in C^{2}[0,\infty)\), and \(x(t)\to p(t)\) as \(t\to\infty\), with the
   following sharp leading asymptotics:
   \[
   x(t)-p(t)=
   \begin{cases}
   \displaystyle \frac{a v_0}{\omega^{2}}\frac{t^{1-\alpha}}{\Gamma(2-\alpha)}
      +O(t^{-\alpha}), & v_0\ne0,\\[2mm]
   \displaystyle \frac{a x_0}{\omega^{2}}\frac{t^{-\alpha}}{\Gamma(1-\alpha)}
      +O(t^{-2\alpha}), & v_0=0,\ x_0\ne0,\\[2mm]
   \displaystyle -\frac{F a}{\Omega^{2}\omega^{4}}
      \frac{t^{-\alpha-2}}{\Gamma(-\alpha-1)}
      +O(t^{-2\alpha-2}), & x_0=v_0=0.
   \end{cases}
   \tag{0.7}
   \]
   Every leading coefficient in (0.7) is nonzero in its stated case.  In
   particular the convergence rates are \(t^{-(\alpha-1)}\) (generic velocity
   datum), \(t^{-\alpha}\) (displacement datum) and \(t^{-(\alpha+2)}\)
   (force-generated tail), and for \(F=0\) the same formulas give the
   homogeneous decay.  This supplies the \(1<\alpha<2\) counterpart of
   Theorem 4.1 of archived `m2`, whose stated tails \(t^{-\alpha}\),
   \(t^{-\alpha-1}\) applied only to \(0<\alpha<1\).

3. **Resonance geometry for \(1<\alpha<2\).**  Put
   \[
   \theta=\frac{\pi\alpha}{2}\in(\pi/2,\pi),\qquad
   \gamma=-\cos\theta>0,\qquad s_0=\sin\theta>0,
   \qquad u=\frac{\Omega}{\omega},\qquad A=\frac{a}{\omega^{2-\alpha}}>0,
   \tag{0.8}
   \]
   and define, for \(0<u<\sqrt2\),
   \[
   A_+(u):=\frac{\gamma(1-u^{2})+\sqrt{\gamma^{2}+s_0^{2}(2u^{2}-u^{4})}}{u^{\alpha}}.
   \tag{0.9}
   \]
   Then \(A_+\) is strictly decreasing on \((0,\sqrt2)\), with
   \(\lim_{u\downarrow0}A_+(u)=+\infty\) and
   \(\lim_{u\uparrow\sqrt2}A_+(u)=0\).  Hence for every \(A>0\) there is a
   unique \(u_*=u_*(A,\alpha)\in(0,\sqrt2)\) such that \(A_+(u_*)=A\), and
   \[
   R(\Omega)>R(0)=\frac{F}{\omega^{2}}
   \iff 0<\Omega<\omega\,u_*(A,\alpha),
   \tag{0.10}
   \]
   with equality at \(\Omega=\omega u_*\) and strict inequality
   \(R(\Omega)<R(0)\) for \(\Omega>\omega u_*\).  Consequently, for
   \(1<\alpha<2\) every damping coefficient \(a>0\) admits a nonempty
   low-frequency amplification band; there is no damping threshold analogous
   to the \(0<\alpha<1\) constant \(\mathcal A_c(\alpha)\) of archived
   `smy587bzq/m5`.  Moreover
   \(\max_{\Omega>0}R(\Omega)\) is attained at some
   \(\Omega\in(0,\omega u_*)\) and is strictly larger than the static response
   \(R(0)=F/\omega^{2}\).

The sign reversal of \(\cos(\pi\alpha/2)\) at \(\alpha=1\) is the reason for the
qualitative change in (3): for \(1<\alpha<2\) the fractional term has negative
real part on the imaginary axis, so low-frequency forcing is always amplified,
whereas for \(0<\alpha<1\) it has positive real part and amplification requires
a threshold.  At \(\alpha\downarrow1\) the formula (0.9) tends to
\(\sqrt{2-u^{2}}\), giving the classical damped-oscillator threshold
\(A<\sqrt2\), \(u_*=\sqrt{2-A^{2}}\).

---

## 1. Definitions and conventions

For \(\beta>0\) let
\[
I_{0+}^{\beta}g(t)=\frac{1}{\Gamma(\beta)}\int_0^t (t-s)^{\beta-1}g(s)\,ds .
\]
For \(1<\alpha<2\) and \(x\in C^{2}[0,T]\),
\[
{}^{C}D_{0+}^{\alpha}x(t)=I_{0+}^{2-\alpha}x''(t)
=\frac{1}{\Gamma(2-\alpha)}\int_0^t(t-s)^{1-\alpha}x''(s)\,ds .
\tag{1.1}
\]
For \(\Re s>0\) and \(x\) of exponential order, integration by parts and the
fractional-integral rule \(\mathcal L\{I_{0+}^{\beta}g\}=s^{-\beta}\widehat g\)
give
\[
\mathcal L\{{}^{C}D_{0+}^{\alpha}x\}(s)
=s^{\alpha}\widehat x(s)-s^{\alpha-1}x(0)-s^{\alpha-2}x'(0).
\tag{1.2}
\]

For \(0<\alpha<2\), \(\Omega>0\), \(T=2\pi/\Omega\), and a \(T\)-periodic
function or distribution \(g(t)=\sum_{n\in\mathbb Z}g_ne^{in\Omega t}\), the
translation-invariant periodic (Weyl) derivative is
\[
{}^{W}D^{\alpha}g(t):=\sum_{n\in\mathbb Z}(in\Omega)^{\alpha}g_ne^{in\Omega t},
\qquad
(in\Omega)^{\alpha}:=
\begin{cases}
|n\Omega|^{\alpha}e^{\,i\,\mathrm{sgn}(n)\pi\alpha/2},&n\ne0,\\
0,&n=0 .
\end{cases}
\tag{1.3}
\]
For real \(g\) one has \(g_{-n}=\overline{g_n}\) and \(( -in\Omega)^{\alpha}
=\overline{(in\Omega)^{\alpha}}\), so \({}^{W}D^{\alpha}g\) is real.  For
\(\alpha=1\) this is the ordinary derivative; for \(\alpha=2\) it is the second
derivative.  On zero-mean periodic functions it is also the periodic
Riemann--Liouville derivative obtained by taking the lower limit at
\(-\infty\); constants are assigned derivative \(0\).

We use the principal branch \(s^{\alpha}=e^{\alpha\log s}\) on
\(\mathbb C\setminus(-\infty,0]\), with boundary values
\((-r\pm i0)^{\alpha}=r^{\alpha}e^{\pm i\pi\alpha}\).

---

## 2. The periodic problem for arbitrary periodic forcing

### Lemma 2.1 (nonvanishing symbols)

Let \(0<\alpha<2\), \(a,\omega,\Omega>0\), and \(D(s)=s^{2}+as^{\alpha}+\omega^{2}\).
Then \(D(in\Omega)\ne0\) for every \(n\in\mathbb Z\), and
\(|D(in\Omega)|\sim (n\Omega)^{2}\) as \(|n|\to\infty\).

*Proof.*  For \(n=0\), \(D(0)=\omega^{2}>0\).  For \(n>0\) put
\(r=n\Omega>0\).  Since \((ir)^{\alpha}=r^{\alpha}e^{i\pi\alpha/2}\) and
\(0<\pi\alpha/2<\pi\), we have
\[
\Im D(ir)=a r^{\alpha}\sin(\pi\alpha/2)>0.
\]
For \(n<0\), \(D(-ir)=\overline{D(ir)}\), so its imaginary part is negative.
Hence \(D(in\Omega)\ne0\).  The asymptotic follows from
\(D(ir)=-r^{2}+a r^{\alpha}e^{i\pi\alpha/2}+\omega^{2}\) and \(\alpha<2\).
\(\square\)

### Theorem 2.1 (periodic Weyl response)

Let \(0<\alpha<2\), \(a,\omega,\Omega>0\) and \(T=2\pi/\Omega\).

(a) For every \(T\)-periodic distribution \(f\), the equation (0.3) has a unique
\(T\)-periodic distribution solution \(p\), given by (0.4).

(b) If \(f\in L^{2}(\mathbb T)\), then \(p\in L^{2}(\mathbb T)\) and (0.5)
holds with
\[
M:=\max_{n\in\mathbb Z}\frac1{|D(in\Omega)|}<\infty .
\tag{2.1}
\]
The maximum is attained, and is the exact operator norm of
\(f\mapsto p=(\partial_t^{2}+a{}^{W}D^{\alpha}+\omega^{2})^{-1}f\) on
\(L^{2}(\mathbb T)\): equality in (0.5) holds for
\(f(t)=e^{in_*\Omega t}\), where \(n_*\) attains the maximum.

(c) If \(f\in C^{\infty}(\mathbb T)\), then \(p\in C^{\infty}(\mathbb T)\).

(d) If \(f(t)=F\cos(\Omega t)\) with \(F>0\), then \(p\) is given by (0.6).

*Proof.*  Expand \(f=\sum f_ne^{in\Omega t}\) and
\(p=\sum p_ne^{in\Omega t}\).  Applying (1.3) and comparing Fourier
coefficients gives
\[
D(in\Omega)\,p_n=f_n,\qquad n\in\mathbb Z.
\tag{2.2}
\]
By Lemma 2.1 each \(p_n\) is uniquely determined, which proves uniqueness in
the distribution class; summing (2.2) defines the distribution \(p\) and
proves existence.

If \(f\in L^{2}\), Parseval's identity and Lemma 2.1 give
\[
\|p\|_{L^{2}}^{2}=T\sum_n|p_n|^{2}
=T\sum_n\frac{|f_n|^{2}}{|D(in\Omega)|^{2}}
\le M^{2}T\sum_n|f_n|^{2}=M^{2}\|f\|_{L^{2}}^{2}.
\]
Since \(|D(in\Omega)|\sim(n\Omega)^{2}\), \(M\) is finite and attained at
some finite \(n_*\).  For \(f=e^{in_*\Omega t}\), only the coefficient
\(f_{n_*}=1\) is nonzero, so \(\|p\|_{L^{2}}=M\|f\|_{L^{2}}\), proving
sharpness.

If \(f\in C^{\infty}\), its Fourier coefficients decay faster than any power
of \(|n|\); since \(|D(in\Omega)|\ge c(1+n^{2})\) for all \(n\), so do the
coefficients \(p_n=f_n/D(in\Omega)\), hence \(p\in C^{\infty}\).

For \(f=F\cos(\Omega t)=F(e^{i\Omega t}+e^{-i\Omega t})/2\), one has
\(f_{\pm1}=F/2\) and all other \(f_n=0\).  By (2.2),
\[
p_1=\frac{F}{2D(i\Omega)},\qquad
p_{-1}=\frac{F}{2D(-i\Omega)}=\overline{p_1},
\]
so
\(p(t)=p_1e^{i\Omega t}+\overline{p_1}e^{-i\Omega t}
=\Re\big(F e^{i\Omega t}/D(i\Omega)\big)\).  Finally
\[
|D(i\Omega)|^{2}
=\big(\omega^{2}-\Omega^{2}+a\Omega^{\alpha}\cos(\pi\alpha/2)\big)^{2}
+\big(a\Omega^{\alpha}\sin(\pi\alpha/2)\big)^{2},
\]
which gives (0.6).  \(\square\)

**Remark 2.2.**  Theorem 2.1(a) gives the periodic response for arbitrary
(non-sinusoidal) periodic forcing, including nonzero mean.  In particular the
zero-mean Weyl response of Theorem 2.1 is the periodic Riemann--Liouville
response with lower limit \(-\infty\).

---

## 3. The Caputo initial-value problem for \(1<\alpha<2\)

### Lemma 3.1 (Volterra well-posedness)

Fix \(1<\alpha<2\), \(a,\omega>0\), and let \(f\) be continuous on
\([0,\infty)\) with at most exponential growth.  For every
\((x_0,v_0)\in\mathbb R^{2}\) the equation
\[
x''+a\,{}^{C}D_{0+}^{\alpha}x+\omega^{2}x=f(t),\qquad
x(0)=x_0,\quad x'(0)=v_0,
\tag{3.1}
\]
has a unique global solution \(x\in C^{2}[0,\infty)\), and
\({}D_{0+}^{\alpha}x=I_{0+}^{2-\alpha}x''\) is continuous on \([0,\infty)\).

*Proof.*  Put \(\beta=2-\alpha\in(0,1)\) and \(y=x''\).  Since
\(I_{0+}^{2}y=x-x(0)-x'(0)t\), (3.1) is equivalent to the linear Volterra
equation
\[
y+a I_{0+}^{\beta}y+\omega^{2}I_{0+}^{2}y
=f(t)-\omega^{2}x_0-\omega^{2}v_0 t=:g(t),
\tag{3.2}
\]
together with \(x=x_0+v_0t+I_{0+}^{2}y\).

For \(\lambda>0\) let
\(X_\lambda=\{g\in C[0,\infty):\|g\|_\lambda=\sup_{t\ge0}e^{-\lambda t}|g(t)|<\infty\}\).
For \(\rho>0\),
\[
|I_{0+}^{\rho}g(t)|
\le \frac{\|g\|_\lambda}{\Gamma(\rho)}
\int_0^t(t-s)^{\rho-1}e^{\lambda s}\,ds
\le e^{\lambda t}\lambda^{-\rho}\|g\|_\lambda ,
\]
so \(I_{0+}^{\rho}:X_\lambda\to X_\lambda\) with norm at most
\(\lambda^{-\rho}\).  Hence the operator
\(K=a I_{0+}^{\beta}+\omega^{2}I_{0+}^{2}\) has norm at most
\(a\lambda^{-\beta}+\omega^{2}\lambda^{-2}\) on \(X_\lambda\).  Choosing
\(\lambda\) large makes this strictly smaller than \(1\), so \(I+K\) is
invertible on the Banach space \(X_\lambda\) by the Neumann series.  Since
\(g\in X_\lambda\) (the periodic or bounded \(f\) and the linear term
\(-\omega^{2}v_0t\) both belong to \(X_\lambda\)), (3.2) has a solution
\(y\in X_\lambda\).  Then
\(x=x_0+v_0t+I_{0+}^{2}y\in C^{2}[0,\infty)\) satisfies (3.1) and the
required initial values.

To prove uniqueness, let \(z=x_1-x_2\), \(\delta y=z''\).  Then
\(\delta y\in C[0,T]\) and
\(\delta y+aI_{0+}^{\beta}\delta y+\omega^{2}I_{0+}^{2}\delta y=0\) on
every finite interval \([0,T]\).  On \([0,T]\) the sup-norm norm of the
operator \(aI_{0+}^{\beta}+\omega^{2}I_{0+}^{2}\) is at most
\(aT^{\beta}/\Gamma(\beta+1)+\omega^{2}T^{2}/2<1\) for sufficiently small
\(T\).  Hence \(\delta y=0\) on \([0,T]\); iterating after \(T,2T,\dots\)
gives \(\delta y=0\) on every finite interval, so \(z=0\) (using
\(z(0)=z'(0)=0\)).  \(\square\)

### Lemma 3.2 (the denominator in the slit plane)

Let \(1<\alpha<2\), \(a,\omega>0\).  On the principal slit plane
\(\mathbb C\setminus(-\infty,0]\), the function \(D(s)=s^{2}+as^{\alpha}+\omega^{2}\)
has no zeros in \(\Re s\ge0\), no zeros on the cut \((-\infty,0)\), and only
finitely many zeros in \(\Re s<0\).  Moreover \(D(s)\sim s^{2}\) as
\(|s|\to\infty\) in the slit plane.

*Proof.*  Write \(s=re^{i\theta}\) with \(r>0\) and \(-\pi<\theta<\pi\).

If \(0<\theta<\pi/2\), then \(\Im(s^{2})=r^{2}\sin(2\theta)>0\) and, since
\(0<\alpha\theta<\alpha\pi/2<\pi\), \(\Im(as^{\alpha})=ar^{\alpha}\sin(\alpha\theta)>0\).
Thus \(\Im D(s)>0\).  For \(-\pi/2<\theta<0\) both imaginary parts are
negative, so \(\Im D(s)<0\).  On the positive real axis,
\(D(r)=r^{2}+ar^{\alpha}+\omega^{2}>0\).  On the imaginary axis,
\(D(ir)=\omega^{2}-r^{2}+ar^{\alpha}e^{i\pi\alpha/2}\) has imaginary part
\(ar^{\alpha}\sin(\pi\alpha/2)>0\) for \(r>0\), and \(D(0)=\omega^{2}>0\).
On the two sides of the negative cut, \(s=-r\pm i0\) with \(r>0\),
\[
D(-r\pm i0)=r^{2}\pm i\,a r^{\alpha}e^{\pm i\pi\alpha}+ \omega^{2},
\qquad
\Im D(-r\pm i0)=\pm a r^{\alpha}\sin(\pi\alpha)\ne0
\]
because \(\sin(\pi\alpha)<0\) for \(1<\alpha<2\).  Hence there are no zeros
on the cut.

As \(|s|\to\infty\) in the slit plane, \(s^{\alpha}=o(|s|^{2})\) because
\(\alpha<2\), so \(D(s)=s^{2}(1+o(1))\); in particular \(D(0)=\omega^{2}\ne0\)
and zeros cannot accumulate at \(0\) or at infinity.  A sequence of zeros on
the cut is excluded, and zeros in \(\Re s\ge0\) are excluded; hence zeros can
accumulate only at \(0\) or \(\infty\), which is impossible.  Therefore the
remaining zeros in the open left slit half-plane are finite in number.
\(\square\)

### Lemma 3.3 (Hankel asymptotic lemma)

Let \(R\) be analytic on \(\mathbb C\setminus(-\infty,0]\), extend continuously
to the two sides of the cut except possibly at \(0\), have only finitely many
poles in \(\Re s<0\), and satisfy \(R(s)=O(|s|^{-1})\) as \(|s|\to\infty\) in
\(\Re s\le0\).  Suppose that, as \(s\to0\) in the slit plane,
\[
R(s)=P(s)+\sum_{j=0}^{N}c_j s^{\beta_j}+O(|s|^{\beta_*}),
\qquad -1<\beta_0<\cdots<\beta_N<\beta_*,
\tag{3.3}
\]
where \(P\) is a polynomial in \(s\) (nonnegative integer powers).  Then the
inverse Laplace transform \(r\) of \(R\) satisfies, for some \(\gamma>0\),
\[
r(t)=\sum_{j=0}^{N}c_j\frac{t^{-\beta_j-1}}{\Gamma(-\beta_j)}
+O(t^{-\beta_*-1})+O(e^{-\gamma t}),\qquad t\to\infty .
\tag{3.4}
\]
(If a term is a nonnegative integer power, the convention
\(1/\Gamma(-k)=0\) for \(k\in\mathbb Z_{\ge0}\) applies; polynomial terms
correspond to distributions supported at \(t=0\).)

*Proof.*  Deform the Bromwich contour to a Hankel contour around the negative
real axis together with small circles around the finitely many poles of
\(R\) in \(\Re s<0\).  The poles contribute residues times \(e^{st}=\)
\(O(e^{-\gamma t})\) for some \(\gamma>0\).  On the cut \(s=-r\pm i0\)
\((r>0)\), the reflection formula
\(\Gamma(\beta+1)\Gamma(-\beta)=-\pi/\sin(\pi\beta)\) and the boundary values
\((-r\pm i0)^{\beta}=r^{\beta}e^{\pm i\pi\beta}\) give
\[
\mathcal L^{-1}\{s^{\beta}\}(t)
=-\frac{\Gamma(\beta+1)\sin(\pi\beta)}{\pi}\,t^{-\beta-1}
=\frac{t^{-\beta-1}}{\Gamma(-\beta)}
\qquad (t>0,\ \beta>-1,\ \beta\notin\mathbb Z_{\ge0}).
\]
For integer \(k\ge0\), \(s^{k}\) has zero jump across the cut and its inverse
is supported at \(t=0\).  The terms displayed in (3.3) therefore yield the
sum in (3.4).  The remainder \(O(|s|^{\beta_*})\) has cut jump
\(O(r^{\beta_*})\), whose Hankel integral is bounded by
\[
C\int_0^\infty e^{-rt}r^{\beta_*}\,dr
=O(t^{-\beta_*-1}),
\]
and the small circle around \(0\) is \(O(\varepsilon^{\beta_*+1})\to0\)
since \(\beta_*>-1\).  The big contour gives the standard \(o(1)\)/decay
bound (Jordan's lemma, using \(R(s)=O(|s|^{-1})\)).  This proves (3.4).
\(\square\)

### Theorem 3.4 (Caputo problem for \(1<\alpha<2\), sinusoidal forcing)

Let \(1<\alpha<2\), \(a,\omega,F,\Omega>0\), \(x_0,v_0\in\mathbb R\).  Let
\(p\) be the periodic response (0.6) and \(R(\Omega)\) its amplitude.

(a) The Caputo initial-value problem (0.1) has a unique global solution
\(x\in C^{2}[0,\infty)\), and \(x(t)-p(t)\to0\).

(b) The exact leading asymptotics as \(t\to\infty\) are
\[
x(t)-p(t)=
\begin{cases}
\displaystyle \frac{a v_0}{\omega^{2}}\frac{t^{1-\alpha}}{\Gamma(2-\alpha)}
   +O(t^{-\alpha}), & v_0\ne0,\\[2mm]
\displaystyle \frac{a x_0}{\omega^{2}}\frac{t^{-\alpha}}{\Gamma(1-\alpha)}
   +O(t^{-2\alpha}), & v_0=0,\ x_0\ne0,\\[2mm]
\displaystyle -\frac{F a}{\Omega^{2}\omega^{4}}
   \frac{t^{-\alpha-2}}{\Gamma(-\alpha-1)}
   +O(t^{-2\alpha-2}), & x_0=v_0=0.
\end{cases}
\tag{3.5}
\]
All three leading coefficients are nonzero under the stated hypotheses.

*Proof.*  Existence and uniqueness are given by Lemma 3.1.  Let
\(X(s)=\widehat x(s)\).  For \(\Re s\) sufficiently large, (1.2) applied to
(0.1) gives
\[
D(s)X(s)=s x_0+v_0+a s^{\alpha-1}x_0+a s^{\alpha-2}v_0
+\frac{F s}{s^{2}+\Omega^{2}},
\]
so
\[
X(s)=\frac{x_0(s+a s^{\alpha-1})+v_0(1+a s^{\alpha-2})
+\dfrac{F s}{s^{2}+\Omega^{2}}}{s^{2}+a s^{\alpha}+\omega^{2}}.
\tag{3.6}
\]
The right side is analytic in \(\Re s>0\) by Lemma 3.2 and extends to the
slit plane with at most the branch cut and the zeros of \(D\).  Since the
solution from Lemma 3.1 has at most exponential growth, (3.6) is the Laplace
transform on \(\Re s>0\).

Let
\[
P_0(s):=\frac{F}{2D(i\Omega)}\frac1{s-i\Omega}
+\frac{F}{2D(-i\Omega)}\frac1{s+i\Omega}.
\tag{3.7}
\]
Its inverse Laplace transform is \(p(t)\) for \(t>0\), since
\(D(-i\Omega)=\overline{D(i\Omega)}\) and \(p\) is given by (0.6).  Put
\[
R(s):=X(s)-P_0(s).
\tag{3.8}
\]
The poles at \(s=\pm i\Omega\) cancel between \(X\) and \(P_0\).  By Lemma 3.2,
\(R\) is analytic in \(\Re s\ge0\) except at the branch point \(s=0\), and its
only poles in \(\Re s<0\) are the finitely many zeros of \(D\).  Moreover
\(R(s)=O(|s|^{-1})\) as \(|s|\to\infty\) in \(\Re s\le0\): the terms of
(3.6) are \(O(s^{-1})\), \(O(s^{-2})\), \(O(s^{-3})\) respectively, and
\(P_0=O(s^{-1})\).

Near \(s=0\), using
\[
\frac1{D(s)}=\frac1{\omega^{2}}\left[
1-\frac{a s^{\alpha}+s^{2}}{\omega^{2}}
+\Big(\frac{a s^{\alpha}+s^{2}}{\omega^{2}}\Big)^{2}-\cdots\right]
\tag{3.9}
\]
and \(F s/(s^{2}+\Omega^{2})=F s/\Omega^{2}+O(s^{3})\), we obtain the
following expansions in the slit plane.  Here and below \(P(s)\) denotes a
polynomial in \(s\) (different at each occurrence); its inverse Laplace
transform is supported at \(t=0\) and vanishes for \(t>0\).

*If \(v_0\ne0\):*  the smallest exponent is \(\alpha-2\in(-1,0)\), coming
from \(a v_0 s^{\alpha-2}/\omega^{2}\).  Every other term has exponent at
least \(\alpha-1\) (the terms \(v_0/\omega^{2}\) and the analytic part of
\(P_0\) have exponent \(0>\alpha-1\)), so
\[
R(s)=\frac{a v_0}{\omega^{2}}s^{\alpha-2}+P(s)
+O(|s|^{\alpha-1}).
\tag{3.10}
\]
Applying Lemma 3.3 with \(\beta_0=\alpha-2\), \(\beta_*=\alpha-1\) yields
\[
x(t)-p(t)=\frac{a v_0}{\omega^{2}}\frac{t^{1-\alpha}}{\Gamma(2-\alpha)}
+O(t^{-\alpha})+O(e^{-\gamma t}),
\]
which is the first line of (3.5).

*If \(v_0=0\) and \(x_0\ne0\):*  the smallest noninteger exponent is
\(\alpha-1\in(0,1)\), from \(a x_0 s^{\alpha-1}/\omega^{2}\).  The next
noninteger exponent is \(2\alpha-1\) (from \(a x_0 s^{\alpha-1}\) times
\(-a s^{\alpha}/\omega^{2}\)); the other noninteger exponents
\(\alpha+1\) and \(3\alpha+1,\dots\) are larger, while the integer powers are
absorbed in \(P\).  Hence
\[
R(s)=\frac{a x_0}{\omega^{2}}s^{\alpha-1}+P(s)+O(|s|^{2\alpha-1}).
\tag{3.11}
\]
Lemma 3.3 with \(\beta_0=\alpha-1\), \(\beta_*=2\alpha-1\) gives
\[
x(t)-p(t)=\frac{a x_0}{\omega^{2}}\frac{t^{-\alpha}}{\Gamma(1-\alpha)}
+O(t^{-2\alpha})+O(e^{-\gamma t}),
\]
the second line of (3.5).

*If \(x_0=v_0=0\):*  the forcing part has leading integer term
\(F s/(\Omega^{2}\omega^{2})\), and the smallest noninteger exponent is
\(\alpha+1\), from
\(-F a/(\Omega^{2}\omega^{4})s^{\alpha+1}\).  The next noninteger exponent is
\(2\alpha+1\) (from the square term), which is smaller than
\(\alpha+3\) and \(3\alpha+1\) for \(1<\alpha<2\).  Thus
\[
R(s)=-\frac{F a}{\Omega^{2}\omega^{4}}s^{\alpha+1}
+P(s)+O(|s|^{2\alpha+1}).
\tag{3.12}
\]
Lemma 3.3 with \(\beta_0=\alpha+1\), \(\beta_*=2\alpha+1\) gives
\[
x(t)-p(t)=-\frac{F a}{\Omega^{2}\omega^{4}}
\frac{t^{-\alpha-2}}{\Gamma(-\alpha-1)}
+O(t^{-2\alpha-2})+O(e^{-\gamma t}),
\]
the third line of (3.5).

In each case the Gamma factors are finite and nonzero for
\(1<\alpha<2\): \(2-\alpha\in(0,1)\), \(1-\alpha\in(-1,0)\), and
\(-\alpha-1\in(-3,-2)\) contain no poles of \(\Gamma\); the coefficients
therefore do not vanish.  This proves (3.5) and, since all power tails tend
to \(0\), also \(x(t)-p(t)\to0\).  \(\square\)

### Corollary 3.5 (homogeneous decay for \(1<\alpha<2\))

For \(F=0\) and \(x_0,v_0\in\mathbb R\), the unique solution of
\[
\ddot x+a\,{}^{C}D_{0+}^{\alpha}x+\omega^{2}x=0,\qquad
x(0)=x_0,\quad \dot x(0)=v_0,
\]
obeys
\[
x(t)=\frac{a v_0}{\omega^{2}}\frac{t^{1-\alpha}}{\Gamma(2-\alpha)}
+O(t^{-\alpha})\quad(v_0\ne0),
\]
and
\[
x(t)=\frac{a x_0}{\omega^{2}}\frac{t^{-\alpha}}{\Gamma(1-\alpha)}
+O(t^{-2\alpha})\quad(v_0=0,\ x_0\ne0).
\]
In particular \(x(t)\to0\) for every pair of initial data.

*Proof.*  Set \(F=0\) in Theorem 3.4; then \(p\equiv0\) and
\(P_0\equiv0\).  \(\square\)

---

## 4. Resonance geometry for \(1<\alpha<2\)

Let \(R(\Omega)\) be the sinusoidal amplitude (0.6).  Recall
\(R(0)=F/\omega^{2}\).  We prove part 3 of the summary.

### Theorem 4.1 (exact amplification set)

Let \(1<\alpha<2\), \(a,\omega,F,\Omega>0\), and define \(\theta,\gamma,s_0,A\)
by (0.8), \(A_+\) by (0.9) on \((0,\sqrt2)\), and let \(u_*\) be the unique
solution of \(A_+(u_*)=A\) in \((0,\sqrt2)\).

Then
\[
R(\Omega)>R(0)
\iff 0<\frac{\Omega}{\omega}<u_*(A,\alpha).
\tag{4.1}
\]
At \(\Omega=\omega u_*\) one has \(R(\Omega)=R(0)\), and for
\(\Omega>\omega u_*\) one has \(R(\Omega)<R(0)\).  Moreover
\(\max_{\Omega>0}R(\Omega)\) is attained in
\((0,\omega u_*)\) and is strictly larger than \(R(0)\).

*Proof.*  With \(u=\Omega/\omega\), \(\Omega=\omega u\), and
\(D(i\Omega)=\omega^{2}(1-u^{2}+A u^{\alpha}e^{i\theta})\), we have
\[
R(\Omega)=\frac{F}{\omega^{2}}\frac1{|1-u^{2}+A u^{\alpha}e^{i\theta}|}.
\tag{4.2}
\]
Set \(x=A u^{\alpha}>0\).  Using
\(e^{i\theta}=\cos\theta+i\sin\theta=-\gamma+i s_0\) and
\(\gamma^{2}+s_0^{2}=1\),
\[
|1-u^{2}+x e^{i\theta}|^{2}-1
=(1-u^{2}-\gamma x)^{2}+s_0^{2}x^{2}-1
=x^{2}+2c(1-u^{2})x+u^{2}(u^{2}-2),
\]
where \(c=\cos\theta=-\gamma\); explicitly
\[
q_u(x):=x^{2}-2\gamma(1-u^{2})x+u^{2}(u^{2}-2).
\tag{4.3}
\]
Thus \(R(\Omega)>R(0)\) is equivalent to \(q_u(x)<0\) with \(x=A u^{\alpha}\).

For \(u\ge\sqrt2\), we have \(u^{2}(u^{2}-2)\ge0\) and
\(-2\gamma(1-u^{2})=2\gamma(u^{2}-1)\ge0\), so \(q_u(x)\ge x^{2}>0\) for
\(x>0\); no amplification is possible.

For \(0<u<\sqrt2\), the constant term \(u^{2}(u^{2}-2)<0\), so the convex
quadratic \(q_u\) has one positive root \(x_+(u)\) and one negative root.
The positive root is
\[
x_+(u)=\gamma(1-u^{2})+\sqrt{\gamma^{2}+s_0^{2}(2u^{2}-u^{4})}
=\gamma(1-u^{2})+R_0(u),
\tag{4.4}
\]
where \(R_0(u):=\sqrt{\gamma^{2}+s_0^{2}(2u^{2}-u^{4})}\).  Indeed its
discriminant quarter is
\[
\gamma^{2}(1-u^{2})^{2}-u^{2}(u^{2}-2)
=\gamma^{2}+s_0^{2}(2u^{2}-u^{4}),
\]
using \(s_0^{2}=1-\gamma^{2}\).  Moreover
\[
R_0(u)^{2}-\gamma^{2}(1-u^{2})^{2}=u^{2}(2-u^{2})>0,
\tag{4.5}
\]
so \(x_+(u)>0\) on \((0,\sqrt2)\) (the other factor
\(R_0(u)+\gamma(1-u^{2})\) is positive there).  Since \(q_u(0)<0\) and
\(q_u(x)\to+\infty\), we have
\[
q_u(x)<0\iff 0<x<x_+(u)\iff A<\frac{x_+(u)}{u^{\alpha}}=A_+(u).
\tag{4.6}
\]

It remains to show that \(A_+\) is strictly decreasing from \(+\infty\) to
\(0\).  First, as \(u\downarrow0\),
\(R_0(u)=\gamma+O(u^{2})\) and \(\gamma(1-u^{2})=\gamma+O(u^{2})\), so
\(x_+(u)=2\gamma+O(u^{2})\) and
\(A_+(u)=2\gamma u^{-\alpha}+O(u^{2-\alpha})\to+\infty\).
As \(u\uparrow\sqrt2\), \(1-u^{2}\to-1\), \(R_0(u)\to\gamma\), so
\(x_+(u)\to0\) and \(A_+(u)\to0\).

Differentiating \(A_+=x_+/u^{\alpha}\) and using
\(R_0'(u)=2s_0^{2}u(1-u^{2})/R_0(u)\) gives
\[
\frac{d}{du}A_+(u)
=\frac{1}{u^{\alpha+1}R_0(u)}
\Big[2u^{2}\big(-\gamma R_0(u)+s_0^{2}(1-u^{2})\big)
-\alpha R_0(u)x_+(u)\Big].
\tag{4.7}
\]
We show the bracket is strictly negative on \((0,\sqrt2)\).

* If \(1\le u<\sqrt2\), then \(1-u^{2}\le0\), so
  \(-\gamma R_0+s_0^{2}(1-u^{2})<0\); also \(x_+(u)>0\).  Hence the
  bracket is strictly negative.
* If \(0<u<1\), then
  \(-\gamma R_0+s_0^{2}(1-u^{2})\le s_0^{2}(1-u^{2})\) and
  \(x_+(u)=\gamma(1-u^{2})+R_0(u)>R_0(u)>0\).  Therefore it suffices to
  compare \(2u^{2}s_0^{2}(1-u^{2})\) with \(\alpha R_0(u)^{2}\).  But
  \[
  \alpha R_0(u)^{2}-2u^{2}s_0^{2}(1-u^{2})
  =\alpha\gamma^{2}
   +s_0^{2}\big(2(\alpha-1)u^{2}+(2-\alpha)u^{4}\big)>0
  \tag{4.8}
  \]
  for \(1<\alpha<2\).  Hence again the bracket in (4.7) is strictly
  negative.

Thus \(A_+\) is strictly decreasing on \((0,\sqrt2)\), from \(+\infty\) to
\(0\).  Consequently for every \(A>0\) there is a unique
\(u_*=u_*(A,\alpha)\in(0,\sqrt2)\) with \(A_+(u_*)=A\), and
\(A<A_+(u)\) holds exactly for \(u\in(0,u_*)\).  By (4.6) this proves (4.1);
at \(u=u_*\) one has \(q_u=0\), and for \(u>u_*\) one has \(q_u>0\), so
the equality and reverse inequality statements follow.

Finally, the continuous function \(u\mapsto
|1-u^{2}+A u^{\alpha}e^{i\theta}|\) tends to \(+\infty\) as \(u\to\infty\)
and equals \(1\) at \(u=0\) and \(u=u_*\), while being strictly less than
\(1\) on \((0,u_*)\).  Hence its reciprocal has a global maximum strictly
larger than \(1\), attained at some \(u\in(0,u_*)\); this proves the last
assertion.  \(\square\)

**Remark 4.2 (comparison with \(0<\alpha<1\)).**  For \(0<\alpha<1\),
\(\cos(\pi\alpha/2)>0\), and the quadratic in (4.3) has coefficient
\(+2\cos(\pi\alpha/2)(1-u^{2})\), so the positive root tends to \(0\) as
\(u\downarrow0\).  Then low-frequency amplification is not automatic and one
obtains the finite threshold \(\mathcal A_c(\alpha)<\infty\) of archived
`smy587bzq/m5`.  At \(\alpha=1\) our formula gives \(\gamma=0\), \(s_0=1\),
\(A_+(u)=\sqrt{2-u^{2}}\) on \((0,\sqrt2)\): amplification occurs iff
\(A<\sqrt2\) and \(u<\sqrt{2-A^{2}}\), the classical damped-oscillator
criterion.  For every \(\alpha>1\) we have \(\gamma>0\), which is why the
threshold disappears.

---

## 5. Scope, limitations and relation to archived work

* **Model.**  Equation (0.1) is the linearised (small-amplitude,
nonrelativistic-limit) fractional oscillator of archived Part V report `m2`
\((a=\lambda/m)\), with periodic forcing added.  It is not the nonlinear
finite-amplitude relativistic oscillator, and no claim is made about
turning points, energy monotonicity or relativistic frequency shifts.
* **What is new relative to the archive.**
  - Archived `m2` (Part V, Theorem 4.1) treated the homogeneous Caputo
    linear oscillator only for \(0<\alpha<1\) and left orders \(1<\alpha<2\)
    open (Open problem 3).
  - Archived `smy587bzq/m5` treated the sinusoidally driven linear oscillator
    for \(0<\alpha<1\) with the Weyl periodic response, global attraction and
    the sharp threshold \(\mathcal A_c(\alpha)\), and explicitly did not
    claim \(\alpha\ge1\) or non-sinusoidal forcing.
  - The present report proves: (i) the general periodic Weyl response for all
    \(0<\alpha<2\) and arbitrary periodic distributions/\(L^{2}\) data with
    sharp \(L^{2}\) operator norm; (ii) global well-posedness and exact
    algebraic transients for the \(1<\alpha<2\) Caputo initial-value problem,
    including the new slow tail \(t^{-(\alpha-1)}\) from \(v_0\);
    (iii) the \(1<\alpha<2\) resonance geometry, including strict
    monotonicity of \(A_+\), the unique cutoff \(u_*(A,\alpha)\), and the
    disappearance of the damping threshold.  The weighted-space Volterra
    proof of Lemma 3.1 is given here in full rather than cited.
* **What is not claimed.**  No result is claimed for the nonlinear
  finite-amplitude oscillator, for proper-time derivatives, for the
  Riemann--Liouville initial-value problem with finite lower limit \(0\), for
  orders \(\alpha\ge2\), or for non-periodic time-dependent forcing.  We do
  not identify a closed elementary formula for \(u_*(A,\alpha)\) beyond the
  unique-root characterization (0.9).  No literature-priority claim is made.
* **Verification.**  `verify.py` performs deterministic symbolic and
  numerical checks of all algebraic identities, of the periodic response and
  sharp \(L^{2}\) bound for non-sinusoidal forcing, of the monotonicity of
  \(A_+\) and the threshold geometry, of the absence of right-half-plane
  roots of \(D\), and of all three tail coefficients in (3.5) by independent
  high-precision Hankel-contour inversion.  Its saved output is
  `verify_output.txt`, ending in `ALL CHECKS PASSED`.
