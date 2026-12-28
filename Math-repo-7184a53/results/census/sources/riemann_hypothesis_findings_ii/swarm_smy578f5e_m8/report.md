# Arbitrary-order renormalized Hadamard calculus and general theta-kernel endpoint finite parts

**Member:** `m8`, swarm `smy578f5e`  
**Target:** Part II (theta kernels and Mellin representations), extending the archived cutoff/renormalized Hadamard report `smy55x32g/m8`.  
**Status:** self-contained theorem package. The Riemann Hypothesis (RH) is an open hypothesis throughout and is never asserted or proved. Every RH statement below is an explicitly labelled equivalence or zero-set reformulation.

---

## 0. Scope and summary

The accepted report `smy55x32g/m8` constructed the finite-part Hadamard integral of order \(\alpha>0\) for the two theta kernels \(\varphi,\psi\), proved its Mellin symbols \((-s/2)^{-\alpha}\Lambda_\eta(s)\) and \((-s/2)^{-\alpha}\Lambda(s)\), and defined the renormalized Hadamard derivative only for \(0<\alpha<1\). It explicitly left open (Section 7, items 2–3) the higher/variable-order Hadamard derivatives and general theta-kernel endpoint finite parts.

This report settles the arbitrary constant real-order Hadamard branch and the full real-characteristic theta kernel endpoint classification. The main new results are:

1. **General theta kernels with real characteristics.** For
   \[
   \vartheta_{a,b}(t)=\sum_{n\in\mathbb Z}e^{2\pi i n b}e^{-\pi(n+a)^2t}\qquad(a,b\in\mathbb R,\ t>0),
   \]
   the Poisson/Jacobi transform is
   \[
   \vartheta_{a,b}(t)=e^{-2\pi iab}t^{-1/2}\vartheta_{-b,a}(1/t).
   \]
   The endpoint behavior is classified completely: at \(t\downarrow0\), \(\vartheta_{a,b}\) is flat when \(b\notin\mathbb Z\), while for \(b\in\mathbb Z\) it equals \(t^{-1/2}\) plus a flat function; at \(t\to\infty\), it tends to \(e^{-2\pi iab}\) when \(a\in\mathbb Z\) and decays exponentially when \(a\notin\mathbb Z\). Thus the single subtraction \(q_{a,b}(t):=\vartheta_{a,b}(t)-\mathbf 1_{b\in\mathbb Z}t^{-1/2}\) is flat at \(0\) for every \(a,b\in\mathbb R\).

2. **Exact finite-part resolvent and dual Mellin series.** For every \(a,b\in\mathbb R\), \(\alpha>0\), \(t>0\),
   \[
   \mathcal R_\alpha^{a,b}(t)
   :=\lim_{\varepsilon\downarrow0}\left[
     \frac1{\Gamma(\alpha)}\int_\varepsilon^t
       \left(\log\frac tu\right)^{\alpha-1}\vartheta_{a,b}(u)\frac{du}{u}
     -\mathbf 1_{b\in\mathbb Z}\frac{E_\alpha(\log(t/\varepsilon))}
        {\sqrt t\,\Gamma(\alpha)}
   \right]
   \]
   exists and equals the absolutely convergent Weyl fractional integral of \(q_{a,b}\). Its Mellin transform in \(\Re s<0\) is
   \[
   \mathscr M[\mathcal R_\alpha^{a,b}](s)
   =\left(-\frac s2\right)^{-\alpha}\mathcal M_{a,b}(s),
   \qquad
   \mathcal M_{a,b}(s)=
   \begin{cases}
   \displaystyle
   \Gamma\!\left(\frac{1-s}{2}\right)\pi^{(s-1)/2}
   \sum_{m\in\mathbb Z\setminus\{0\}}e^{2\pi ima}|m|^{s-1},& b\in\mathbb Z,\\[3ex]
   \displaystyle
   e^{-2\pi iab}\Gamma\!\left(\frac{1-s}{2}\right)\pi^{(s-1)/2}
   \sum_{m\in\mathbb Z}e^{2\pi ima}|m-b|^{s-1},& b\notin\mathbb Z.
   \end{cases}
   \tag{0.1}
   \]
   Both series converge absolutely precisely for \(\Re s<0\).

3. **The four special kernels.** With
   \[
   \vartheta_3=\vartheta_{0,0}=1+2\psi,\qquad
   \vartheta_4=\vartheta_{0,1/2}=1-2\varphi,\qquad
   \vartheta_2=\vartheta_{1/2,0},
   \]
   the formula gives the exact Mellin symbols
   \[
   \mathcal M_{0,0}(s)=2\Lambda(s),\qquad
   \mathcal M_{0,1/2}(s)=-2\Lambda_\eta(s),\qquad
   \mathcal M_{1/2,0}(s)=2(2^s-1)\Lambda(s).
   \tag{0.2}
   \]
   The first two recover the \(\psi\)- and \(\varphi\)-identities of `smy55x32g/m8`; the third is a new theta-kernel branch. In \(0<\Re s<1\), the factor \(2^s-1\) is zero-free, so this branch has exactly the nontrivial zeta zeros.

4. **Arbitrary real-order one-parameter group.** On the logarithmic line \(x=\log t\), \(D_t=t\,d/dt=d/dx\), the Weyl fractional integral
   \[
   (\mathcal W_\alpha f)(t)=\frac1{\Gamma(\alpha)}
     \int_0^\infty w^{\alpha-1}f(te^{-w})\,dw\qquad(\alpha>0)
   \]
   and the renormalized operators \(\mathscr D_\alpha\) defined below satisfy
   \[
   \mathscr D_\alpha\mathscr D_\beta=\mathscr D_{\alpha+\beta}
   \qquad(\alpha,\beta\in\mathbb R),
   \]
   with \(\mathscr D_\alpha=D_t^k\mathcal W_{k-\alpha}\) for any integer \(k\ge\max(0,\alpha)\) (and \(\mathcal W_0=\mathrm{Id}\)); when \(k>\alpha\) this is \(D_t^k\mathcal R_{k-\alpha}^{a,b}\). For every \(a,b\in\mathbb R\) and \(\alpha\in\mathbb R\), the observable
   \[
   \mathcal H_\alpha^{a,b}(t):=\mathscr D_\alpha\bigl(q_{a,b}(e^{\,\cdot})\bigr)(\log t)
   \]
   has Mellin transform
   \[
   \mathscr M[\mathcal H_\alpha^{a,b}](s)
     =\left(-\frac s2\right)^{\alpha}\mathcal M_{a,b}(s),
     \qquad \Re s<0.
   \tag{0.3}
   \]
   For \(0<\alpha<1\), \(\mathcal H_\alpha^\varphi,\mathcal H_\alpha^\psi\) are exactly the derivative operators of `smy55x32g/m8`; for \(\alpha>1\) they are the higher-order Hadamard derivatives; for \(\alpha<0\) they are the finite-part Hadamard integrals. This extends the prior construction from \(0<\alpha<1\) to all real orders and supplies the exact composition law.

5. **Analytic continuation, monodromy, and RH reformulations.** For the special kernels, (0.3) continues to the slit plane \(\Omega=\mathbb C\setminus[0,\infty)\) as
   \[
   F_\alpha^\varphi(s)=\left(-\frac s2\right)^\alpha\Lambda_\eta(s),\quad
   F_\alpha^\psi(s)=\left(-\frac s2\right)^\alpha\Lambda(s),\quad
   F_\alpha^{\vartheta_2}(s)=2(2^s-1)\left(-\frac s2\right)^\alpha\Lambda(s).
   \tag{0.4}
   \]
   In \(0<\Re s<1\), each has zero set precisely the nontrivial zeros of \(\zeta\) (with multiplicity), and therefore
   \[
   \mathrm{RH}\iff
   \{s:0<\Re s<1,\ s\notin[0,\infty),\ F_\alpha^{K}(s)=0\}
     \subseteq\{s:\Re s=1/2\}
   \tag{0.5}
   \]
   for each \(K\in\{\varphi,\psi,\vartheta_2\}\) and every \(\alpha\in\mathbb R\). The monodromy boundary values on \(0<x<1\) are
   \[
   F_\alpha^{K}(x\pm i0)
     =\left(\frac x2\right)^\alpha e^{\mp i\pi\alpha}\,\Psi_K(x),
   \tag{0.6}
   \]
   where \(\Psi_\varphi=\Lambda_\eta\), \(\Psi_\psi=\Lambda\), \(\Psi_{\vartheta_2}=2(2^x-1)\Lambda\). These are reformulations only; no sign, positivity, or zero-free-region statement is proved.

No variable-order operator \(\alpha=\alpha(t)\) is treated; see Section 6. No literature-priority claim is made.

---

## 1. Theta kernels with characteristics

### 1.1 Definition and Poisson transform

For \(a,b\in\mathbb R\) and \(t>0\), set
\[
\vartheta_{a,b}(t)
 :=\sum_{n\in\mathbb Z}e^{2\pi i n b}e^{-\pi(n+a)^2 t}.
\tag{1.1}
\]
Because \(|e^{2\pi inb}|=1\), the series converges absolutely and locally uniformly on \((0,\infty)\), and defines a \(C^\infty\) function of \(t>0\).

### Lemma 1.1 (Poisson/Jacobi transform)

For all \(a,b\in\mathbb R\) and \(t>0\),
\[
\boxed{\ \vartheta_{a,b}(t)
 =e^{-2\pi iab}\,t^{-1/2}\,\vartheta_{-b,a}(1/t).\ }
\tag{1.2}
\]

**Proof.** Let \(f(x)=e^{2\pi ibx}e^{-\pi(x+a)^2t}\), which is a Schwartz function of \(x\in\mathbb R\). Poisson summation gives
\[
\sum_{n\in\mathbb Z}f(n)=\sum_{m\in\mathbb Z}\widehat f(m),
\qquad
\widehat f(\xi)=\int_{\mathbb R}f(x)e^{-2\pi i x\xi}\,dx.
\]
Put \(y=x+a\). Then
\[
\widehat f(\xi)
 =e^{-2\pi iab}\int_{\mathbb R}e^{-\pi ty^2}e^{2\pi i(b-\xi)y}\,dy
 =e^{-2\pi iab}t^{-1/2}e^{-\pi(\xi-b)^2/t}.
\]
Thus
\[
\vartheta_{a,b}(t)
 =e^{-2\pi iab}t^{-1/2}\sum_{m\in\mathbb Z}e^{-\pi(m-b)^2/t}
 =e^{-2\pi iab}t^{-1/2}\vartheta_{-b,a}(1/t),
\]
which is (1.2). \(\square\)

### 1.2 Complete endpoint classification

Let \(d(x,\mathbb Z):=\operatorname{dist}(x,\mathbb Z)\) for \(x\in\mathbb R\), and let \(\mathbf 1_E\) denote the indicator of a set \(E\).

### Lemma 1.2 (endpoint asymptotics)

Let \(a,b\in\mathbb R\) and \(\vartheta_{a,b}\) be given by (1.1).

1. **At \(t\downarrow0\).**
   - If \(b\notin\mathbb Z\), then \(\vartheta_{a,b}\) is flat at \(0\): for every \(N\ge0\) there is \(C_N>0\) such that
     \[
     |\vartheta_{a,b}(t)|\le C_N t^N\qquad(0<t\le1).
     \tag{1.3}
     \]
   - If \(b\in\mathbb Z\), then
     \[
     |\vartheta_{a,b}(t)-t^{-1/2}|\le C_N t^N
     \qquad(0<t\le1,\ N\ge0).
     \tag{1.4}
     \]
2. **At \(t\to\infty\).**
   - If \(a\notin\mathbb Z\), put \(\delta_a:=d(a,\mathbb Z)>0\). There is \(C>0\) such that
     \[
     |\vartheta_{a,b}(t)|\le C e^{-\pi\delta_a^2 t}\qquad(t\ge1).
     \tag{1.5}
     \]
   - If \(a\in\mathbb Z\), then
     \[
     \vartheta_{a,b}(t)=e^{-2\pi iab}+O(e^{-\pi t})\qquad(t\ge1).
     \tag{1.6}
     \]
     In particular \(\vartheta_{a,b}\) is bounded on \([1,\infty)\).

Consequently, for every \(a,b\in\mathbb R\) the function
\[
q_{a,b}(t):=\vartheta_{a,b}(t)-\mathbf 1_{b\in\mathbb Z}\,t^{-1/2}
\tag{1.7}
\]
is \(C^\infty\) on \((0,\infty)\), flat at \(0\) (i.e. \(|q_{a,b}(t)|\le C_Nt^N\) for every \(N\) as \(t\downarrow0\)), and bounded on \([1,\infty)\); moreover \(q_{a,b}(t)=O(t^{-1/2})\) when \(a\notin\mathbb Z\), and \(q_{a,b}(t)\) tends to a finite constant when \(a\in\mathbb Z\).

**Proof.** By (1.2) and \(u:=1/t\to\infty\),
\[
\vartheta_{a,b}(t)=e^{-2\pi iab}t^{-1/2}\sum_{m\in\mathbb Z}e^{2\pi ima}e^{-\pi(m-b)^2u}.
\tag{1.8}
\]
If \(b\notin\mathbb Z\), then \(\delta_b:=d(b,\mathbb Z)>0\), so every \(m\) has \(|m-b|\ge\delta_b\). Hence the sum in (1.8) is bounded by
\[
e^{-\pi\delta_b^2u}\sum_{m\in\mathbb Z}e^{-\pi((m-b)^2-\delta_b^2)u}
 \le C_0 e^{-\pi\delta_b^2u}\qquad(u\ge1),
\]
and \(t^{-1/2}e^{-\pi\delta_b^2/t}=O(t^N)\) for every \(N\). This proves (1.3). If \(b=j\in\mathbb Z\), the term \(m=j\) in (1.8) is \(e^{2\pi ija}\), and the phase \(e^{-2\pi iab}\) cancels it because \(b=j\); hence
\[
\vartheta_{a,j}(t)=t^{-1/2}\left(1+
  \sum_{m\ne j}e^{2\pi ima}e^{-\pi(m-j)^2/t}\right),
\]
and the sum over \(m\ne j\) is \(O(e^{-\pi/t})\), giving (1.4).

For \(t\to\infty\), use the defining series (1.1). If \(a\notin\mathbb Z\), then \(|n+a|\ge\delta_a\) for all \(n\), so
\[
|\vartheta_{a,b}(t)|\le\sum_n e^{-\pi(n+a)^2t}
 \le e^{-\pi\delta_a^2t}\sum_n e^{-\pi((n+a)^2-\delta_a^2)t}
 \le C e^{-\pi\delta_a^2t},
\]
proving (1.5). If \(a=m\in\mathbb Z\), the term \(n=-m\) equals \(e^{-2\pi imb}=e^{-2\pi iab}\), and all other terms have \(|n+m|\ge1\), so
\[
\left|\vartheta_{a,b}(t)-e^{-2\pi iab}\right|
 \le\sum_{n\ne -m}e^{-\pi(n+m)^2t}
 =2\sum_{k=1}^\infty e^{-\pi k^2t}\le C e^{-\pi t},
\]
which proves (1.6). The assertions for \(q_{a,b}\) follow immediately. \(\square\)

### 1.3 The four classical kernels

At the four half-integer/integer characteristics one recovers the classical Jacobi theta constants:
\[
\vartheta_3(t):=\vartheta_{0,0}(t)=1+2\psi(t),\qquad
\vartheta_4(t):=\vartheta_{0,1/2}(t)=1-2\varphi(t),
\tag{1.9}
\]
\[
\vartheta_2(t):=\vartheta_{1/2,0}(t)
 =2\sum_{m=0}^\infty e^{-\pi(m+1/2)^2t},
\tag{1.10}
\]
where, as in the archived Part II report and `smy55x32g/m8`,
\[
\varphi(t)=\sum_{n=1}^\infty(-1)^{n-1}e^{-\pi n^2t},\qquad
\psi(t)=\sum_{n=1}^\infty e^{-\pi n^2t}.
\]
Formula (1.2) gives the standard identities \(\vartheta_3(t)=t^{-1/2}\vartheta_3(1/t)\) and \(\vartheta_2(t)=t^{-1/2}\vartheta_4(1/t)\).

---

## 2. Finite-part Hadamard integrals for general theta kernels

### 2.1 Definitions

For \(\alpha>0\), \(\varepsilon>0\) and a measurable function \(f\) on \([\varepsilon,\infty)\), let
\[
I_\varepsilon^{\alpha,H}f(t)
 :=\frac1{\Gamma(\alpha)}\int_\varepsilon^t
   \left(\log\frac tu\right)^{\alpha-1}f(u)\,\frac{du}{u},
 \qquad t>\varepsilon.
\tag{2.1}
\]
Recall from `smy55x32g/m8` the smooth function
\[
E_\alpha(W):=\int_0^W w^{\alpha-1}e^{w/2}\,dw
 =W^\alpha\sum_{k=0}^\infty\frac{(W/2)^k}{k!(\alpha+k)}.
\tag{2.2}
\]
For \(\alpha>0\), \(a,b\in\mathbb R\) and \(t>0\), define the finite part
\[
\mathcal R_\alpha^{a,b}(t)
 :=\lim_{\varepsilon\downarrow0}\left[
   I_\varepsilon^{\alpha,H}\vartheta_{a,b}(t)
   -\mathbf 1_{b\in\mathbb Z}\,
     \frac{E_\alpha(\log(t/\varepsilon))}{\sqrt t\,\Gamma(\alpha)}
   \right],
\tag{2.3}
\]
where for \(\varepsilon\ge t\) the integral is understood as \(0\). Also, for \(\alpha>0\), define the Weyl-type integral
\[
(\mathcal W_\alpha f)(t):
 =\frac1{\Gamma(\alpha)}\int_0^\infty
   w^{\alpha-1}f(te^{-w})\,dw
\tag{2.4}
\]
whenever it converges.

### Theorem 2.1 (existence and canonical integral representation)

For all \(a,b\in\mathbb R\), \(\alpha>0\) and \(t>0\), the limit (2.3) exists and
\[
\boxed{\
 \mathcal R_\alpha^{a,b}(t)
 =(\mathcal W_\alpha q_{a,b})(t)
 =\frac1{\Gamma(\alpha)}\int_0^\infty
   w^{\alpha-1}q_{a,b}(te^{-w})\,dw,\ }
\tag{2.5}
\]
where \(q_{a,b}\) is defined in (1.7). The integral converges absolutely and defines a \(C^\infty\) function of \(t>0\), flat at \(t=0\).

**Proof.** Put \(W=\log(t/\varepsilon)\) and substitute \(u=te^{-w}\) in (2.1):
\[
I_\varepsilon^{\alpha,H}\vartheta_{a,b}(t)
 =\frac1{\Gamma(\alpha)}\int_0^W w^{\alpha-1}
   \vartheta_{a,b}(te^{-w})\,dw.
\]
Since \(\vartheta_{a,b}(u)=\mathbf 1_{b\in\mathbb Z}u^{-1/2}+q_{a,b}(u)\) by (1.7),
\[
\frac1{\Gamma(\alpha)}\int_0^W w^{\alpha-1}
 \mathbf 1_{b\in\mathbb Z}(te^{-w})^{-1/2}\,dw
 =\mathbf 1_{b\in\mathbb Z}\frac{t^{-1/2}E_\alpha(W)}{\Gamma(\alpha)}.
\]
Subtracting the counterterm in (2.3) leaves
\[
\frac1{\Gamma(\alpha)}\int_0^W w^{\alpha-1}q_{a,b}(te^{-w})\,dw.
\tag{2.6}
\]
For fixed \(t>0\), \(te^{-w}\downarrow0\) as \(w\to\infty\). By Lemma 1.2, for any \(N>\alpha\) there is \(C_N>0\) such that
\[
|q_{a,b}(te^{-w})|\le C_N (te^{-w})^N
 =C_Nt^N e^{-Nw}\qquad(w\ge \log t),
\]
so the integrand in (2.6) is dominated by an integrable function on \([1,\infty)\). Near \(w=0\), \(w^{\alpha-1}\) is integrable and \(q_{a,b}(te^{-w})\) is bounded. Hence the limit \(W\to\infty\) exists and equals (2.5). Smoothness in \(t>0\) follows by differentiating under the integral (using the flatness of \(q_{a,b}\) at \(0\) for \(w\ge\log t\) and smoothness near \(w=0\)). \(\square\)

### Theorem 2.2 (Mellin transform and dual series)

Let \(a,b\in\mathbb R\), \(\alpha>0\). For \(\Re s<0\),
\[
\boxed{\
 \mathscr M[\mathcal R_\alpha^{a,b}](s)
 =\left(-\frac s2\right)^{-\alpha}\mathcal M_{a,b}(s),\ }
\tag{2.7}
\]
where \(\mathscr M g(s)=\int_0^\infty t^{s/2-1}g(t)\,dt\) and \(\mathcal M_{a,b}(s)\) is given explicitly by
\[
\mathcal M_{a,b}(s)=
\begin{cases}
\displaystyle
\Gamma\!\left(\frac{1-s}{2}\right)\pi^{(s-1)/2}
\sum_{m\in\mathbb Z\setminus\{0\}}e^{2\pi ima}|m|^{s-1},& b\in\mathbb Z,\\[3ex]
\displaystyle
e^{-2\pi iab}\Gamma\!\left(\frac{1-s}{2}\right)\pi^{(s-1)/2}
\sum_{m\in\mathbb Z}e^{2\pi ima}|m-b|^{s-1},& b\notin\mathbb Z.
\end{cases}
\tag{2.8}
\]
The series in (2.8) converge absolutely precisely for \(\Re s<0\). Moreover, in \(\Re s<0\),
\[
\mathcal M_{a,b}(s)=\mathcal M q_{a,b}(s/2).
\tag{2.9}
\]

**Proof.** Put \(z=s/2\), so \(\Re z<0\). By (2.5),
\[
\mathcal M[\mathcal R_\alpha^{a,b}](2z)
 =\int_0^\infty t^{z-1}\frac1{\Gamma(\alpha)}
   \int_0^\infty w^{\alpha-1}q_{a,b}(te^{-w})\,dw\,dt.
\]
The integrand is absolutely integrable: after the substitution \(u=te^{-w}\) the double integral becomes
\[
\frac1{\Gamma(\alpha)}
 \left(\int_0^\infty |u^{z-1}q_{a,b}(u)|\,du\right)
 \left(\int_0^\infty w^{\alpha-1}e^{\Re z\,w}\,dw\right)<\infty,
\]
because \(q_{a,b}\) is flat at \(0\) and bounded at \(\infty\), and \(\Re z<0\). Therefore Fubini gives
\[
\mathcal M[\mathcal R_\alpha^{a,b}](2z)
 =(-z)^{-\alpha}\int_0^\infty u^{z-1}q_{a,b}(u)\,du
 =(-z)^{-\alpha}\mathcal M q_{a,b}(z),
\]
which is (2.7) with \(s=2z\).

It remains to compute \(\mathcal M q_{a,b}(z)\) in \(\Re z<0\).

*Case 1: \(b\notin\mathbb Z\).* Here \(q_{a,b}=\vartheta_{a,b}\). Using (1.2) and the substitution \(v=1/t\),
\[
\mathcal M q_{a,b}(z)
 =\int_0^\infty t^{z-1}e^{-2\pi iab}t^{-1/2}
   \vartheta_{-b,a}(1/t)\,dt
 =e^{-2\pi iab}\int_0^\infty v^{-z-1/2}\vartheta_{-b,a}(v)\,dv.
\tag{2.10}
\]
For \(\Re z<0\), the integral converges absolutely: as \(v\downarrow0\), Lemma 1.2 gives \(\vartheta_{-b,a}(v)=O(v^{-1/2})\) (or is flat), so the integrand is \(O(v^{-\Re z-1})\) near \(0\); as \(v\to\infty\), \(\vartheta_{-b,a}(v)\) is bounded or decays exponentially. Expanding
\[
\vartheta_{-b,a}(v)=\sum_{m\in\mathbb Z}e^{2\pi ima}e^{-\pi(m-b)^2v}
\]
and using
\[
\int_0^\infty v^{-z-1/2}e^{-\pi(m-b)^2v}\,dv
 =\Gamma\!\left(\frac12-z\right)\pi^{z-1/2}|m-b|^{2z-1}
\tag{2.11}
\]
(valid because \(\Re(2z-1)<-1\)), together with Fubini justified by absolute convergence of
\(\sum_m |m-b|^{\Re(2z-1)}\), one obtains
\[
\mathcal M q_{a,b}(z)
 =e^{-2\pi iab}\Gamma\!\left(\frac12-z\right)\pi^{z-1/2}
   \sum_{m\in\mathbb Z}e^{2\pi ima}|m-b|^{2z-1}.
\tag{2.12}
\]
Replacing \(z=s/2\) gives the second line of (2.8).

*Case 2: \(b=j\in\mathbb Z\).* Then \(e^{2\pi inj}=1\), so \(\vartheta_{a,b}=\vartheta_{a,0}\). From (1.2) with \(b=0\),
\[
\vartheta_{a,0}(t)=t^{-1/2}\vartheta_{0,a}(1/t),
\qquad
q_{a,0}(t)=t^{-1/2}\bigl(\vartheta_{0,a}(1/t)-1\bigr).
\]
Substituting \(v=1/t\) gives
\[
\mathcal M q_{a,0}(z)
 =\int_0^\infty v^{-z-1/2}\bigl(\vartheta_{0,a}(v)-1\bigr)\,dv.
\tag{2.13}
\]
Now
\[
\vartheta_{0,a}(v)-1=\sum_{m\in\mathbb Z\setminus\{0\}}e^{2\pi ima}e^{-\pi m^2v}.
\]
Termwise integration as in (2.11), justified for \(\Re z<0\) by \(\sum_{m\ne0}|m|^{\Re(2z-1)}<\infty\), yields
\[
\mathcal M q_{a,0}(z)
 =\Gamma\!\left(\frac12-z\right)\pi^{z-1/2}
   \sum_{m\in\mathbb Z\setminus\{0\}}e^{2\pi ima}|m|^{2z-1},
\tag{2.14}
\]
which is the first line of (2.8) after \(z=s/2\). \(\square\)

### Corollary 2.3 (the four special kernels)

Let \(q:=\varphi-\frac12\) and \(r:=\psi-\frac1{2\sqrt t}+\frac12\) be the flat remainders of `smy55x32g/m8`. Then
\[
q_{0,0}(t)=2r(t)=\vartheta_3(t)-t^{-1/2},\qquad
q_{0,1/2}(t)=-2q(t)=\vartheta_4(t),
\tag{2.15}
\]
and
\[
q_{1/2,0}(t)=\vartheta_2(t)-t^{-1/2}.
\tag{2.16}
\]
The corresponding dual series evaluate exactly as
\[
\boxed{\
 \mathcal M_{0,0}(s)=2\Lambda(s),\qquad
 \mathcal M_{0,1/2}(s)=-2\Lambda_\eta(s),\qquad
 \mathcal M_{1/2,0}(s)=2(2^s-1)\Lambda(s),\ }
\tag{2.17}
\]
where \(\Lambda(s)=\pi^{-s/2}\Gamma(s/2)\zeta(s)\) and \(\Lambda_\eta(s)=(1-2^{1-s})\Lambda(s)\). Consequently, for every \(\alpha>0\),
\[
\mathscr M[\mathcal R_\alpha^{0,0}](s)=2\left(-\frac s2\right)^{-\alpha}\Lambda(s),\quad
\mathscr M[\mathcal R_\alpha^{0,1/2}](s)=-2\left(-\frac s2\right)^{-\alpha}\Lambda_\eta(s),
\tag{2.18}
\]
\[
\mathscr M[\mathcal R_\alpha^{1/2,0}](s)=2(2^s-1)\left(-\frac s2\right)^{-\alpha}\Lambda(s)
\qquad(\Re s<0).
\tag{2.19}
\]

**Proof.** The identities in (2.15)–(2.16) follow directly from (1.9)–(1.10) and the definitions of \(q,r\).

For (2.17), use the functional equation \(\Lambda(s)=\Lambda(1-s)=\pi^{(s-1)/2}\Gamma((1-s)/2)\zeta(1-s)\), i.e.
\[
\Gamma\!\left(\frac{1-s}{2}\right)\pi^{(s-1)/2}\zeta(1-s)=\Lambda(s).
\tag{2.20}
\]
In the first line of (2.8) with \(a=0\) and \(b\in\mathbb Z\),
\[
\sum_{m\ne0}|m|^{s-1}=2\zeta(1-s),
\]
so \(\mathcal M_{0,0}(s)=2\Lambda(s)\).

For \(a=0,b=1/2\), the second line of (2.8) gives
\[
\sum_{m\in\mathbb Z}|m-\tfrac12|^{s-1}
 =2\sum_{k=0}^\infty(k+\tfrac12)^{s-1}.
\]
Putting \(w=1-s\),
\[
2\sum_{k=0}^\infty(k+\tfrac12)^{-w}
 =2\cdot 2^w\sum_{k=0}^\infty(2k+1)^{-w}
 =2^{w+1}(1-2^{-w})\zeta(w)
 =2(2^{1-s}-1)\zeta(1-s).
\]
Multiplying by \(\Gamma((1-s)/2)\pi^{(s-1)/2}\) and using (2.20),
\[
\mathcal M_{0,1/2}(s)=2(2^{1-s}-1)\Lambda(s)=-2\Lambda_\eta(s).
\]

For \(a=1/2,b=0\), the first line of (2.8) gives
\[
\sum_{m\ne0}(-1)^m|m|^{s-1}
 =2\sum_{m=1}^\infty(-1)^m m^{s-1}
 =-2\eta(1-s),
\]
where \(\eta(w)=(1-2^{1-w})\zeta(w)\). Since \(\eta(1-s)=(1-2^s)\zeta(1-s)\),
\[
\mathcal M_{1/2,0}(s)
 =\Gamma\!\left(\frac{1-s}{2}\right)\pi^{(s-1)/2}
   \bigl(-2(1-2^s)\zeta(1-s)\bigr)
 =2(2^s-1)\Lambda(s).
\]
Finally (2.18)–(2.19) follow from (2.7). \(\square\)

### Remark 2.4 (rational characteristics)

If \(a,b\in\mathbb Q\), the series in (2.8) are periodic-coefficient Dirichlet series (after extracting the phase), hence linear combinations of Hurwitz/Dirichlet \(L\)-series and admit meromorphic continuation. Only the cases \((0,0),(0,1/2),(1/2,0)\) are used for zeta zero-set statements below. No generalized Riemann hypothesis is asserted or needed.

---

## 3. Arbitrary real-order renormalized Hadamard calculus

### 3.1 Weyl fractional calculus on the logarithmic line

Put \(x=\log t\) and, for a function \(F:\mathbb R\to\mathbb C\), define the class \(\mathfrak A\) by:
\[
F\in\mathfrak A
\iff
\begin{cases}
F\in C^\infty(\mathbb R),\\[1mm]
\forall\,j,N\ge0,\quad F^{(j)}(x)=O(e^{-N|x|})\quad(x\to-\infty),\\[1mm]
\forall\,j\ge0\ \exists M_j\ge0,\quad F^{(j)}(x)=O((1+|x|)^{M_j})\quad(x\to+\infty).
\end{cases}
\tag{3.1}
\]
By Lemma 1.2 and differentiation of the theta series/modular formula, the function
\[
F_{a,b}(x):=q_{a,b}(e^x)
\tag{3.2}
\]
belongs to \(\mathfrak A\) for every \(a,b\in\mathbb R\).

For \(\alpha>0\), define on the line
\[
(\mathcal W_\alpha F)(x):=\frac1{\Gamma(\alpha)}
 \int_0^\infty w^{\alpha-1}F(x-w)\,dw
 =\frac1{\Gamma(\alpha)}\int_{-\infty}^x(x-y)^{\alpha-1}F(y)\,dy,
\tag{3.3}
\]
and set \(\mathcal W_0F:=F\). We write \(D_x=d/dx\).

### Lemma 3.1 (Weyl calculus on \(\mathfrak A\))

For \(\alpha,\beta>0\):
1. \(\mathcal W_\alpha\) maps \(\mathfrak A\) into \(\mathfrak A\).
2. \(D_x\mathcal W_\alpha F=\mathcal W_\alpha D_xF\) for all \(F\in\mathfrak A\).
3. \(D_x\mathcal W_\alpha F=\mathcal W_{\alpha-1}F\) for every \(\alpha>1\) and \(F\in\mathfrak A\); moreover \(D_x\mathcal W_1F=F\).
4. \(\mathcal W_\alpha\mathcal W_\beta F=\mathcal W_{\alpha+\beta}F\) for all \(F\in\mathfrak A\).

**Proof.** (1) In (3.3), for fixed \(x\) only values \(F(y)\) with \(y\le x\) enter. As \(x\to-\infty\), choose \(N'>N\) and use \(F^{(j)}(x-w)=O(e^{-N'|x-w|})\) for \(w\ge0\), where \(|x-w|=|x|+w\); then
\[
|(\mathcal W_\alpha F)(x)|
 \le C_{N'}\int_0^\infty w^{\alpha-1}e^{-N'|x-w|}\,dw
 =O(e^{-N|x|})
\]
and similarly for derivatives. As \(x\to+\infty\), split the integral over \(0\le w\le 2|x|+2\), where \(F(y)=O((1+|x-w|)^{M})\le C(1+|x|)^M\) and \(w^{\alpha-1}\) is integrable up to \(2|x|+2\), from \(w\ge2|x|+2\), where \(y=x-w\le-|x|-2\) and \(F(y)\) is super-polynomially small; this gives \((\mathcal W_\alpha F)(x)=O((1+|x|)^{M+\alpha})\), and similarly for derivatives.

(2) For \(h\ne0\),
\[
\frac{F(x+h-w)-F(x-w)}{h}
 =\frac1h\int_{x-w}^{x+h-w}F'(s)\,ds.
\]
For \(w\in(0,1)\) this is bounded by \(\sup_{|s-x|\le1}|F'(s)|\), and \(w^{\alpha-1}\) is integrable. For \(w\ge1\), \(x+h-w\le x+1-w\to-\infty\); the bound is \(O((1+|x|+w)^M)\) for \(w\le2|x|+2\) and \(O(e^{-Nw})\) for large \(w\), giving a dominated integrable majorant. Letting \(h\to0\) in the difference quotient of (3.3) yields \(D_x\mathcal W_\alpha F=\mathcal W_\alpha D_xF\).

(3) If \(\alpha>1\), differentiating (3.3) gives
\[
D_x(\mathcal W_\alpha F)(x)
 =\frac{\alpha-1}{\Gamma(\alpha)}
   \int_{-\infty}^x(x-y)^{\alpha-2}F(y)\,dy
 =\frac1{\Gamma(\alpha-1)}\int_{-\infty}^x(x-y)^{\alpha-2}F(y)\,dy
 =\mathcal W_{\alpha-1}F(x),
\]
the boundary term \((x-y)^{\alpha-1}F(y)\big|_{y\to x}=0\) because \(\alpha-1>0\). For \(\alpha=1\), \(\mathcal W_1F(x)=\int_{-\infty}^xF(y)\,dy\), so \(D_x\mathcal W_1F=F\).

(4) By absolute convergence and Tonelli/Fubini,
\[
\begin{aligned}
(\mathcal W_\alpha\mathcal W_\beta F)(x)
 &=\frac1{\Gamma(\alpha)\Gamma(\beta)}
   \int_0^\infty\int_0^\infty
   w^{\alpha-1}v^{\beta-1}F(x-w-v)\,dv\,dw\\
 &=\frac1{\Gamma(\alpha)\Gamma(\beta)}
   \int_0^\infty u^{\alpha+\beta-1}F(x-u)
   \left(\int_0^1 s^{\alpha-1}(1-s)^{\beta-1}\,ds\right)du\\
 &=\frac{B(\alpha,\beta)}{\Gamma(\alpha)\Gamma(\beta)}
   \int_0^\infty u^{\alpha+\beta-1}F(x-u)\,du
 =\mathcal W_{\alpha+\beta}F(x),
\end{aligned}
\]
where \(u=w+v\), \(w=su\), and \(B(\alpha,\beta)=\Gamma(\alpha)\Gamma(\beta)/\Gamma(\alpha+\beta)\). \(\square\)

### 3.2 The renormalized operators of arbitrary real order

Let \(\alpha\in\mathbb R\). Choose an integer \(k\ge0\) with \(k\ge\alpha\) and \(k\ge0\); for instance \(k=0\) if \(\alpha\le0\), and \(k=\lceil\alpha\rceil\) if \(\alpha>0\) (or \(k=\alpha\) if \(\alpha\in\mathbb N\)). Define
\[
\mathscr D_\alpha F:=D_x^k\mathcal W_{k-\alpha}F,
\qquad F\in\mathfrak A,
\tag{3.4}
\]
where \(\mathcal W_0=\mathrm{Id}\).

### Lemma 3.2 (representation independence and group law)

1. The operator (3.4) is independent of the admissible integer \(k\).
2. \(\mathscr D_\alpha\) maps \(\mathfrak A\) into \(\mathfrak A\).
3. For all \(\alpha,\beta\in\mathbb R\) and \(F\in\mathfrak A\),
   \[
   \boxed{\ \mathscr D_\alpha\mathscr D_\beta F
     =\mathscr D_{\alpha+\beta}F.\ }
   \tag{3.5}
   \]

**Proof.** If \(k_2=k_1+r\) with \(r\ge1\) and both \(k_j\) are admissible, then \(k_1-\alpha\ge0\) and
\[
D_x^{k_2}\mathcal W_{k_2-\alpha}F
 =D_x^{k_1}D_x^r\mathcal W_{(k_1-\alpha)+r}F.
\]
By Lemma 3.1(3), \(D_x^r\mathcal W_{\gamma+r}=\mathcal W_\gamma\) for \(\gamma=k_1-\alpha\) if \(\gamma>0\) (apply \(D_x\mathcal W_{\gamma+1}=\mathcal W_\gamma\) \(r\) times); if \(\gamma=0\), then \(D_x^r\mathcal W_r=\mathrm{Id}\) by the same identity ending with \(D_x\mathcal W_1=\mathrm{Id}\). Thus the two expressions agree. This proves (1); (2) follows from Lemma 3.1(1).

For (3), choose admissible integers \(k,l\) for \(\alpha,\beta\). By (1) and Lemma 3.1(2),
\[
\begin{aligned}
\mathscr D_\alpha\mathscr D_\beta F
 &=D_x^k\mathcal W_{k-\alpha}D_x^l\mathcal W_{l-\beta}F\\
 &=D_x^kD_x^l\mathcal W_{k-\alpha}\mathcal W_{l-\beta}F
  &&(\text{\(D_x\) commutes with }\mathcal W)\\
 &=D_x^{k+l}\mathcal W_{k+l-\alpha-\beta}F
  &&(\text{Lemma 3.1(4)}).
\end{aligned}
\]
Since \(k+l\) is an admissible integer for \(\alpha+\beta\) (\(k+l\ge0\) and \(k+l\ge\alpha+\beta\)), (1) identifies this with \(\mathscr D_{\alpha+\beta}F\). \(\square\)

### 3.3 Arbitrary-order theta observables and their Mellin transforms

For \(a,b\in\mathbb R\) and \(\alpha\in\mathbb R\), define
\[
\mathcal H_\alpha^{a,b}(t)
 :=\bigl(\mathscr D_\alpha F_{a,b}\bigr)(\log t),
 \qquad t>0,
\tag{3.6}
\]
with \(F_{a,b}(x)=q_{a,b}(e^x)\). Concretely:

- if \(\alpha=0\), \(\mathcal H_0^{a,b}=q_{a,b}\);
- if \(\alpha<0\), \(\mathcal H_\alpha^{a,b}=\mathcal R_{-\alpha}^{a,b}=\mathcal W_{-\alpha}q_{a,b}\), the finite-part Hadamard integral of Theorem 2.1;
- if \(\alpha>0\) and \(k=\lfloor\alpha\rfloor+1\), with \(\beta=k-\alpha\in(0,1]\),
  \[
  \mathcal H_\alpha^{a,b}(t)
   =(t\frac d{dt})^k\mathcal R_\beta^{a,b}(t)
   =\mathcal W_\beta\bigl(D_t^kq_{a,b}\bigr)(t),
  \tag{3.7}
  \]
  where the second equality uses \(D_x\mathcal W_\beta=\mathcal W_\beta D_x\) (Lemma 3.1(2)). For \(0<\alpha<1\), this is exactly \(t\frac d{dt}\mathcal R_{1-\alpha}^{a,b}\), the derivative of `smy55x32g/m8`; for integer \(\alpha=m\ge1\), (3.4) with \(k=m\) gives \(\mathcal H_m^{a,b}=(t\,d/dt)^m q_{a,b}\).

### Theorem 3.3 (Mellin symbol for every real order)

For all \(a,b\in\mathbb R\), \(\alpha\in\mathbb R\) and \(\Re s<0\),
\[
\boxed{\
 \mathscr M[\mathcal H_\alpha^{a,b}](s)
 =\left(-\frac s2\right)^{\alpha}\mathcal M_{a,b}(s),\ }
\tag{3.8}
\]
where \(\mathcal M_{a,b}\) is the dual series of (2.8). The right-hand side provides the meromorphic continuation in \(s\) when \(\mathcal M_{a,b}\) has one (in particular for rational \(a,b\) and for the four special kernels).

**Proof.** Put \(z=s/2\) and \(H(x):=(\mathscr D_\alpha F_{a,b})(x)\), so \(\mathcal H_\alpha^{a,b}(e^x)=H(x)\). Choose admissible \(k\) and set \(\gamma=k-\alpha\ge0\). Then \(H=D_x^k\mathcal W_\gamma F_{a,b}\).

For \(\alpha=0\), \(H=F_{a,b}=q_{a,b}(e^x)\), and the claim is (2.9), already proved.

For \(\gamma>0\), convolving with \(\mathcal W_\gamma\) in the \(x\)-variable gives the multiplier
\[
\int_0^\infty e^{zw}\frac{w^{\gamma-1}}{\Gamma(\gamma)}\,dw
 =(-z)^{-\gamma}\qquad(\Re z<0).
\]
Integration by parts \(k\) times in \(x\), with boundary terms vanishing because \(F_{a,b}\) and its derivatives are flat at \(-\infty\) and grow at most polynomially at \(+\infty\) while \(\Re z<0\), gives the multiplier \((-z)^k\). Hence
\[
\int_{\mathbb R}e^{zx}H(x)\,dx
 =(-z)^k(-z)^{-\gamma}\int_{\mathbb R}e^{zx}F_{a,b}(x)\,dx
 =(-z)^\alpha\int_0^\infty u^{z-1}q_{a,b}(u)\,du.
\]
But \(\int_{\mathbb R}e^{zx}H(x)\,dx
 =\int_0^\infty t^{z-1}\mathcal H_\alpha^{a,b}(t)\,dt
 =\mathscr M[\mathcal H_\alpha^{a,b}](2z)\). Combining with (2.9) yields (3.8). If \(\gamma=0\) (i.e. \(k=\alpha\)), the same computation uses \(\mathcal W_0=\mathrm{Id}\) and \(D_x^k\) directly. \(\square\)

### 3.4 The classical kernels \(\varphi,\psi,\vartheta_2\), monodromy, and RH

Let \(\Lambda(s)=\pi^{-s/2}\Gamma(s/2)\zeta(s)\), \(\Lambda_\eta(s)=(1-2^{1-s})\Lambda(s)\), and define for \(\alpha\in\mathbb R\):
\[
F_\alpha^\varphi(s):=\left(-\frac s2\right)^\alpha\Lambda_\eta(s),\qquad
F_\alpha^\psi(s):=\left(-\frac s2\right)^\alpha\Lambda(s),
\tag{3.9}
\]
\[
F_\alpha^{\vartheta_2}(s)
 :=2(2^s-1)\left(-\frac s2\right)^\alpha\Lambda(s).
\tag{3.10}
\]
Here \((-s/2)^\alpha\) is defined on the slit plane \(\Omega:=\mathbb C\setminus[0,\infty)\) using the principal logarithm with \(-\pi<\arg z<\pi\). On \(\Re s<0\), \(-s/2>0\), so this is the ordinary positive power.

### Corollary 3.4 (extension of `smy55x32g/m8` and new \(\vartheta_2\) branch)

1. For \(\alpha\in\mathbb R\), the functions \(F_\alpha^\varphi,F_\alpha^\psi,F_\alpha^{\vartheta_2}\) are the analytic continuations to \(\Omega\) of the Mellin transforms of the following observables:
   \[
   \mathcal H_\alpha^\varphi(t):=\mathscr D_\alpha\bigl(q(e^{\,\cdot})\bigr)(\log t),\qquad
   \mathcal H_\alpha^\psi(t):=\mathscr D_\alpha\bigl(r(e^{\,\cdot})\bigr)(\log t),\qquad
   \mathcal H_\alpha^{\vartheta_2}(t):=\mathscr D_\alpha\bigl(q_{1/2,0}(e^{\,\cdot})\bigr)(\log t),
   \]
   respectively. For \(0<\alpha<1\), \(\mathcal H_\alpha^\varphi,\mathcal H_\alpha^\psi\) are exactly \(\mathcal D_\alpha^{H,R}\varphi,\mathcal D_\alpha^{H,R}\psi\) of `smy55x32g/m8`; for \(\alpha<0\), \(\mathcal H_\alpha^\varphi=\mathcal R_{-\alpha}^\varphi\) and \(\mathcal H_\alpha^\psi=\mathcal R_{-\alpha}^\psi\).
2. The composition law
   \[
   \mathscr D_\alpha\bigl(\mathcal H_\beta^{K}(e^{\,\cdot})\bigr)(\log t)
    =\mathcal H_{\alpha+\beta}^{K}(t)
    \qquad(\alpha,\beta\in\mathbb R,\ K\in\{\varphi,\psi,\vartheta_2\},\ t>0)
   \tag{3.11}
   \]
   holds on the renormalized base remainders.
3. In the critical strip \(S:=\{0<\Re s<1\}\), each \(F_\alpha^K\) is holomorphic; its zeros are exactly the nontrivial zeros \(\rho\) of \(\zeta(s)\), with the same multiplicities, for every \(\alpha\in\mathbb R\). In particular (0.5) holds for every \(K\).
4. The boundary values on \(0<x<1\) are (0.6). If \(\alpha\notin\mathbb Z\), the jump across the cut is nonzero:
   \[
   F_\alpha^K(x+i0)-F_\alpha^K(x-i0)
    =-2i\sin(\pi\alpha)\left(\frac x2\right)^\alpha\Psi_K(x)
    \ne0.
   \tag{3.12}
   \]

**Proof.** By Corollary 2.3 and (2.15)–(2.16),
\[
\mathscr M[\mathcal H_\alpha^\varphi](s)
 =\mathscr M[\mathscr D_\alpha q](s)
 =\left(-\frac s2\right)^\alpha\Lambda_\eta(s),
\]
and similarly \(\mathscr M[\mathcal H_\alpha^\psi](s)=(-s/2)^\alpha\Lambda(s)\), while \(\mathcal H_\alpha^{\vartheta_2}\) gives \(2(2^s-1)(-s/2)^\alpha\Lambda(s)\) by (2.19) and (3.8). For \(0<\alpha<1\), (3.7) is exactly the derivative definition of `smy55x32g/m8`. The composition law is Lemma 3.2(3).

For zeros in \(S\): the factor \((-s/2)^\alpha\) is holomorphic and nonvanishing on \(S\) because \(-s/2\) never vanishes in \(\Omega\). The functions \(\Lambda,\Lambda_\eta\) have zeros in \(S\) exactly at the nontrivial zeros of \(\zeta\) with multiplicity: \(\Lambda=\pi^{-s/2}\Gamma(s/2)\zeta(s)\) and \(\Gamma(s/2)\) has no zeros; \(\Lambda_\eta=(1-2^{1-s})\Lambda\), and \(1-2^{1-s}=0\) requires \(\Re s=1\), outside \(S\). For \(F_\alpha^{\vartheta_2}\), the extra factor \(2^s-1\) vanishes only when \(s\in (2\pi i/\log2)\mathbb Z\), where \(\Re s=0\), also outside \(S\). Hence the zero sets coincide with those of \(\Lambda\).

Boundary values: if \(s=x+i0\) with \(x>0\), then \(-s/2=-x/2-i0\) has principal argument \(-\pi\), so \((-s/2)^\alpha=(x/2)^\alpha e^{-i\pi\alpha}\); for \(s=x-i0\) the argument is \(+\pi\), giving \((x/2)^\alpha e^{+i\pi\alpha}\). This yields (0.6) and (3.12). On \(0<x<1\), \(\Lambda(x)\ne0\), \(\Lambda_\eta(x)\ne0\), and \(2^x-1\ne0\), so the jump is nonzero exactly when \(\sin(\pi\alpha)\ne0\). \(\square\)

---

## 4. Deterministic numerical corroboration

The companion script `verify.py` uses only fixed sample points, fixed quadrature splits/tolerances, and mpmath/scipy. It checks:

1. the Poisson/Jacobi transform (1.2) for several rational and nonrational \((a,b)\) and several \(t\);
2. the endpoint classifications (1.3)–(1.6), including flatness of \(q_{a,b}\) at \(0\);
3. the finite-part formula (2.5) by comparing the \(\varepsilon\downarrow0\) limit with the absolutely convergent Weyl integral;
4. the dual-series Mellin formula (2.8) against direct numerical Mellin integrals of \(q_{a,b}\) in \(\Re s<0\), for all four cases \(a\in\mathbb Z\) or not, \(b\in\mathbb Z\) or not;
5. the exact special-kernel identities (2.17) against \(\zeta,\eta,\Lambda\);
6. the arbitrary-order symbol (3.8) at several positive, zero and negative \(\alpha\), including the derivative relation (3.7);
7. the group law identity (3.5) at selected pointwise samples;
8. the monodromy boundary values (0.6) and vanishing at the first nontrivial zero for \(\alpha\) sample values, including the \(\vartheta_2\) branch.

The saved output is `verify_output.txt`, ending in `ALL CHECKS PASSED`. These checks corroborate but are not part of the proofs.

---

## 5. Separation of classical, archived, and new material

**Classical inputs:** Poisson summation, the classical Jacobi theta modular transformation (1.2), the functional equation \(\Lambda(s)=\Lambda(1-s)\), the elementary values \(\zeta(0)=-\frac12,\eta(0)=\frac12\), gamma/beta integrals, and the standard Weyl fractional integral/derivative identities on the line (reproved in Lemma 3.1).

**Archived/prior inputs:** the definitions of \(\varphi,\psi,\eta,\Lambda\), the flat remainders \(q,r\), the finite-cutoff Hadamard Mellin identity and the \(0<\alpha<1\) derivative of `smy55x32g/m8` are used as prior results and are not re-claimed as new here.

**New results in this report:** the complete real-characteristic theta family and its endpoint classification (Lemmas 1.1–1.2), the general finite-part resolvent and dual Mellin series (Theorems 2.1–2.2), the \(\vartheta_2\) branch and exact identities (Corollary 2.3), the arbitrary real-order Weyl group law on the flat remainder class (Lemmas 3.1–3.2), the arbitrary-order Mellin symbols (Theorem 3.3), and the resulting monodromy and zero-set reformulations (Corollary 3.4).

---

## 6. What is not claimed and what remains open

1. **RH remains open.** Corollary 3.4 gives exact zero-set reformulations (0.5); it gives no positivity, sign, zero-free region, or physically new zero location.

2. **Variable order \(\alpha=\alpha(t)\) is not treated.** The new parameter \(\alpha\) is constant real. The present group law covers arbitrary *constant* real order and its composition; genuinely \(t\)-dependent (or \(s\)-dependent) order operators leave the common Mellin-symbol class and are not classified here.

3. **General characteristic zero sets are not zeta zero sets.** For general rational \((a,b)\), the dual series are Dirichlet/Hurwitz combinations whose zeros are unrelated to RH; only \((0,0),(0,1/2),(1/2,0)\) produce the zeta factors used in (0.5). No generalized RH is asserted.

4. **Theta-kernel endpoint finite parts beyond the theta family are not classified.** Lemma 1.2 classifies the full real-characteristic Gaussian theta family; a general function with a more complicated endpoint asymptotic expansion would require additional Hadamard counterterms determined case by case.

5. **No literature-priority claim is made.** The classical theta modular identity and Weyl fractional calculus are standard; the contribution is their exact renormalized finite-part/arbitrary-order synthesis and the exact dual series/\(\vartheta_2\) branch.

---

## 7. Bottom line

For every real characteristic \((a,b)\) and every real order \(\alpha\), the theta kernel \(\vartheta_{a,b}\) has a canonical finite-part Hadamard integral whose Mellin transform is \((-s/2)^{-\alpha}\) times the explicit dual series (2.8), and the renormalized derivative family \(\mathscr D_\alpha\) forms an exact one-parameter group with symbol \((-s/2)^\alpha\). The four classical theta kernels yield the exact zeta/eta symbols
\[
2\Lambda(s),\quad -2\Lambda_\eta(s),\quad 2\Lambda(s),\quad 2(2^s-1)\Lambda(s),
\]
with the new \(\vartheta_2\) branch still zero-equivalent to the nontrivial zeta zeros in \(0<\Re s<1\). This closes the arbitrary-order and general-theta-kernel edges of the renormalized Hadamard calculus without proving or assuming RH.
