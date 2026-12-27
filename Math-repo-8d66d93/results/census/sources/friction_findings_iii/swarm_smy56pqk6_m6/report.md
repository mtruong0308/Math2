# Global existence and uniqueness for the forced fractional oscillator with cubic friction

**Member:** m6 (swarm `smy56pqk6`), direction `d10`.
**Target:** Part V, Open Problem 3 of `results/friction_findings.tex`.

## 0. Scope and relation to archived material

Part V of the friction findings volume studies the forced periodic fractional
oscillator
\[
  m x''+a\,D_T^\alpha x+kx+h(x')=F\cos(\omega t),\qquad
  T=\frac{2\pi}{\omega},\quad h(v)=cv+g(v),
\tag{0.1}
\]
with \(m,a,c,k>0\), \(0\le\alpha\le2\), where \(D_T^\alpha\) is the periodic
Weyl fractional derivative and \(g\) is a nonlinear friction law.

The archived Part V proves:

* **Theorem 2.3:** existence of a \(T\)-periodic \(H_T^2\) solution under
  hypotheses (G), which include the **linear growth** bound
  \[
    |g(v)|\le M_0+M_1|v| .
  \tag{0.2}
  \]
* **Theorem 2.4:** uniqueness when \(g\) is nondecreasing (among other
  cases), assuming solutions exist.
* **Theorem 5.1:** a local analytic perturbation theorem for
  \(g(v)=\varepsilon v^3\) near the linear response \(F\mapsto x_0\).

The “Open problems” list of Part V, item 3, asks explicitly:

> If \(g(v)=\varepsilon v^3\) (monotone and dissipative but not of linear
> growth), does (0.1) have a \(T\)-periodic solution for every \(F\)?

The present report answers this question affirmatively and proves uniqueness
as well.  We do **not** reprove the archived linear-growth existence theorem,
the periodic Fourier calculus, the energy identity, or the archived
linear-operator inverse bounds; these are used as accepted inputs and cited
below.  The new ingredients are: (i) a direct a priori \(H^2\) estimate for
the cubic friction using the energy-controlled \(L^4\) norm of \(x'\) and an
explicit one-dimensional Gagliardo–Nirenberg interpolation lemma; (ii) a
continuation/Galerkin degree argument with a bound uniform in the homotopy
parameter; and (iii) uniqueness for the cubic law without any linear-growth
assumption.  No literature-priority claim is made.

---

## 1. Model and main theorem

Fix \(T>0\), \(\omega=2\pi/T\).  Let \(C_T^\infty\) be the real \(T\)-periodic
smooth functions and \(H_T^s\) (\(s\ge0\)) the periodic Sobolev spaces.  For
\(f\in L^2(0,T)\), write
\[
  f(t)=\sum_{n\in\mathbb Z}\hat f_n e^{in\omega t},\qquad
  \hat f_n=\frac1T\int_0^T f(t)e^{-in\omega t}\,dt,
  \qquad
  \|f\|_{H_T^2}:=\Bigl(T\sum_{n\in\mathbb Z}(1+n^2)^2|\hat f_n|^2\Bigr)^{1/2}.
\tag{1.1}
\]
The periodic Weyl derivative \(D_T^\alpha\) is defined by the multipliers
\((in\omega)^\alpha=|n\omega|^\alpha e^{i\pi\alpha\,\mathrm{sgn}(n)/2}\)
for \(n\ne0\), and \(0\) on the zero mode; see Part V, (1.3).  Put
\[
  L_\alpha x:=m x''+aD_T^\alpha x+c x'+k x,
\tag{1.2}
\]
with Fourier symbols
\[
  \ell_0(\alpha)=k,\qquad
  \ell_n(\alpha)=k-m(n\omega)^2+a(in\omega)^\alpha+i c n\omega
  \quad(n\ne0).
\tag{1.3}
\]
For \(n\ge1\), writing \(r=n\omega\),
\[
  \ell_n(\alpha)=
  \underbrace{k-mr^2+ar^\alpha\cos\frac{\pi\alpha}{2}}_{R_n(\alpha)}
  +i\underbrace{\Bigl(ar^\alpha\sin\frac{\pi\alpha}{2}+cr\Bigr)}_{I_n(\alpha)>0},
  \qquad \ell_{-n}=\overline{\ell_n}.
\tag{1.4}
\]
By the archived Lemma 1.3 of Part V, for every \(0\le\alpha\le2\),
\(\ell_n(\alpha)\ne0\) for all \(n\in\mathbb Z\) and
\[
  |\ell_n(\alpha)|\ge \gamma_\alpha(1+n^2),\qquad
  \gamma_\alpha:=\inf_{n\in\mathbb Z}\frac{|\ell_n(\alpha)|}{1+n^2}>0.
\tag{1.5}
\]
Consequently, with \(C_\alpha:=1/\gamma_\alpha\),
\[
  \|x\|_{H_T^2}\le C_\alpha\|L_\alpha x\|_2,\qquad x\in H_T^2 .
\tag{1.6}
\]
(Here \(\|\cdot\|_2=\|\cdot\|_{L^2(0,T)}\).)

### Theorem 1.1 (cubic friction: global existence and uniqueness)

Let \(m,a,c,k>0\), \(0\le\alpha\le2\), \(\varepsilon>0\), and \(F\in\mathbb R\).
Then the equation
\[
  m x''+aD_T^\alpha x+c x'+kx+\varepsilon (x')^3
  =F\cos(\omega t)
\tag{1.7}
\]
has exactly one real \(T\)-periodic solution \(x_*\in H_T^2\).  It satisfies
\(x_*(t+T/2)=-x_*(t)\) for all \(t\) and has zero mean.

Moreover, with the explicit constants
\[
  R_1:=\frac{|F|\sqrt{T/2}}{c},\qquad
  Q_1:=\frac{F^2T}{2c},
\tag{1.8}
\]
\[
  A_0:=C_\alpha\left(
      |F|\sqrt{\frac T2}+R_1
      +8T^{-1/4}\max\{1,\varepsilon^{1/4}\}\,Q_1^{3/4}
    \right),
\tag{1.9}
\]
\[
  A_1:=8\,C_\alpha\,\omega^{2/3}
       \max\{1,\varepsilon^{1/3}\}\,Q_1^{2/3},
\tag{1.10}
\]
the solution obeys the a priori bound
\[
  \|x_*\|_{H_T^2}\le
  R_*:=\max\bigl\{2A_0,\,(2A_1)^{3/2}\bigr\}.
\tag{1.11}
\]

The proof occupies Sections 3–5.

**Remarks 1.2.**
1. The proof of uniqueness in Section 5 in fact shows: if \(g\) is any
   continuous nondecreasing function with \(g(0)=0\) for which a \(T\)-periodic
   \(H_T^2\) solution exists, then it is unique (the proof only uses
   monotonicity of \(g\) and \(c>0\)).
2. No linear-growth hypothesis is used.  In particular the theorem is not a
   consequence of archived Theorem 2.3, whose homotopy estimate requires
   (0.2), and it is global in \(F,\varepsilon\), unlike Theorem 5.1.

---

## 2. Two elementary tools

We use the periodic Poincaré inequality
\[
  \|f-\bar f\|_2\le \frac1\omega\|f'\|_2,\qquad
  \bar f:=\frac1T\int_0^T f\,dt,
\tag{2.1}
\]
which is classical (and recorded as (1.2) in Part V), and the fractional
pairing identity
\[
  \int_0^T (D_T^\alpha x)(t)\,x'(t)\,dt
  =T\sin\frac{\pi\alpha}{2}\sum_{n\ne0}|n\omega|^{\alpha+1}|\hat x_n|^2\ge0,
\tag{2.2}
\]
valid for smooth periodic real \(x\), \(0\le\alpha\le2\) (Part V, (1.6)).
By Parseval (both sides are continuous on \(H_T^2\), or approximate by
trigonometric polynomials), identity (2.2) extends to every \(x\in H_T^2\)
with \(0\le\alpha\le2\).
We shall also use the fact that the \(L^2\)-orthogonal projection
\(P_N\) onto trigonometric polynomials is a contraction on \(L^2\).

The only interpolation estimate needed is the following explicit
one-dimensional periodic Gagliardo–Nirenberg inequality.

### Lemma 2.1 (explicit periodic \(L^6\) interpolation)

For every real \(u\in H_T^1\),
\[
  \|u\|_6\le
  2^{1/3}\Bigl(
     T^{-1/12}\|u\|_4
     +\|u\|_4^{8/9}\|u'\|_2^{1/9}
  \Bigr).
\tag{2.3}
\]

**Proof.** Let \(M:=\|u\|_\infty\), \(B:=\|u\|_4\), \(D:=\|u'\|_2\).
If \(M=0\) there is nothing to prove.  There are two cases.

*If \(|u(t)|\ge M/2\) for all \(t\)*, then
\(B^4\ge T(M/2)^4\), hence \(M\le 2T^{-1/4}B\).

*Otherwise* there is a point \(y\) with \(|u(y)|\le M/2\).  Choose \(x\) with
\(|u(x)|=M\), and let \(z\) be the first point along the shorter arc from
\(x\) to \(y\) where \(|u(z)|=M/2\); the arc length \(\ell\) satisfies
\(\ell\le T\), and on this arc \(|u|\ge M/2\).  Therefore
\[
  (M/2)^4\ell\le\int_{\text{arc}}|u|^4\le B^4
  \quad\Longrightarrow\quad
  \sqrt\ell\le\frac{4B^2}{M^2}.
\]
Also
\[
  \frac M2=|u(x)-u(z)|\le\int_{\text{arc}}|u'|
  \le\sqrt\ell\,\|u'\|_2
  \le\frac{4B^2}{M^2}D,
\]
so \(M^3\le 8B^2D\), i.e. \(M\le 2B^{2/3}D^{1/3}\).  In both cases,
\[
  M\le 2T^{-1/4}B+2B^{2/3}D^{1/3}.
\]
Since
\[
  \|u\|_6^6=\int_0^T|u|^6\,dt\le M^2\int_0^T|u|^4\,dt=M^2B^4,
\]
we get \(\|u\|_6\le M^{1/3}B^{2/3}\).  Inserting the bound for \(M\) and
using \((a+b)^{1/3}\le a^{1/3}+b^{1/3}\) gives
\[
  \|u\|_6\le
  B^{2/3}\bigl(2T^{-1/4}B\bigr)^{1/3}
  +B^{2/3}\bigl(2B^{2/3}D^{1/3}\bigr)^{1/3}
  =2^{1/3}T^{-1/12}B+2^{1/3}B^{8/9}D^{1/9}.
\]
This is (2.3). \(\square\)

---

## 3. A priori \(H^2\) bounds for the cubic homotopy

Fix \(N\ge1\) and let
\[
  V_N=\operatorname{span}_{\mathbb R}
  \{1,\cos(n\omega t),\sin(n\omega t):1\le n\le N\}
  \subset H_T^2 .
\]
For \(\theta\in[0,1]\), put
\[
  g_\theta(v):=\theta\varepsilon v^3+(1-\theta)v,
  \qquad v\in\mathbb R,
\tag{3.1}
\]
and consider the projected equation
\[
  P_N\bigl(L_\alpha x+g_\theta(x')-F\cos(\omega t)\bigr)=0,
  \qquad x\in V_N .
\tag{3.2}
\]
We prove that every solution \(x\in V_N\) of (3.2) satisfies
\(\|x\|_{H_T^2}\le R_*\), with \(R_*\) from (1.11), uniformly in
\(\theta\in[0,1]\) and \(N\).

Let \(x\in V_N\) solve (3.2) and test (3.2) against \(x'\in V_N\).  Since
\(x\) is a trigonometric polynomial, integration by parts gives
\(\int_0^T m x''x'=0\) and \(\int_0^T kxx'=0\); (2.2) gives the
nonnegative fractional term.  Hence
\[
  \int_0^T (D_T^\alpha x)x'\,dt
  +c\|x'\|_2^2
  +\theta\varepsilon\|x'\|_4^4
  +(1-\theta)\|x'\|_2^2
  =F\int_0^T\cos(\omega t)\,x'(t)\,dt .
\tag{3.3}
\]
Integrating by parts, using \(x(T)=x(0)\) and the zero mean of
\(\sin(\omega t)\), together with (2.1), gives
\[
  \Bigl|F\int_0^T\cos(\omega t)x'\,dt\Bigr|
  =\Bigl|F\omega\int_0^T\sin(\omega t)(x-\bar x)\,dt\Bigr|
  \le |F|\omega\sqrt{\frac T2}\,\|x-\bar x\|_2
  \le |F|\sqrt{\frac T2}\,\|x'\|_2.
\tag{3.4}
\]
All terms on the left of (3.3) are nonnegative, so
\[
  c\|x'\|_2^2\le |F|\sqrt{\frac T2}\,\|x'\|_2,
\]
which yields
\[
  \|x'\|_2\le R_1:=\frac{|F|\sqrt{T/2}}{c}.
\tag{3.5}
\]
Consequently, from (3.3),
\[
  \theta\varepsilon\|x'\|_4^4
  \le |F|\sqrt{\frac T2}\,R_1
  =:Q_1=\frac{F^2T}{2c}.
\tag{3.6}
\]
Now (3.2) is an equality in \(V_N\):
\[
  L_\alpha x=P_N\bigl(F\cos(\omega t)-g_\theta(x')\bigr).
\]
Because \(P_N\) is an \(L^2\) contraction,
\[
  \|L_\alpha x\|_2
  \le \|F\cos(\omega\cdot)\|_2+\|g_\theta(x')\|_2
  \le |F|\sqrt{\frac T2}
     +\theta\varepsilon\|x'\|_6^3+(1-\theta)\|x'\|_2.
\tag{3.7}
\]
Let \(Y:=\|x\|_{H_T^2}\).  From the definition (1.1),
\[
  \|x''\|_2^2=T\omega^4\sum_{n\in\mathbb Z}n^4|\hat x_n|^2
  \le \omega^4T\sum_{n\in\mathbb Z}(1+n^2)^2|\hat x_n|^2
  =\omega^4Y^2,
\]
so \(\|x''\|_2\le\omega^2 Y\).  We consider first \(\theta>0\).  Put
\(B:=\|x'\|_4\), \(D:=\|x''\|_2\le\omega^2Y\).  Lemma 2.1 applied to
\(u=x'\), followed by \((a+b)^3\le4(a^3+b^3)\), gives
\[
\begin{aligned}
  \theta\varepsilon\|x'\|_6^3
  &\le 2\theta\varepsilon
     \Bigl(T^{-1/12}B+B^{8/9}D^{1/9}\Bigr)^3  \\
  &\le 8\theta\varepsilon
     \Bigl(T^{-1/4}B^3+B^{8/3}D^{1/3}\Bigr) \\
  &\le 8\theta\varepsilon
     \Bigl(T^{-1/4}B^3+B^{8/3}\omega^{2/3}Y^{1/3}\Bigr).
\end{aligned}
\tag{3.8}
\]
From (3.6), \(\theta\varepsilon B^4\le Q_1\).  Hence, by the elementary
bounds \((a b)^{3/4}\le a^{3/4}b^{3/4}\),
\[
  \theta\varepsilon B^3
  =(\theta\varepsilon)^{1/4}(\theta\varepsilon B^4)^{3/4}
  \le(\theta\varepsilon)^{1/4}Q_1^{3/4},
\tag{3.9}
\]
and
\[
  \theta\varepsilon B^{8/3}
  =(\theta\varepsilon)^{1/3}(\theta\varepsilon B^4)^{2/3}
  \le(\theta\varepsilon)^{1/3}Q_1^{2/3}.
\tag{3.10}
\]
Since \(0\le\theta\le1\), we have
\((\theta\varepsilon)^{1/4}\le\max\{1,\varepsilon^{1/4}\}\) and
\((\theta\varepsilon)^{1/3}\le\max\{1,\varepsilon^{1/3}\}\).  Combining
(3.8)–(3.10), (3.7), (3.6) and (1.6) yields
\[
  Y\le A_0+A_1Y^{1/3},
\tag{3.11}
\]
with \(A_0,A_1\) exactly as in (1.9)–(1.10).  For \(\theta=0\), (3.7)
reduces directly to \(Y\le C_\alpha(|F|\sqrt{T/2}+R_1)\le A_0\), so (3.11)
also holds (with the same \(A_0,A_1\)).

To solve (3.11), set \(y:=Y^{1/3}\ge0\).  Then \(y^3\le A_0+A_1y\), i.e.
\(y^3-A_1y-A_0\le0\).  If
\(y>\max\{(2A_0)^{1/3},(2A_1)^{1/2}\}\), then \(y^3>2A_0\) and
\(A_1y<y^3/2\), so \(y^3\le A_0+A_1y<A_0+y^3/2\), giving \(y^3<2A_0\),
a contradiction.  Therefore
\[
  Y\le\max\{2A_0,\,(2A_1)^{3/2}\}=R_*,
\tag{3.12}
\]
which proves the claimed uniform bound.

---

## 4. Existence via Galerkin and Brouwer degree

On the finite-dimensional space \(V_N\) (dimension \(2N+1\)), define
\[
  \Phi_\theta:V_N\to V_N,\qquad
  \Phi_\theta(x)=P_N\bigl(L_\alpha x+g_\theta(x')-F\cos(\omega\cdot)\bigr),
  \qquad \theta\in[0,1].
\]
The map \((x,\theta)\mapsto\Phi_\theta(x)\) is continuous (indeed polynomial
on \(V_N\)).  By Section 3, every zero of \(\Phi_\theta\) in \(V_N\) lies in
the ball \(B_R:=\{x\in V_N:\|x\|_{H_T^2}\le R\}\), where we may choose any
\(R>\max\{1,R_*\}\).  Hence \(\Phi_\theta\) does not vanish on \(\partial B_R\)
for any \(\theta\in[0,1]\), and the Brouwer degree \(\deg(\Phi_\theta,B_R,0)\)
is independent of \(\theta\).

At \(\theta=0\), \(g_0(v)=v\), and
\[
  \Phi_0(x)=P_N\bigl((L_\alpha+D_T^1)x-F\cos(\omega\cdot)\bigr).
\tag{4.1}
\]
On the Fourier mode \(n\ne0\), the symbol of \(L_\alpha+D_T^1\) is
\(\ell_n(\alpha)+in\omega\).  For \(n\ge1\), its imaginary part equals
\[
  I_n(\alpha)+n\omega
  =ar^\alpha\sin\frac{\pi\alpha}{2}+cr+n\omega>0,
\]
and for \(n\le-1\) it is negative; on the zero mode the symbol is \(k>0\).
Thus \(L_\alpha+D_T^1\) is invertible on \(V_N\), so \(\Phi_0\) is a linear
isomorphism \(V_N\to V_N\).  Hence
\(\deg(\Phi_0,B_R,0)=\operatorname{sign}\det\Phi_0=\pm1\ne0\), and therefore
\[
  \deg(\Phi_1,B_R,0)\ne0.
\]
Consequently, for each \(N\ge1\) there exists \(x_N\in V_N\) with
\(\|x_N\|_{H_T^2}\le R\) and
\[
  L_\alpha x_N=P_N\bigl(F\cos(\omega\cdot)-\varepsilon(x_N')^3\bigr).
\tag{4.2}
\]

Since \((x_N)\) is bounded in \(H_T^2\) (with bound independent of \(N\)),
the compact embedding \(H_T^2\hookrightarrow C_T^1\) (in one dimension,
\(H_T^2\subset C^{1,1/2}\)) yields a subsequence, still denoted \(x_N\), and
an \(x\in H_T^2\) such that
\[
  x_N\to x\quad\text{in }C_T^1,
  \qquad x_N\rightharpoonup x\quad\text{weakly in }H_T^2.
\]
In particular \(x_N'\to x'\) uniformly, hence
\(\varepsilon(x_N')^3\to\varepsilon(x')^3\) in \(L^2\) (uniformly).
Passing to the limit in (4.2): \(P_N\to I\) strongly on \(L^2\),
\(L_\alpha x_N\rightharpoonup L_\alpha x\) in \(L^2\) because
\(L_\alpha:H_T^2\to L^2\) is continuous, and the right-hand side converges
strongly.  Thus
\[
  L_\alpha x=F\cos(\omega t)-\varepsilon(x')^3
\]
in \(L^2\), i.e. \(x\in H_T^2\) is a \(T\)-periodic solution of (1.7).  This
proves existence.  The bound (1.11) follows from the uniform bound (3.12)
(applied with \(\theta=1\)) and the weak lower semicontinuity of the
\(H_T^2\) norm (or simply \(x_N\to x\) in \(C^1\) and weak H²).

---

## 5. Uniqueness, antiperiodicity, and zero mean

Let \(x,y\in H_T^2\) be two \(T\)-periodic solutions of (1.7), and put
\(w:=x-y\).  Then
\[
  m w''+aD_T^\alpha w+c w'+kw+\varepsilon\bigl((x')^3-(y')^3\bigr)=0
\tag{5.1}
\]
in \(L^2\).  Multiply by \(w'=x'-y'\in H_T^1\subset C_T\) and integrate
over \((0,T)\).  The inertia and stiffness terms vanish by periodicity, and
(2.2) gives
\[
  aT\sin\frac{\pi\alpha}{2}\sum_{n\ne0}|n\omega|^{\alpha+1}|\hat w_n|^2
  +c\|w'\|_2^2
  +\varepsilon\int_0^T\bigl((x')^3-(y')^3\bigr)(x'-y')\,dt=0.
\tag{5.2}
\]
All three terms are nonnegative: the first because \(\sin(\pi\alpha/2)\ge0\)
for \(0\le\alpha\le2\), the second because \(c>0\), and the third because
\[
  (x')^3-(y')^3=(x'-y')\bigl((x')^2+x'y'+(y')^2\bigr),
\]
with \((x')^2+x'y'+(y')^2=(x'+y'/2)^2+\frac34(y')^2\ge0\).  Hence every
term in (5.2) must vanish.  In particular \(c\|w'\|_2^2=0\), so \(w'=0\)
a.e.; hence \(w\) is a constant.  Substituting \(w=\mathrm{const}\) into
(5.1) gives \(kw=0\), so \(w=0\), i.e. \(x=y\).  Thus the periodic solution
is unique.

Finally, if \(x\) is the unique solution of (1.7), define
\[
  \tilde x(t):=-x(t+T/2).
\]
Since \(D_T^\alpha\) commutes with translations (Part V Lemma 1.1) and
\(F\cos(\omega(t+T/2))=-F\cos(\omega t)\), while \((x')^3\) is odd, one
checks from (1.7) that \(\tilde x\) is also a \(T\)-periodic solution.
Uniqueness yields \(\tilde x=x\), i.e. \(x(t+T/2)=-x(t)\).  Integrating over
one period gives
\[
  \int_0^T x(t)\,dt
  =\int_0^{T/2}x(t)\,dt+\int_{T/2}^T x(t)\,dt
  =\int_0^{T/2}\bigl(x(t)+x(t+T/2)\bigr)\,dt=0.
\]
This completes the proof of Theorem 1.1. \(\square\)

---

## 6. What is and is not claimed

**Proved here.**

1. For every \(m,a,c,k>0\), \(0\le\alpha\le2\), \(\varepsilon>0\) and
   \(F\in\mathbb R\), the cubic-friction forced fractional oscillator
   (1.7) has exactly one \(T\)-periodic \(H_T^2\) solution.
2. The solution is \(T/2\)-antiperiodic and has zero mean.
3. The explicit a priori bound (1.8)–(1.11) holds uniformly for fixed data.
4. Conditional uniqueness for any continuous nondecreasing friction \(g\)
   (with \(c>0\)) once a periodic \(H_T^2\) solution exists (Remark 1.2).

**Not claimed.**

* No statement is made for \(\varepsilon<0\) or for superlinear
  nonmonotone friction; the monotonicity/positivity of the cubic term is
  used both in the energy bounds and in uniqueness.
* Growth faster than cubic is not treated; our interpolation/energy
  argument is specific to \(p=3\).
* No quantitative continuous dependence of the solution on
  \((F,\varepsilon)\) is asserted (the a priori bounds are explicit, but no
  stability estimate is proved here).
* No regularity beyond \(H_T^2\) is claimed (though the equation and
  \(x'\in C_T\) give more if desired).
* Nothing is asserted about the Caputo initial-value transient (that is a
  different open problem) or about nonperiodic Weyl solutions.
* No literature-priority claim is made.

---

## 7. Verification

The deterministic script `verify.py` (Python 3 with `numpy`, `sympy`,
`mpmath`, `scipy`) performs the following checks; its saved output is
`verify_output.txt` and ends with `ALL CHECKS PASSED`.

1. **Symbol ellipticity and degree at \(\theta=0\):** exact numerical
   evaluation of \(\ell_n(\alpha)\) for several parameter sets and orders
   \(\alpha\in\{0,0.25,0.5,1,1.5,1.9,2\}\), positivity of
   \(\gamma_\alpha=\inf_{|n|\le N}|\ell_n|/(1+n^2)\), and
   \(\operatorname{Im}(\ell_n+n i\omega)>0\) for \(n\ge1\).
2. **Interpolation lemma (2.3):** numerical verification on deterministic
   trigonometric polynomials for several periods \(T\), including
   near-constant and oscillatory cases.
3. **Galerkin solutions:** spectral Newton solution of (1.7) for several
   \((\alpha,\varepsilon,F,m,a,c,k,T)\); check of residual, antiperiodicity,
   zero mean, energy identity, the explicit bound \(\|x\|_{H_T^2}\le R_*\),
   and convergence from two different initial guesses (numerical evidence
   for uniqueness).
4. **Algebraic identities:** symbolic checks of the cubic monotonicity
   factorization and of the energy/GN constants' algebra.
5. **Archived sharpness:** verification that \(g(v)=\varepsilon v^3\) does not
   satisfy linear growth (so archived Theorem 2.3 does not apply), while the
   local perturbation Theorem 5.1 is not a global statement.

---

## 8. Sources

See `sources.md` for the separation between classical ingredients, archived
Part V inputs, and the results proved in this report.
