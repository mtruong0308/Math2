# Single-element divergence of the archimedean integral at the logarithmic endpoint of the Riemann--Weil explicit formula

## Abstract

Let
\[
  \ell(t):=\log(e+|t|),\qquad
  W_\alpha(t):=(1+t^2)^{1/4}\ell(t)^{\alpha/2},
\]
and let \(X_\alpha\) be the logarithmic Hilbert space of the accepted report `smy55x32g/m2`,
\[
  \|g\|_{X_\alpha}^{\,2}
  :=\frac1{2\pi}\int_{\mathbb R}(1+t^2)^{1/2}\ell(t)^\alpha
     |\widehat g(t)|^2\,dt
  =\frac1{2\pi}\int_{\mathbb R}W_\alpha(t)^2|\widehat g(t)|^2\,dt .
\]
For the separated Riemann--Weil explicit formula put
\[
  \phi(t):=\operatorname{Re}\psi\!\left(\frac14+\frac{it}{2}\right),
  \qquad
  A(g):=\frac1{2\pi}\int_{\mathbb R}\widehat g(t)\phi(t)\,dt .
\]
Prior accepted work proved that \(A\) is bounded on all of \(X_\alpha\) exactly for \(\alpha>3\) and that point evaluations are bounded on all of \(X_\alpha\) exactly for \(\alpha>1\); at the critical orders it produced sequences of compactly supported smooth packets with bounded norm and divergent values, and (in `smy578f5e/m5`, Corollary 4.3) one compactly supported element of \(X_3\) whose *dyadic packet* archimedean sums diverge.  That report explicitly did not assert a meaning for the improper real-axis integral \(\int\widehat g(t)\phi(t)\,dt\) of a single element.

This note closes that gap for the full spaces \(X_\alpha\), and in fact already on the compactly supported class at \(\alpha=3\).

* **Theorem A (compactly supported single element at \(\alpha=3\)).**  There is a real even, continuous, compactly supported \(g\in X_3\subset X_\alpha\) for all \(\alpha\le3\) such that \(\widehat g\ge0\) on \(\mathbb R\) and
  \[
    \int_{\mathbb R}\widehat g(t)\phi(t)\,dt=+\infty
  \]
  as an honest Lebesgue integral.  This supplies, for a compactly supported element, precisely the meaning for the improper real-axis integral that `smy578f5e/m5`, Remark 4.4 and Limitation 5, left unasserted.
* **Theorem B (explicit Fourier-side single elements for every \(\alpha\le3\)).**  For every real \(\alpha\le3\) there is an explicit real, even \(g_\alpha\in X_\alpha\) (not compactly supported) such that
  \[
    \int_{\mathbb R}\widehat g_\alpha(t)\phi(t)\,dt=+\infty .
  \]
  Explicit lower bounds for the symmetric partial integrals and explicit finite bounds for \(\|g_\alpha\|_{X_\alpha}\) are given in (3.4)--(3.9) below.  Combined with the prior \(\alpha>3\) bound, this shows that the threshold for "every \(g\in X_\alpha\) has a well-defined finite archimedean integral" is exactly \(\alpha>3\), witnessed by a single explicit element at every \(\alpha\le3\).
* **Theorem C (single-element point-evaluation threshold).**  For every real \(\alpha\le 1\) there is an explicit real, even \(h_\alpha\in X_\alpha\) such that \(\widehat h_\alpha\ge0\), \(\widehat h_\alpha\notin L^1(\mathbb R)\), and the symmetric Fourier inversion integral at the origin diverges:
  \[
    \lim_{R\to\infty}\frac1{2\pi}\int_{-R}^{R}\widehat h_\alpha(t)\,dt=+\infty .
  \]
  In particular this gives (already at the boundary \(\alpha=1\)) a single element of \(X_\alpha\) with divergent canonical point value at \(0\), in every space \(X_\alpha\) with \(\alpha\le1\).

The Riemann Hypothesis is neither used nor claimed.  The classical explicit formula is used only for smooth compactly supported tests in the archived inputs; the new statements concern the separated archimedean and point-evaluation functionals on the Hilbert spaces \(X_\alpha\).  No literature-priority claim is made.

---

## 1. Definitions and archived inputs

We use the Fourier convention
\[
  \widehat g(t)=\int_{\mathbb R}g(x)e^{-ixt}\,dx,\qquad
  g(x)=\frac1{2\pi}\int_{\mathbb R}\widehat g(t)e^{ixt}\,dt
\]
(the second integral in the \(L^2\) sense when \(g\in L^2\)).  Put
\[
  \ell(t):=\log(e+|t|)\ge1,\qquad
  W_\alpha(t):=(1+t^2)^{1/4}\ell(t)^{\alpha/2},\qquad
  \psi_\alpha(t):=\frac{\phi(t)}{W_\alpha(t)}.
\]
For \(\alpha\in\mathbb R\),
\[
  X_\alpha:=\{g\in L^2(\mathbb R): W_\alpha\widehat g\in L^2(\mathbb R)\},
  \qquad
  \|g\|_{X_\alpha}^{\,2}:=\frac1{2\pi}\int_{\mathbb R}W_\alpha(t)^2|\widehat g(t)|^2\,dt .
\]
The weight \(W_\alpha\) is continuous, positive, bounded below on \(\mathbb R\) and tends to \(+\infty\) at infinity (since \((1+t^2)^{1/4}\asymp |t|^{1/2}\) and \(\ell(t)^{\alpha/2}=O((\log|t|)^{|\alpha|/2})\) or its reciprocal).  Hence \(X_\alpha\subset L^2(\mathbb R)\) is a Hilbert space with the stated norm, and \(X_3\subset X_\alpha\) for every \(\alpha\le3\) because \(\ell\ge1\).

We quote only the following accepted inputs, without reproving them.

* **(I1) Digamma bound (`smy55x32g/m2`, Lemma 2.1).**  For every real \(t\) with \(|t|\ge8\),
  \[
    \frac12\,\ell(t)\le \phi(t)\le 2\,\ell(t).
    \tag{1.1}
  \]
  In particular \(\phi(t)>0\) on \(|t|\ge8\).
* **(I2) Point-evaluation bound (`smy55x32g/m2`, Lemma 2.2).**  For every \(\alpha>1\) and every \(x_0\in\mathbb R\),
  \[
    |g(x_0)|\le C_{\mathrm{pt}}(\alpha)\,\|g\|_{X_\alpha},
    \qquad
    C_{\mathrm{pt}}(\alpha)^2
      :=\frac1{2\pi}\int_{\mathbb R}(1+t^2)^{-1/2}\ell(t)^{-\alpha}\,dt<\infty ,
    \tag{1.2}
  \]
  and every \(g\in X_\alpha\) has a bounded continuous representative
  \(g(x)=(2\pi)^{-1}\int_{\mathbb R}\widehat g(t)e^{ixt}\,dt\).
* **(I3) Archimedean bound (`smy55x32g/m2`, Lemma 2.3).**  For every \(\alpha>3\),
  \[
    |A(g)|\le C_{\mathrm{arch}}(\alpha)\,\|g\|_{X_\alpha},
    \qquad
    C_{\mathrm{arch}}(\alpha)^2
      :=\frac1{2\pi}\int_{\mathbb R}(1+t^2)^{-1/2}\ell(t)^{-\alpha}\phi(t)^2\,dt<\infty .
    \tag{1.3}
  \]
  Thus for \(\alpha>3\) the integral defining \(A(g)\) converges absolutely for every \(g\in X_\alpha\).
* **(I4) Dyadic packet membership (`smy578f5e/m5`, Lemma 3.1 with \(\alpha=3,q=2\), and Corollary 4.3).**  Let \(L>0\) and let \(\psi\in C_c^\infty((-L/2,L/2))\) be real and even with \(\psi(0)=1\). Put
  \[
    e_j(x):=\psi(2^jx)\cos(2^jx)\quad(j\ge1),\qquad
    c_j:=\frac{1}{j^2\log(e+j)}\quad(j\ge J_0),
  \]
  for a sufficiently large integer \(J_0\) (depending on \(\psi\) and \(L\)). Then the series
  \[
    g:=\sum_{j=J_0}^{\infty}c_j e_j
  \]
  converges uniformly on \(\mathbb R\) to a real even continuous function supported in \([-L,L]\), and \(g\in X_3=X_{3,2}\); equivalently, the partial sums \(g_N=\sum_{j=J_0}^N c_j e_j\) are uniformly bounded in \(X_3\).  This is quoted from the accepted report; it is not reproved here.

No other archived or external analytic estimate will be needed.  All inequalities in Sections 2--5 are proved directly from (1.1), (I4) and elementary calculus.

---

## 2. Elementary weight estimates

**Lemma 2.1.**  Let \(M(t):=\log(1+\ell(t))\).  For \(|t|\ge8\) and every real \(\alpha\),
\[
  2^{-1/4}|t|^{-1/2}\le (1+t^2)^{-1/4}\le |t|^{-1/2},
  \qquad
  2^{-1/2}|t|^{-1}\le (1+t^2)^{-1/2}\le |t|^{-1},
  \tag{2.1}
\]
\[
  W_\alpha(t)\le 2^{1/4}|t|^{1/2}\ell(t)^{\alpha/2},
  \qquad
  \psi_\alpha(t)=\frac{\phi(t)}{W_\alpha(t)}
     \ge 2^{-5/4}|t|^{-1/2}\ell(t)^{1-\alpha/2},
  \tag{2.2}
\]
and
\[
  M(t)\ge \log\ell(t)>0,\qquad
  \ell(8)=\log(e+8)>2,\qquad \log\ell(8)>\log2>0.
  \tag{2.3}
\]
Moreover, writing \(u=\ell(t)\),
\[
  \frac{dt}{t}=\left(1+\frac{e}{t}\right)du,
  \qquad
  1\le 1+\frac{e}{t}\le 1+\frac{e}{8}<2\qquad(t\ge8).
  \tag{2.4}
\]

**Proof.**  For \(t\ge8\) we have \(t^2\le1+t^2\le2t^2\), which gives (2.1).  The upper bound for \(W_\alpha\) follows from \((1+t^2)^{1/4}\le(2t^2)^{1/4}\), and the lower bound for \(\psi_\alpha\) then follows from (1.1).  Since \(\ell(t)\ge1\), \(\log(1+\ell(t))\ge\log\ell(t)\), which is positive for \(t\ge8\) because \(\ell(t)\ge\ell(8)>2\).  Formula (2.4) is the derivative of \(u=\ell(t)=\log(e+t)\).  \(\square\)

---

## 3. Single elements with divergent archimedean integral

### 3.0 A compactly supported element of \(X_3\) with honest divergent integral

**Theorem A.**  Fix \(L>0\), choose a nonzero real even \(u\in C_c^\infty((-L/4,L/4))\) with \(u\ge0\), and put
\[
  \psi:=\frac{u*u}{\|u\|_2^2},
  \qquad
  \Phi(s):=\frac12\bigl(\widehat\psi(s-1)+\widehat\psi(s+1)\bigr).
  \tag{3.0}
\]
Let \(J_0\), \(e_j=\psi(2^jx)\cos(2^jx)\), \(c_j=1/(j^2\log(e+j))\) and
\(g=\sum_{j=J_0}^{\infty}c_j e_j\) be as in prior input (I4) for this \(\psi\).  Then:

1. \(g\) is real even, continuous, supported in \([-L,L]\), and \(g\in X_3\subset X_\alpha\) for every \(\alpha\le3\).
2. \(\Phi(s)\ge0\) for all \(s\in\mathbb R\), and
   \[
     \widehat g(t)=\sum_{j=J_0}^{\infty}c_j\,2^{-j}\Phi(t/2^j)\ge0
     \qquad(t\in\mathbb R).
     \tag{3.0a}
   \]
3. \(I_\Phi:=\int_1^2\Phi(s)\,ds>0\).
4. For every integer \(J\ge J_0\) with \(2^J\ge8\),
   \[
     \int_{2^J}^{2^{J+1}}\widehat g(t)\phi(t)\,dt
     \ge \frac{\log2}{2}\,I_\Phi\,\frac{1}{J\log(e+J)}.
     \tag{3.0b}
   \]
Consequently
\[
   \int_{\mathbb R}\widehat g(t)\phi(t)\,dt=+\infty
   \tag{3.0c}
\]
as an extended Lebesgue integral.  In particular, for this compactly supported element \(g\in X_3\) the improper real-axis integral left unasserted in `smy578f5e/m5`, Remark 4.4 and Limitation 5, exists and equals \(+\infty\).

**Proof.**  Since \(u\) is real even, so is \(\psi\), and
\[
  \psi(0)=\frac1{\|u\|_2^2}\int_{\mathbb R}u(y)u(-y)\,dy
  =\frac{\|u\|_2^2}{\|u\|_2^2}=1.
\]
Thus (I4) applies and gives item 1 (because \(X_3\subset X_\alpha\) for \(\alpha\le3\)).
Also \(\widehat\psi=(\widehat u)^2/\|u\|_2^2\ge0\) because \(\widehat u\) is real for real even \(u\).  Hence \(\Phi\ge0\).

For each \(j\), a change of variables \(y=2^jx\) and \(\cos y=(e^{iy}+e^{-iy})/2\) gives
\[
  \widehat e_j(t)=2^{-j}\Phi(t/2^j).
\]
Because the uniformly convergent series \(g=\sum c_j e_j\) is supported in the fixed interval \([-L,L]\), its partial sums converge to \(g\) in \(L^1(\mathbb R)\), hence their Fourier transforms converge uniformly to \(\widehat g\); on the other hand the scalar series \(\sum_j c_j2^{-j}\Phi(t/2^j)\) converges absolutely for every \(t\) (since \(c_j2^{-j}\) is summable and \(\Phi\) is bounded).  This proves (3.0a); its right side is nonnegative because \(c_j>0\) and \(\Phi\ge0\).

Next, \(\widehat\psi(0)=(\int u)^2/\|u\|_2^2>0\) (as \(u\ge0\) is nonzero), so by continuity \(\widehat\psi(s-1)>0\) for \(s\) in some interval \((1-\varepsilon,1+\varepsilon)\cap(1,2)\); hence \(\Phi(s)\ge\frac12\widehat\psi(s-1)>0\) there and \(I_\Phi>0\).

For (3.0b), let \(J\ge J_0\) and \(2^J\ge8\).  For \(t\in[2^J,2^{J+1}]\), (3.0a) and \(\Phi\ge0\) give
\[
  \widehat g(t)\ge c_J\,2^{-J}\Phi(t/2^J).
\]
By (1.1) and \(t\ge2^J\ge8\),
\[
  \phi(t)\ge\frac12\ell(t)=\frac12\log(e+t)\ge\frac12\log t
  \ge \frac{J\log2}{2}.
\]
Therefore, with \(s=t/2^J\in[1,2]\),
\[
  \begin{aligned}
  \int_{2^J}^{2^{J+1}}\widehat g(t)\phi(t)\,dt
  &\ge c_J2^{-J}\frac{J\log2}{2}
       \int_{2^J}^{2^{J+1}}\Phi(t/2^J)\,dt\\
  &=c_J\frac{J\log2}{2}\,2^{-J}\,2^J\int_1^2\Phi(s)\,ds
   =\frac{\log2}{2}I_\Phi\,\frac{1}{J\log(e+J)},
  \end{aligned}
\]
which is (3.0b).  For \(t\ge8\) the integrand \(\widehat g(t)\phi(t)\) is nonnegative, and it is continuous and bounded on \([-8,8]\) (since \(g\in L^1\cap L^2\)); the monotone convergence theorem and the divergence
\[
  \sum_{J\ge J_0}\frac{1}{J\log(e+J)}=+\infty
\]
give (3.0c).  \(\square\)

---

### 3.1 A Fourier-side construction in every \(X_\alpha\), \(\alpha\le3\)

For \(\alpha<3\) define
\[
  \gamma_\alpha:=\frac{5-\alpha}{4},\qquad
  F_\alpha(t):=\mathbf 1_{\{|t|\ge8\}}\,(1+t^2)^{-1/4}\ell(t)^{-\gamma_\alpha},
  \tag{3.1}
\]
and at \(\alpha=3\) define
\[
  F_3(t):=\mathbf 1_{\{|t|\ge8\}}\,(1+t^2)^{-1/4}\ell(t)^{-1/2}M(t)^{-3/4}.
  \tag{3.2}
\]
In both cases put
\[
  \widehat g_\alpha(t):=\frac{F_\alpha(t)}{W_\alpha(t)},
  \tag{3.3}
\]
and let \(g_\alpha\in L^2(\mathbb R)\) be its inverse Fourier transform in the \(L^2\) sense.  Since \(F_\alpha\) and \(W_\alpha\) are real, even, and \(W_\alpha\) is positive and bounded below on \(\mathbb R\), \(\widehat g_\alpha\in L^2(\mathbb R)\); since \(\widehat g_\alpha\) is real and even, \(g_\alpha\) is real and even (almost everywhere).

### 3.2 Membership and explicit norm bounds

For \(\alpha<3\), \(2\gamma_\alpha=(5-\alpha)/2>1\).  Using (2.1) and \(\ell(t)=\log(e+t)\ge\log t\) for \(t\ge8\),
\[
  \int_{\mathbb R}|F_\alpha(t)|^2\,dt
  =2\int_8^\infty (1+t^2)^{-1/2}\ell(t)^{-2\gamma_\alpha}\,dt
  \le 2\int_8^\infty\frac{dt}{t(\log t)^{2\gamma_\alpha}}
  =\frac{2(\log8)^{1-2\gamma_\alpha}}{2\gamma_\alpha-1}.
\]
Hence, because \(W_\alpha\widehat g_\alpha=F_\alpha\),
\[
  \|g_\alpha\|_{X_\alpha}^{\,2}
  \le \frac1\pi\,\frac{(\log8)^{1-2\gamma_\alpha}}{2\gamma_\alpha-1}
  \qquad(\alpha<3).
  \tag{3.4}
\]

At \(\alpha=3\), using (2.1), (2.3) and (2.4),
\[
  \begin{aligned}
  \int_{\mathbb R}|F_3(t)|^2\,dt
  &=2\int_8^\infty (1+t^2)^{-1/2}\ell(t)^{-1}M(t)^{-3/2}\,dt\\
  &\le 2\int_8^\infty \frac{dt}{t\,\ell(t)\,M(t)^{3/2}}
   \le 4\int_{\ell(8)}^\infty \frac{du}{u(\log u)^{3/2}}
   =\frac{8}{\sqrt{\log\ell(8)}}\, .
  \end{aligned}
\]
Therefore
\[
  \|g_3\|_{X_3}^{\,2}\le \frac{4}{\pi\sqrt{\log\ell(8)}}.
  \tag{3.5}
\]
Both (3.4) and (3.5) are explicit finite constants, so \(g_\alpha\in X_\alpha\).

### 3.3 Divergence of the archimedean integral

For \(R>8\) write the symmetric partial integral
\[
  A_R(g):=\frac1{2\pi}\int_{-R}^{R}\widehat g(t)\phi(t)\,dt .
\]
Because \(F_\alpha\) is supported in \(\{|t|\ge8\}\) and is even,
\[
  A_R(g_\alpha)
  =\frac1\pi\int_8^R F_\alpha(t)\psi_\alpha(t)\,dt
  \qquad(R>8).
  \tag{3.6}
\]

Let first \(\alpha<3\).  Put
\[
  p:=\frac{1+\alpha}{4}<1.
\]
For \(t\ge8\), Lemma 2.1 gives
\[
  F_\alpha(t)\psi_\alpha(t)
  \ge 2^{-1/4}t^{-1/2}\ell(t)^{-\gamma_\alpha}\,
     2^{-5/4}t^{-1/2}\ell(t)^{1-\alpha/2}
  =2^{-3/2}t^{-1}\ell(t)^{1-\alpha/2-\gamma_\alpha}
  =2^{-3/2}t^{-1}\ell(t)^{-p}.
\]
The exponent identity is \(1-\alpha/2-\gamma_\alpha=-(1+\alpha)/4=-p\).  Hence, using \(\ell(t)\le\ell(R)\) for \(8\le t\le R\),
\[
  \begin{aligned}
  A_R(g_\alpha)
  &\ge \frac{2^{-3/2}}{\pi}\int_8^R\frac{dt}{t\,\ell(t)^p}\\
  &\ge \frac{2^{-3/2}}{\pi\,\ell(R)^p}\log\frac R8
  \longrightarrow+\infty\qquad(R\to\infty),
  \end{aligned}
  \tag{3.7}
\]
because \(p<1\) implies \(\log R/\ell(R)^p\sim(\log R)^{1-p}\to\infty\).  Since the integrand in (3.6) is nonnegative, the Lebesgue integral over \((8,\infty)\) is the increasing limit of its truncations, and
\[
  A(g_\alpha)=\frac1{2\pi}\int_{\mathbb R}\widehat g_\alpha(t)\phi(t)\,dt
  =\frac1\pi\int_8^\infty F_\alpha(t)\psi_\alpha(t)\,dt=+\infty .
  \tag{3.8}
\]

Now let \(\alpha=3\).  By Lemma 2.1,
\[
  F_3(t)\psi_3(t)
  \ge 2^{-1/4}t^{-1/2}\ell(t)^{-1/2}M(t)^{-3/4}\,
     2^{-5/4}t^{-1/2}\ell(t)^{-1/2}
  =2^{-3/2}t^{-1}\ell(t)^{-1}M(t)^{-3/4}.
\]
Therefore, using (2.4), \(dt/t\ge d\ell\), and \(M(t)\le M(R)\) for \(t\le R\),
\[
  \begin{aligned}
  A_R(g_3)
  &\ge \frac{2^{-3/2}}{\pi}\int_8^R\frac{dt}{t\,\ell(t)\,M(t)^{3/4}}\\
  &\ge \frac{2^{-3/2}}{\pi\,M(R)^{3/4}}
      \int_{\ell(8)}^{\ell(R)}\frac{du}{u}\\
  &=\frac{2^{-3/2}}{\pi}\,
    \frac{\log\!\bigl(\ell(R)/\ell(8)\bigr)}{M(R)^{3/4}}
  \longrightarrow+\infty\qquad(R\to\infty),
  \end{aligned}
  \tag{3.9}
\]
because \(\log(\ell(R)/\ell(8))\sim\log\log R\) while \(M(R)^{3/4}\sim(\log\log R)^{3/4}\).  Again the integrand is nonnegative, so \(A(g_3)=+\infty\).

### 3.4 The Fourier-side theorem and its exactness

**Theorem B.**  For every real \(\alpha\le3\), the real even function \(g_\alpha\in X_\alpha\) defined by (3.1)--(3.3) satisfies
\[
  \int_{\mathbb R}\widehat g_\alpha(t)\phi(t)\,dt=+\infty
\]
in the Lebesgue sense, with the quantitative lower bounds (3.7) (for \(\alpha<3\)) and (3.9) (for \(\alpha=3\)), and with the explicit norm bounds (3.4)--(3.5).  For every \(\alpha>3\), the prior bound (1.3) gives \(|A(g)|\le C_{\mathrm{arch}}(\alpha)\|g\|_{X_\alpha}\) for all \(g\in X_\alpha\).  Consequently
\[
  \Bigl(\forall g\in X_\alpha,\quad
        \int_{\mathbb R}|\widehat g(t)\phi(t)|\,dt<\infty\Bigr)
  \quad\Longleftrightarrow\quad \alpha>3,
\]
and at every \(\alpha\le3\) the failure is witnessed by a single explicit element \(g_\alpha\).

---

## 4. Single elements with divergent point evaluation

For \(\alpha<1\) define
\[
  \widetilde\gamma_\alpha:=\frac{3-\alpha}{4},\qquad
  \widetilde F_\alpha(t):=\mathbf 1_{\{|t|\ge8\}}\,(1+t^2)^{-1/4}
      \ell(t)^{-\widetilde\gamma_\alpha},
  \tag{4.1}
\]
and at \(\alpha=1\) set
\[
  \widetilde F_1(t):=\mathbf 1_{\{|t|\ge8\}}\,(1+t^2)^{-1/4}
      \ell(t)^{-1/2}M(t)^{-3/4}.
  \tag{4.2}
\]
Put \(\widehat h_\alpha:=\widetilde F_\alpha/W_\alpha\) and let \(h_\alpha\in L^2(\mathbb R)\) be its real even inverse Fourier transform.  As before, \(\widehat h_\alpha\ge0\) and \(h_\alpha\in X_\alpha\).

For \(\alpha<1\), \(2\widetilde\gamma_\alpha=(3-\alpha)/2>1\); the same calculation as (3.4) gives
\[
  \|h_\alpha\|_{X_\alpha}^{\,2}
  \le \frac1\pi\,\frac{(\log8)^{1-2\widetilde\gamma_\alpha}}
     {2\widetilde\gamma_\alpha-1},
  \qquad \alpha<1.
  \tag{4.3}
\]
At \(\alpha=1\), \(\widetilde F_1=F_3\) and the calculation (3.5) gives
\[
  \|h_1\|_{X_1}^{\,2}\le \frac{4}{\pi\sqrt{\log\ell(8)}}.
  \tag{4.4}
\]

Now compute the symmetric Fourier inversion integral at \(x=0\):
\[
  H_R(h_\alpha):=\frac1{2\pi}\int_{-R}^R\widehat h_\alpha(t)\,dt
  =\frac1\pi\int_8^R\widehat h_\alpha(t)\,dt
  \qquad(R>8).
  \tag{4.5}
\]

If \(\alpha<1\), then with \(q:=(3+\alpha)/4<1\),
\[
  \widehat h_\alpha(t)=(1+t^2)^{-1/2}\ell(t)^{-q}
  \ge 2^{-1/2}t^{-1}\ell(t)^{-q}\qquad(t\ge8),
\]
so
\[
  H_R(h_\alpha)
  \ge \frac{2^{-1/2}}{\pi}\int_8^R\frac{dt}{t\,\ell(t)^q}
  \ge \frac{2^{-1/2}}{\pi\,\ell(R)^q}\log\frac R8
  \longrightarrow+\infty
  \qquad(R\to\infty).
  \tag{4.6}
\]
If \(\alpha=1\), then
\[
  \widehat h_1(t)=(1+t^2)^{-1/2}\ell(t)^{-1}M(t)^{-3/4}
  \ge 2^{-1/2}t^{-1}\ell(t)^{-1}M(t)^{-3/4},
\]
and (2.4) yields
\[
  \begin{aligned}
  H_R(h_1)
  &\ge \frac{2^{-1/2}}{\pi}\int_8^R\frac{dt}{t\,\ell(t)\,M(t)^{3/4}}\\
  &\ge \frac{2^{-1/2}}{\pi\,M(R)^{3/4}}
     \int_{\ell(8)}^{\ell(R)}\frac{du}{u}
  =\frac{2^{-1/2}}{\pi}\,
    \frac{\log\!\bigl(\ell(R)/\ell(8)\bigr)}{M(R)^{3/4}}
  \longrightarrow+\infty .
  \end{aligned}
  \tag{4.7}
\]
Since \(\widehat h_\alpha\ge0\), the monotone convergence theorem shows that
\(\widehat h_\alpha\notin L^1(\mathbb R)\) and that the canonical symmetric
Fourier inversion value at the origin is \(+\infty\).

For completeness, the same elements also have divergent archimedean integral:

* if \(\alpha<1\), then \(1-\alpha/2-\widetilde\gamma_\alpha=(1-\alpha)/4\ge0\), so
  \(A_R(h_\alpha)\ge (2^{-3/2}/\pi)\int_8^R dt/t=(2^{-3/2}/\pi)\log(R/8)\to+\infty\);
* if \(\alpha=1\), then \(A_R(h_1)\ge(2^{-3/2}/\pi)\int_8^R dt/[tM(t)^{3/4}]\ge(2^{-3/2}/\pi)\log(R/8)/M(R)^{3/4}\to+\infty\).

**Theorem C.**  For every real \(\alpha\le1\), the explicit real even element \(h_\alpha\in X_\alpha\) of (4.1)--(4.2) satisfies \(\widehat h_\alpha\ge0\), \(\widehat h_\alpha\notin L^1(\mathbb R)\), and
\[
  \lim_{R\to\infty}\frac1{2\pi}\int_{-R}^R\widehat h_\alpha(t)\,dt=+\infty ,
\]
with the explicit lower bounds (4.6)--(4.7) and norm bounds (4.3)--(4.4); moreover \(A(h_\alpha)=+\infty\).  For \(\alpha>1\), prior input (I2) gives a finite bounded continuous representative and finite point values for every \(g\in X_\alpha\).  Thus the threshold for "every \(g\in X_\alpha\) has a finite point value at \(0\) in the canonical Fourier-inversion sense" is exactly \(\alpha>1\).

**Remark 4.1.**  Adding to \(g_\alpha\) (respectively \(h_\alpha\)) any fixed real even \(\chi\in C_c^\infty(\mathbb R)\) changes the archimedean integral by a finite number (and, for \(h_\alpha\), changes the value at \(0\) by the finite number \(\chi(0)\)), so the divergent families \(g_\alpha+C_{c,\mathrm{even}}^\infty\) and \(h_\alpha+C_{c,\mathrm{even}}^\infty\) consist entirely of elements with divergent archimedean integral (and, for \(\alpha\le1\), divergent canonical point value).  This shows the failure is not tied to a single exceptional representative.

---

## 5. Relation to archived work, scope and limitations

### 5.1 Archived inputs and new content

* Archived Part V (`smy3fiw8o/m3`, Volume I Part V) introduced the Sobolev threshold \(s>1/2\), the \(H^{1/2}\) logarithmic counterexample \(\Phi(x)=\chi(x)\log\log(e^2/|x|)\) with divergence at \(x=0\) and at \(\pm\log2\), and the global no-go statements.  Those are compactly supported, smooth except at the indicated points, and concern the classical \(H^s\) and exponential-strip scales.
* Accepted report `smy55x32g/m2` introduced the logarithmic Hilbert spaces \(X_\alpha\) with weights \(W_\alpha=(1+\xi^2)^{1/4}\ell(\xi)^{\alpha/2}\), proved the exact threshold \(\alpha>3\) for the archimedean functional and \(\alpha>1\) for point evaluations on \(X_\alpha\), and proved boundedness/continuity of the full identity for compactly supported \(X_\alpha\) when \(\alpha>3\).  Its sharpness theorem produced sequences of compactly supported smooth packets; its Open point 4 explicitly left open a single \(g\in X_\alpha\) with divergent archimedean integral.
* Accepted report `smy578f5e/m5` classified the family \(X_{\alpha,q}\) and the Besov endpoints, proved sharpness of the zero-sum functional at \(\alpha=3\), and constructed in Corollary 4.3 a single compactly supported continuous \(g\in X_3\) whose dyadic packet archimedean partial sums diverge.  Its Remark 4.4 and Limitation 5 explicitly state that it does not assert a meaning for the improper real-axis integral \(\int\widehat g(t)\phi(t)\,dt\) beyond the dyadic packet decomposition, and that its single zero-sum-divergent element is not an explicit series.  Theorem A above keeps the same dyadic-packet series but chooses a positive-definite smooth bump \(\psi=u*u/\|u\|_2^2\), which makes \(\widehat g\ge0\) and yields honest real-axis divergence (3.0c).
* Accepted report `smy58ipnt/m6` determined the exact zero-sampling threshold in \(X_{\alpha,q}\); it does not address single-element improper-integral divergence.

The new content here is Theorems A, B and C: a compactly supported continuous element of \(X_3\) (hence of every \(X_\alpha\), \(\alpha\le3\)) with nonnegative Fourier transform and *honest Lebesgue* divergence of the archimedean integral; explicit Fourier-side single elements of \(X_\alpha\) with explicit norms and divergence rates for every \(\alpha\le3\); and explicit single elements of \(X_\alpha\) whose symmetric Fourier inversion at the origin diverges for every \(\alpha\le1\).

### 5.2 What is not claimed

1. **No RH or zero-sum claim.**  Nothing here proves or assumes RH; no positivity criterion is considered.  The zero-sum functional is not touched (it was settled in `smy578f5e/m5` and `smy58ipnt/m6`).
2. **Regularity and compact support.**  The compactly supported element of Theorem A is continuous but not \(C_c^\infty\); this is necessary, since for \(g\in C_c^\infty\) the Fourier transform \(\widehat g\) is Schwartz and \(\phi(t)=O(\log t)\), so \(A(g)\) is always absolutely convergent.  The Fourier-side elements \(g_\alpha,h_\alpha\) of Theorems B and C are not compactly supported (their Fourier transforms are cut off at \(|t|=8\) and are not entire).  For point evaluations at \(\alpha\le1\), we do not decide whether a single compactly supported element of \(X_\alpha\) with \(0<\alpha\le1\) can have divergent canonical point value.
3. **No full distributional renormalization.**  We do not define a renormalized prime measure or a renormalized explicit formula; we only prove divergence of the unrenormalized separated archimedean integral for explicit elements.
4. **Not the full Lorentz/Besov range.**  Only the Hilbert spaces \(X_\alpha=X_{\alpha,2}\) are treated; the Lorentz–Besov classification and zero-sampling thresholds are prior `smy578f5e/m5` and `smy58ipnt/m6`.
5. **No literature-priority claim.**  Classical Fourier analysis, Binet/digamma bounds and the explicit formula are classical; the quoted results are archived project material; the elementary explicit counterexamples above are new only relative to the project's archive.

---

## 6. Deterministic numerical verification

The script `verify.py` (output saved in `verify_output.txt`) performs independent deterministic checks, all corroborative:

1. evaluates \(\phi(t)=\operatorname{Re}\psi(\frac14+it/2)\) with `mpmath` at a grid of \(t\ge8\) and checks the prior Binet bound (1.1) and the lower bound (2.2) for \(\psi_\alpha\);
2. checks the elementary inequalities (2.1), (2.3), (2.4) numerically on a grid;
3. evaluates the truncated integrals for \(F_\alpha\), \(A_R(g_\alpha)\) and \(H_R(h_\alpha)\) in the logarithmic variable \(u=\log t\) at several increasing cutoffs, and verifies the explicit lower bounds (3.4)--(3.9), (4.3)--(4.7);
4. verifies the divergence/convergence exponents \(p=(1+\alpha)/4<1\), \(q=(3+\alpha)/4<1\), and the \(\alpha=3\), \(\alpha=1\) logarithmic/iterated-logarithmic cases by partial sums/integrals;
5. for Theorem A, evaluates the smooth bump \(u\), its Fourier transform, \(\Phi\ge0\), the positive integral \(I_\Phi\), the termwise lower bound \(\widehat g\ge c_J2^{-J}\Phi(t/2^J)\) at sample points, the block lower bound (3.0b), and the divergence of \(\sum_j1/(j\log(e+j))\);
6. verifies the threshold equalities at the boundaries numerically (e.g. \(\ell(8)=\log(e+8)>2\), \(\log\ell(8)>0\)).

Numerical checks are not used as hypotheses in any proof.
