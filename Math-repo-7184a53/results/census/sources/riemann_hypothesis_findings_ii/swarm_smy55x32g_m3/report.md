# Forward fractional heat semigroups for $s>1$: the Gaussian test and the completed Laguerre--Pólya obstruction

## Abstract

This report settles Open Point 2 of the archived Part VII of the project's Riemann-hypothesis volume (member `m5` of swarm `smy3fiw8o`). Let

$$A=-\partial_z^2,\qquad S_s(t)=e^{-tA^s}\quad(s>0,\ t\ge0),$$

so that $S_s(t)$ has Fourier multiplier $e^{-t|\xi|^{2s}}$, and let $f_a(z)=e^{-az^2}$ with $a>0$ be the standard zero-free Gaussian in the Laguerre--Pólya class $\mathcal{LP}$. The archived report proved that $S_s(t)f_a$ has non-real zeros for $0<s<1$, that $S_1(t)$ already fails on the polynomial $z^2$, and that integer orders $m\ge2$ fail on hyperbolic polynomials; it left open the range $s>1$ non-integer.

We prove that for every real $s>1$ with $s\notin\mathbb Z$, every $t>0$ and every $a>0$, the image $G_{s,t,a}=S_s(t)f_a$ is entire of order at most $\rho_s=2s/(2s-1)<2$, has only finitely many real zeros, and satisfies the exact asymptotic formula

$$G_{s,t,a}(x)=e^{-ax^2}+\frac{t\,\Gamma(2s+1)\sin(\pi s)}{\sqrt{\pi a}}\,|x|^{-(2s+1)}+O\bigl(|x|^{-(2s+3)}\bigr)\qquad(|x|\to\infty).$$

Since $s\notin\mathbb Z$, the coefficient of the power tail is non-zero. Hadamard factorization then forces a non-real zero. Consequently $S_s(t)$ does not map $\mathcal{LP}$ into $\mathcal{LP}$ for any $s>1$ non-integer. Combined with the archived results, this completes the obstruction: **for every $s>0$ and $t>0$, the forward fractional heat semigroup $S_s(t)$ fails to preserve the Laguerre--Pólya class.** The Riemann hypothesis is neither used nor proved; no arithmetic statement about zeros of $\xi$ is made.

---

## 1. Setting, conventions, and the open point

### 1.1 Fourier convention and forward fractional semigroups

For a suitable function $f$ on $\mathbb R$ we use

$$\widehat f(\xi)=\int_{\mathbb R}f(x)e^{-ix\xi}\,dx,\qquad
f(x)=\frac1{2\pi}\int_{\mathbb R}\widehat f(\xi)e^{ix\xi}\,d\xi .$$

Thus $\partial_x$ has symbol $i\xi$ and $A=-\partial_x^2$ has symbol $\xi^2$. For $s>0$, $A^s$ is the Fourier multiplier by $|\xi|^{2s}$ whenever the spectral integral converges, and

$$S_s(t)=e^{-tA^s},\qquad
\widehat{S_s(t)f}(\xi)=e^{-t|\xi|^{2s}}\widehat f(\xi),\qquad t\ge0. \tag{1.1}$$

At $s=1$ this is $S_1(t)=e^{t\partial_z^2}$, the forward Gaussian heat semigroup (in particular, not the backward de Bruijn flow $e^{-t\partial_z^2}$). For $s>1$, $e^{-t|\xi|^{2s}}$ is bounded but is not the Fourier transform of a non-negative measure (this is the archived Proposition 3.5); nevertheless $S_s(t)$ is well defined on every Schwartz function and, as we use below, on the Gaussian $f_a$.

For $a>0$ put

$$f_a(z)=e^{-az^2}. \tag{1.2}$$

Then

$$\widehat{f_a}(\xi)=\sqrt{\frac{\pi}{a}}\,e^{-\xi^2/(4a)}. \tag{1.3}$$

Define $G_{s,t,a}(z)=S_s(t)f_a(z)$. Fourier inversion gives, for $s>1$ (in fact for every $s>0$ such that the integral converges),

$$G_{s,t,a}(z)=\frac1{2\pi}\int_{\mathbb R}e^{iz\xi}e^{-t|\xi|^{2s}}\widehat{f_a}(\xi)\,d\xi
=\frac1{\sqrt{\pi a}}\int_0^\infty
\cos(z\xi)\,e^{-t\xi^{2s}-\xi^2/(4a)}\,d\xi . \tag{1.4}$$

Indeed $2/(2\pi)\cdot\sqrt{\pi/a}=1/\sqrt{\pi a}$. For $s>1$, the exponent satisfies $2s>2>1$, so the integral in (1.4) converges absolutely for every $z\in\mathbb C$ and defines an entire function of $z$.

### 1.2 The Laguerre--Pólya class and the Gaussian test

Recall that the Laguerre--Pólya class $\mathcal{LP}$ consists of entire functions that are uniform limits on compact subsets of $\mathbb C$ of real-rooted polynomials multiplied by real constants. Every function in $\mathcal{LP}$ has only real zeros (or no zeros). The Gaussian

$$f_a(z)=e^{-az^2}=\lim_{n\to\infty}\left(1-\frac{az^2}{n}\right)^n \quad(a>0)$$

belongs to $\mathcal{LP}$, because each factor $(1-az^2/n)^n$ has the real zeros $\pm\sqrt{n/a}$ and the convergence is locally uniform.

### 1.3 The archived open point

Open Point 2 of `.ultramath/smy3fiw8o/m5/report.md` (repeated as Open Point 2 of Part VII in `results/riemann_hypothesis_findings.tex`) reads:

> For non-integer $s>1$, the forward kernel $k_{t,s}$ is not a positive density; a direct real-zero counterexample from the Gaussian test is not covered by Theorem 3.2, and the exact threshold for the full $\mathcal{LP}$ class in this range remains to be pinned down.

The archived results that we use for context (and do not re-prove) are:

* **Theorem 3.2 of the archive (case $0<s<1$).** For $0<s<1$, $t>0$, $a>0$, the function $S_s(t)f_a$ is positive on $\mathbb R$ and
  $$S_s(t)f_a(x)\sim \frac{t\,\Gamma(1+2s)\sin(\pi s)}{\sqrt{\pi a}}\,|x|^{-(1+2s)}\quad(|x|\to\infty).$$
  It is entire of order at most $2$, and Hadamard factorization shows that a zero-free entire function of order at most $2$ cannot have this power decay; hence it has non-real zeros.
* **Remark 3.3 of the archive (case $s=1$).** $S_1(t)f_a$ is again a zero-free Gaussian:
  $$S_1(t)f_a(z)=\frac{1}{\sqrt{1+4at}}\exp\!\left(-\frac{az^2}{1+4at}\right), \tag{1.5}$$
  but $S_1(t)(z^2)=z^2+2t$, whose zeros $\pm i\sqrt{2t}$ are non-real.
* **Proposition 3.4 of the archive (integer $s=m\ge2$).** $S_m(t)$ fails on hyperbolic polynomials. For $m=2$ and $P(z)=z^4-5z^2+4$,
  $$S_2(1/4)P(z)=P(z)-\frac14P^{(4)}(z)=z^4-5z^2-2, \tag{1.6}$$
  which has two real and two purely imaginary zeros.
* **Proposition 3.5 of the archive.** Among all positive orders $s>0$, $s=1$ is the unique order for which the forward fractional heat kernel is $\mathrm{PF}_\infty$.

The case $s>1$ non-integer is not covered by any of these statements: for $s>1$ the kernel is sign-changing, the image of the Gaussian is not positive on $\mathbb R$ (as we show below), and the power tail argument of Theorem 3.2 needs a different final step. We now supply that step.

---

## 2. Main theorem

**Theorem 2.1.** Let $s>1$ be real with $s\notin\mathbb Z$, let $t>0$ and $a>0$. Define $G_{s,t,a}$ by (1.4). Then:

(i) $G_{s,t,a}$ is entire, even, real on the real axis, and $G_{s,t,a}(0)>0$.

(ii) Its growth order is at most
$$\rho_s=\frac{2s}{2s-1}\in(1,2). \tag{2.1}$$

(iii) As $|x|\to\infty$ along the real axis,
$$G_{s,t,a}(x)
=e^{-ax^2}
+\frac{t\,\Gamma(2s+1)\sin(\pi s)}{\sqrt{\pi a}}\,|x|^{-(2s+1)}
+O\bigl(|x|^{-(2s+3)}\bigr). \tag{2.2}$$
In particular, the coefficient
$$K_{s,t,a}:=\frac{t\,\Gamma(2s+1)\sin(\pi s)}{\sqrt{\pi a}} \tag{2.3}$$
is non-zero.

(iv) $G_{s,t,a}$ has only finitely many real zeros and at least one non-real zero.

(v) Consequently $S_s(t)$ does not map $\mathcal{LP}$ into $\mathcal{LP}$ (the image of $f_a\in\mathcal{LP}$ has a non-real zero).

The proof occupies Section 3. The key point specific to the non-integer $s>1$ range is that the Fourier transform of $e^{-t|\xi|^{2s}-\xi^2/(4a)}$ is not governed by positivity but by the conormal singularity $-t|\xi|^{2s}$ at $\xi=0$; the exact constant (2.3) is the Fourier transform of that singularity, and its non-vanishing is exactly the condition $s\notin\mathbb Z$.

---

## 3. Proof of Theorem 2.1

### 3.1 Entirety and basic symmetries

The integrand in (1.4) is entire in $z$ for every fixed real $\xi$. For $|z|\le R$ we have $|\cos(z\xi)|\le e^{R\xi}$, and for $s>1$,

$$\int_0^\infty e^{R\xi-t\xi^{2s}}\,d\xi<\infty.$$

Dominated convergence on compact $z$-sets therefore gives that $G_{s,t,a}$ is entire. The cosine integral is even in $z$ and real for real $z$. At $z=0$ the integrand is strictly positive on $[0,\infty)$ and not identically zero, so $G_{s,t,a}(0)>0$. This proves (i).

### 3.2 The Gaussian base term

**Lemma 3.1.** For every $a>0$ and every real $x$,

$$\int_0^\infty \cos(x\xi)\,e^{-\xi^2/(4a)}\,d\xi=\sqrt{\pi a}\,e^{-ax^2}. \tag{3.1}$$

*Proof.* Let $I(x)$ be the left-hand side. Then $I(0)=\sqrt{\pi a}$ by the standard Gaussian integral. Differentiating under the integral and integrating by parts using $\xi e^{-\xi^2/(4a)}=-2a\frac{d}{d\xi}e^{-\xi^2/(4a)}$ gives

$$I'(x)=-\int_0^\infty \xi\sin(x\xi)e^{-\xi^2/(4a)}\,d\xi
=2a\int_0^\infty \sin(x\xi)\,\frac{d}{d\xi}e^{-\xi^2/(4a)}\,d\xi
=-2ax\,I(x),$$

since $\sin(x\xi)e^{-\xi^2/(4a)}$ vanishes at $\xi=0$ and $\xi=\infty$. Hence $I(x)=\sqrt{\pi a}\,e^{-ax^2}$. ∎

### 3.3 A two-term complex Watson lemma

We use the following standard elementary form of Watson's lemma; a proof is included because the complex phase is essential below.

**Lemma 3.2.** Let $0<\alpha<\beta$, and let $F:(0,\infty)\to\mathbb C$ be continuous and satisfy

$$F(r)=c\,r^\alpha+O(r^\beta)\qquad(r\to0+),\qquad
|F(r)|\le C e^{-c_0 r^\gamma}\quad(r\ge1), \tag{3.2}$$

for some $c\in\mathbb C$, $C,c_0,\gamma>0$. Let $\lambda$ range over any sector $|\arg\lambda|\le\frac{\pi}{2}-\eta$ with $\eta>0$ fixed. Then, as $|\lambda|\to\infty$,

$$\int_0^\infty e^{-\lambda r}F(r)\,dr
=c\,\Gamma(\alpha+1)\,\lambda^{-(\alpha+1)}
+O_\eta\bigl(|\lambda|^{-(\beta+1)}\bigr). \tag{3.3}$$

*Proof.* Fix $\varepsilon>0$ small enough that $|F(r)-c r^\alpha|\le C_1 r^\beta$ for $0<r<\varepsilon$. Write

$$\int_0^\infty e^{-\lambda r}F(r)\,dr
=c\int_0^\infty e^{-\lambda r}r^\alpha\,dr
-\;c\int_\varepsilon^\infty e^{-\lambda r}r^\alpha\,dr
+\int_0^\varepsilon e^{-\lambda r}\bigl(F(r)-c r^\alpha\bigr)\,dr
+\int_\varepsilon^\infty e^{-\lambda r}F(r)\,dr. \tag{3.4}$$

For $\operatorname{Re}\lambda>0$, the first integral equals $\Gamma(\alpha+1)\lambda^{-(\alpha+1)}$: substitute $w=\lambda r$ and rotate the ray back to the positive real axis, the arcs at $0$ and $\infty$ contributing $0$ because $\alpha>-1$ and $\operatorname{Re}\lambda>0$. The two tails in (3.4) are bounded by a constant times $e^{-\varepsilon\operatorname{Re}\lambda}(1+|\lambda|^\alpha)$ (using the decay of $F$ on $[\varepsilon,\infty)$), hence are $O_\eta(|\lambda|^{-N})$ for every $N$ when $\operatorname{Re}\lambda\ge\eta|\lambda|$. Finally,

$$\left|\int_0^\varepsilon e^{-\lambda r}\bigl(F(r)-c r^\alpha\bigr)\,dr\right|
\le C_1\int_0^\infty e^{-\operatorname{Re}\lambda\,r}r^\beta\,dr
=C_1\Gamma(\beta+1)(\operatorname{Re}\lambda)^{-(\beta+1)}
=O_\eta\bigl(|\lambda|^{-(\beta+1)}\bigr).$$

This proves (3.3). ∎

### 3.4 Contour rotation and the asymptotic formula

Let $x>0$. Write the full exponential in (1.4) as the Gaussian base plus the fractional part:

$$G_{s,t,a}(x)=\frac1{\sqrt{\pi a}}\int_0^\infty \cos(x\xi)e^{-\xi^2/(4a)}\,d\xi
+\frac1{\sqrt{\pi a}}\operatorname{Re}J(x), \tag{3.5}$$

where

$$h(\xi):=e^{-\xi^2/(4a)}\bigl(e^{-t\xi^{2s}}-1\bigr),\qquad
J(x):=\int_0^\infty e^{ix\xi}h(\xi)\,d\xi. \tag{3.6}$$

The first term in (3.5) is $e^{-ax^2}$ by Lemma 3.1. We now evaluate $J(x)$.

Choose the explicit angle

$$\theta=\frac{\pi}{8s}\in\Bigl(0,\frac{\pi}{8}\Bigr). \tag{3.7}$$

Then $2s\theta=\pi/4$ and $2\theta=\pi/(4s)<\pi/4$. The function $h$ is analytic in the sector $0<\arg\xi<\pi$ (with the principal power $\xi^{2s}$), and $h(\xi)=O(|\xi|^{2s})$ as $\xi\to0$ uniformly in every closed subsector of $|\arg\xi|<\pi$. Apply Cauchy's theorem to the sectoral contour bounded by the real segment $[\varepsilon,R]$, the ray $\xi=re^{i\theta}$ ($\varepsilon\le r\le R$), and the arcs $|\xi|=\varepsilon$ and $|\xi|=R$.

* On the small arc $|\xi|=\varepsilon$, $|h(\xi)|\le C\varepsilon^{2s}$ and $|e^{ix\xi}|\le e^{x\varepsilon}$, so the integral is $O(\varepsilon^{2s+1})\to0$.
* On the large arc $\xi=Re^{i\phi}$, $0\le\phi\le\theta$, we have
  $$|e^{ix\xi}|=e^{-xR\sin\phi}\le1,\qquad
  |e^{-\xi^2/(4a)}|=e^{-R^2\cos(2\phi)/(4a)}\le e^{-R^2\cos(2\theta)/(4a)},$$
  and $|e^{-t\xi^{2s}}-1|\le1+e^{-tR^{2s}\cos(2s\phi)}\le2$, so the integral is $O(R^2e^{-cR^2})\to0$.
* The same bounds justify the limits on the two radial segments.

Therefore

$$J(x)=e^{i\theta}\int_0^\infty e^{ix e^{i\theta}r}F(r)\,dr,
\qquad F(r):=h(e^{i\theta}r). \tag{3.8}$$

Put

$$\lambda:=-i x e^{i\theta}=x e^{i(\theta-\pi/2)},\qquad |\lambda|=x,\quad
\operatorname{Re}\lambda=x\sin\theta>0. \tag{3.9}$$

Then $ix e^{i\theta}r=-\lambda r$. We expand $F(r)$ at $r=0$:

$$
\begin{aligned}
F(r)
&=e^{-e^{2i\theta}r^2/(4a)}
   \bigl(e^{-t e^{2si\theta}r^{2s}}-1\bigr)\\
&=\Bigl(1+O(r^2)\Bigr)
   \Bigl(-t e^{2si\theta}r^{2s}+O(r^{4s})\Bigr)\\
&=-t e^{2si\theta}r^{2s}+O(r^{2s+2}),
\end{aligned} \tag{3.10}
$$

because $4s>2s+2$ for $s>1$. Moreover, since $\theta<\pi/4$ and $2s\theta=\pi/4$,

$$|F(r)|\le e^{-c_1r^2}\bigl(1+e^{-c_2r^{2s}}\bigr)\le C e^{-c_1r^2}\quad(r\ge1), \tag{3.11}$$

with $c_1=\cos(2\theta)/(4a)>0$ and $c_2=t\cos(2s\theta)=t/\sqrt2>0$. Thus Lemma 3.2 applies to (3.8) with

$$\alpha=2s,\qquad \beta=2s+2,\qquad c=-t e^{2si\theta},$$

and gives

$$J(x)=e^{i\theta}\left[-t e^{2si\theta}\Gamma(2s+1)\lambda^{-(2s+1)}
+O\bigl(x^{-(2s+3)}\bigr)\right]. \tag{3.12}$$

Now use (3.9):

$$
e^{i\theta}e^{2si\theta}\lambda^{-(2s+1)}
=x^{-(2s+1)}e^{i(2s+1)\theta}e^{-i(2s+1)(\theta-\pi/2)}
=x^{-(2s+1)}e^{i(2s+1)\pi/2}. \tag{3.13}
$$

Since $e^{i(2s+1)\pi/2}=\cos((2s+1)\pi/2)+i\sin((2s+1)\pi/2)=-\sin(\pi s)+i\cos(\pi s)$, taking real parts in (3.12) yields

$$\operatorname{Re}J(x)
=-t\Gamma(2s+1)\,(-\sin(\pi s))\,x^{-(2s+1)}
+O\bigl(x^{-(2s+3)}\bigr)
=t\Gamma(2s+1)\sin(\pi s)x^{-(2s+1)}
+O\bigl(x^{-(2s+3)}\bigr). \tag{3.14}$$

Substituting (3.14) and Lemma 3.1 into (3.5) proves (2.2) for $x\to+\infty$. Since $G_{s,t,a}$ is even, (2.2) holds with $x$ replaced by $|x|$ as $|x|\to\infty$. Because $s\notin\mathbb Z$, $\sin(\pi s)\ne0$, so $K_{s,t,a}\ne0$.

### 3.5 Growth order

Let $z\in\mathbb C$ and $y=|\operatorname{Im}z|$. From (1.4),

$$|G_{s,t,a}(z)|
\le\frac1{\sqrt{\pi a}}\int_0^\infty
|\cos(z\xi)|\,e^{-t\xi^{2s}}\,d\xi
\le\frac1{\sqrt{\pi a}}\int_0^\infty e^{y\xi-t\xi^{2s}}\,d\xi =: \frac{I(y)}{\sqrt{\pi a}}, \tag{3.15}$$

since $|\cos(z\xi)|\le\cosh(y\xi)\le e^{y\xi}$ and $e^{-\xi^2/(4a)}\le1$. For $y>0$, let

$$\xi_*=\left(\frac{y}{2st}\right)^{1/(2s-1)},\qquad
\rho_s=\frac{2s}{2s-1},\qquad
A_s=\frac{2s-1}{2s}\,(2st)^{-1/(2s-1)}. \tag{3.16}$$

The function $g(\xi)=y\xi-t\xi^{2s}$ is strictly concave on $(0,\infty)$ with unique maximum at $\xi_*$, where

$$g(\xi_*)=y\xi_*-\frac y{2s}\xi_*=\frac{2s-1}{2s}y\xi_*=A_s\,y^{\rho_s}. \tag{3.17}$$

On $[0,2\xi_*]$ we use $g(\xi)\le A_sy^{\rho_s}$. On $[2\xi_*,\infty)$, concavity and
$g'(2\xi_*)=y-2st(2\xi_*)^{2s-1}=-(2^{2s-1}-1)y$ give

$$g(\xi)\le A_sy^{\rho_s}-(2^{2s-1}-1)y(\xi-2\xi_*).$$

Hence, for $y>0$,

$$
I(y)\le\left(2\left(\frac{y}{2st}\right)^{1/(2s-1)}
+\frac{1}{(2^{2s-1}-1)y}\right)e^{A_sy^{\rho_s}}. \tag{3.18}
$$

For $y\ge1$, the prefactor is at most an explicit constant $C_s$ times $y^{\rho_s}$, and $y^{\rho_s}\le e^{y^{\rho_s}}$; for $0\le y\le1$ we have $I(y)\le I(1)$. Therefore there exists an explicit constant $C'_s$ such that

$$|G_{s,t,a}(z)|\le C'_s\exp\bigl((A_s+1)|z|^{\rho_s}\bigr)\qquad(z\in\mathbb C). \tag{3.19}$$

Thus the order of $G_{s,t,a}$ is at most $\rho_s$. Since $s>1$,

$$1<\rho_s=\frac{2s}{2s-1}<2$$

(the first inequality is $2s>2s-1$; the second is $2s<4s-2\iff s>1$). This proves (ii).

### 3.6 Finitely many real zeros and existence of a non-real zero

From (2.2) and $K_{s,t,a}\ne0$ we have

$$G_{s,t,a}(x)=K_{s,t,a}|x|^{-(2s+1)}\bigl(1+o(1)\bigr)\qquad(|x|\to\infty), \tag{3.20}$$

because $e^{-ax^2}=O(|x|^{-N})$ for every $N$ and the error is $O(|x|^{-(2s+3)})=o(|x|^{-(2s+1)})$. Hence $G_{s,t,a}(x)$ has the constant sign of $K_{s,t,a}$ for all $|x|>R$ with some $R>0$. On the compact interval $[-R,R]$, $G_{s,t,a}$ is real analytic; if it had infinitely many zeros there, they would accumulate and the identity theorem would force $G_{s,t,a}\equiv0$, contradicting $G_{s,t,a}(0)>0$. Thus $G_{s,t,a}$ has only finitely many real zeros.

We now show that not all zeros can be real. Suppose, for contradiction, that all zeros of $G=G_{s,t,a}$ are real. By the preceding paragraph there are then only finitely many zeros $z_1,\dots,z_m$ in $\mathbb C$ (multiplicities included; none is $0$ since $G(0)>0$). Hadamard's factorization theorem for entire functions of finite order $<2$ with finitely many zeros gives

$$G(z)=e^{P(z)}Q(z),\qquad Q(z)=\prod_{j=1}^m\left(1-\frac{z}{z_j}\right),\qquad
\deg Q=m, \tag{3.21}$$

where $P$ is a polynomial and $\deg P\le1$: indeed, $e^{P}$ has order $\deg P$ when $P$ is non-constant, and $G$ has order $\le\rho_s<2$, so a polynomial $P$ of degree $\ge2$ is impossible. (If $P$ is constant, set $\deg P=0$ and $P(x)\equiv\beta$.)

Write $P(x)=\alpha x+\beta$ for real $x$ with $\alpha,\beta\in\mathbb C$ (allowing $\alpha=0$). Then for real $x$,

$$|G(x)|=e^{\operatorname{Re}\alpha\,x+\operatorname{Re}\beta}\,|Q(x)|. \tag{3.22}$$

If $Q$ is non-constant of degree $m\ge1$, then $|Q(x)|\sim |c||x|^m$ as $|x|\to\infty$; if $m=0$, $|Q(x)|=|c|$ is constant non-zero. Comparing (3.22) with (3.20):

* If $\operatorname{Re}\alpha>0$, then $|G(x)|\to\infty$ as $x\to+\infty$, contradiction.
* If $\operatorname{Re}\alpha<0$, then $|x|^{2s+1}|G(x)|\to0$ as $x\to+\infty$ (exponential decay beats every power), contradicting (3.20).
* If $\operatorname{Re}\alpha=0$ (including $\alpha=0$), then $|x|^{2s+1}|G(x)|$ grows like a positive constant times $|x|^{m+2s+1}\to\infty$ as $|x|\to\infty$ (for $m\ge0$), again contradicting (3.20).

All cases are impossible. Therefore $G$ has a non-real zero. This proves (iv), and (v) follows because $f_a\in\mathcal{LP}$ maps to a function with a non-real zero, hence not in $\mathcal{LP}$. ∎

---

## 4. The completed threshold and the exact status of the cases

For completeness we now assemble the cases into a single corollary. The cases $0<s<1$, $s=1$ and integer $s\ge2$ are quoted from the archived report; the new range is $s>1$ non-integer proved above.

**Corollary 4.1.** Let $t>0$.

(a) For every real $s>0$, the operator $S_s(t)$ does not map $\mathcal{LP}$ into $\mathcal{LP}$.

*Proof.*
* If $0<s<1$: archived Theorem 3.2 gives that $S_s(t)f_a$ has non-real zeros; $f_a\in\mathcal{LP}$.
* If $s>1$ and $s\notin\mathbb Z$: Theorem 2.1.
* If $s=1$: $z^2\in\mathcal{LP}$ (it has the real double zero $0$), while $S_1(t)(z^2)=z^2+2t$ has the non-real zeros $\pm i\sqrt{2t}$; archived Remark 3.3.
* If $s=m\ge2$ is an integer: archived Proposition 3.4 gives a hyperbolic polynomial $P$ for which $S_m(t)P$ is not hyperbolic; in particular $S_m(t)P\notin\mathcal{LP}$.
∎

(b) The Gaussian test is decisive in the following exact sense:
* for every $s\in(0,1)\cup((1,\infty)\setminus\mathbb Z)$ and every $a>0$, $S_s(t)f_a$ has a non-real zero;
* at $s=1$, $S_1(t)f_a$ is the zero-free Gaussian (1.5).
Thus $s=1$ is the unique order among $s\in(0,1)\cup\{1\}\cup((1,\infty)\setminus\mathbb Z)$ at which the Gaussian test alone does not exhibit failure of the Laguerre--Pólya class; the polynomial test $z^2\mapsto z^2+2t$ is then needed. For non-integer $s>1$ there is no threshold in $s>1$: failure holds for every $s>1$ with $s\notin\mathbb Z$, with the explicit non-zero constant (2.3).

In particular, Open Point 2 of archived Part VII is settled: the Gaussian test does produce a real-zero counterexample for every non-integer $s>1$, and the full $\mathcal{LP}$ class is not preserved anywhere in $s>1$.

---

## 5. Scope and limitations

* **What is settled.** The new theorem is Theorem 2.1: for every non-integer $s>1$, $t>0$, $a>0$, the Gaussian image has only finitely many real zeros, has at least one non-real zero, and obeys the exact asymptotic (2.2) with explicit constant (2.3). Combined with the archived results, this completes the failure of $\mathcal{LP}$ preservation for all positive orders $s>0$.
* **What is not settled.** This report does not address Open Point 1 of archived Part VII (whether, under RH, the Caputo flows $C_\beta(t,\cdot)$ of the actual $\xi$-function have only real zeros for small $t>0$), Open Point 3 (whether the Balakrishnan representation of $A^sH_0$ carries arithmetic zero information), or Open Point 4 (negative-time de Bruijn flow / de Bruijn--Newman constant). It does not settle any other open problem of the volume.
* **RH.** The Riemann hypothesis is neither used nor proved. No assertion is made about the zeros of $\xi$ or of the completed xi-function $H_0$; the theorem concerns the model Gaussian $f_a$ and the model semigroups $S_s(t)$.
* **Integer orders.** The proof of Theorem 2.1 uses the non-integrality of $2s$: the leading singularity $-t|\xi|^{2s}$ at $\xi=0$ has non-zero Fourier coefficient proportional to $\sin(\pi s)$. For integer $s\ge2$ this leading singular coefficient vanishes, and the archived polynomial counterexample is used instead. We make no Gaussian-test claim for integer $s\ge2$.
* **Numerical work.** The proof is analytic. The script `verify.py` corroborates the exact constant and sign in (2.2), the Watson phase identity (3.13), the endpoint identities (1.5), (1.6), and the order exponent range. It does not locate zeros numerically and is not used as a substitute for any proof.
* **Priority.** No literature-priority claim is made.

---

## 6. Numerical verification

The deterministic script `verify.py` (saved output in `verify_output.txt`) checks:

1. the Gaussian cosine integral (3.1) to high precision;
2. the phase identity (3.13) and $\operatorname{Re}(-e^{i(2s+1)\pi/2})=\sin(\pi s)$ for several non-integer $s>1$;
3. the asymptotic formula (2.2) at $s=4/3,3/2,7/3,5/2$ with several $t,a,x$, including the sign of $K_{s,t,a}$ and the predicted relative error decay;
4. the endpoint formulas (1.5) and $S_1(t)(z^2)=z^2+2t$;
5. the archived degree-four polynomial counterexample (1.6);
6. the order bound $1<\rho_s<2$.

The output ends with `ALL CHECKS PASSED`.
