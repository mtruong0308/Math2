# Non-preservation of real-zeroedness by non-integer fractional de Bruijn flows of the completed xi-function

## Abstract

Let $A=-\partial_z^2$ and let
$$H_0(z)=\frac18\,\xi\!\left(\frac12+\frac{iz}{2}\right)
      =\int_0^\infty \Phi(u)\cos(zu)\,du, \qquad z\in\mathbb C,$$
be the completed xi-function in the theta--Fourier normalization of archived Part VII. For real $s>0$ and $t\in\mathbb R$ define the fractional backward/forward flow
$$\mathcal H_s(t,z):=\int_0^\infty e^{t u^{2s}}\Phi(u)\cos(zu)\,du .$$
Thus $\mathcal H_1(t)=H_t$ is the classical de Bruijn flow, $\mathcal H_s(t)=e^{tA^s}H_0$ for $t>0$, and $\mathcal H_s(-t)=e^{-tA^s}H_0$ for $t>0$.

We prove that for **every non-integer real $s>0$ and every real $t\neq0$** the function $\mathcal H_s(t,\cdot)$ is entire of order at most $1$, has only finitely many real zeros, and has infinitely many non-real zeros. In particular $\mathcal H_s(t,\cdot)\notin\mathcal{LP}$ unconditionally. The proof gives the exact real-axis endpoint asymptotic
$$\mathcal H_s(t,x)
 =-\,t\,\Phi(0)\,\Gamma(2s+1)\,\sin(\pi s)\,|x|^{-(2s+1)}
 +O_{s,t}\!\left(|x|^{-(2s+1+\min(2,2s))}\right),\qquad |x|\to\infty,$$
with the explicit non-zero leading coefficient. Consequently, for every non-integer $s>0$, both the positive fractional de Bruijn flow $\mathcal H_s(t)=e^{tA^s}H_0$ ($t>0$) and the forward fractional heat semigroup $S_s(t)H_0=e^{-tA^s}H_0$ ($t>0$) destroy real-zeroedness for every positive time, independently of the Riemann hypothesis. At $s=1$ the classical de Bruijn criterion (archived Part VII) gives the opposite behaviour under RH, so the integer endpoint is genuinely exceptional.

No proof of RH is claimed or used in the main theorem. The report is self-contained apart from explicitly listed archived inputs and standard classical theorems.

---

## 1. Setting, archived input, and relation to prior work

### 1.1 Archived and classical facts used

The following facts are taken from archived Part VII of `results/riemann_hypothesis_findings.tex` (originally `.ultramath/smy3fiw8o/m5/report.md`); they are not re-proved here except where a sharpened auxiliary lemma is needed.

Define
$$\xi(s)=\frac12 s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s),$$
and, for $u\ge0$,
$$\Phi(u)=\sum_{n=1}^{\infty}\bigl(2\pi^2n^4e^{9u}-3\pi n^2e^{5u}\bigr)
          \exp\!\bigl(-\pi n^2e^{4u}\bigr). \tag{1.1}$$
Archived Part VII, Proposition 1.1, establishes:
- $\Phi(u)>0$ for every $u\ge0$;
- $H_0(z)=\int_0^\infty\Phi(u)\cos(zu)\,du=\frac18\xi(\frac12+\frac{iz}{2})$;
- $H_0$ is even, real on the real axis and entire of order at most $1$;
- $H_t(z)=\int_0^\infty e^{tu^2}\Phi(u)\cos(zu)\,du$ satisfies
  $\partial_tH_t=A H_t$, $H_t=e^{tA}H_0$, and RH is equivalent to $H_0$ having only real zeros.

Archived Part VII, (2.1), defines for $s>0$ and $t\in\mathbb R$
$$\mathcal H_s(t,z)=\int_0^\infty e^{t u^{2s}}\Phi(u)\cos(zu)\,du, \tag{1.2}$$
and proves that $\partial_t\mathcal H_s(t)=A^s\mathcal H_s(t)$,
$\mathcal H_s(0)=H_0$, with $\mathcal H_1(t)=H_t$; moreover
$S_s(t)=e^{-tA^s}$ is given on $H_0$ by
$$S_s(t)H_0(z)=\int_0^\infty e^{-t u^{2s}}\Phi(u)\cos(zu)\,du
 =\mathcal H_s(-t,z)\qquad(t\ge0). \tag{1.3}$$
Archived Part VII, Theorem 2.2, proves the Balakrishnan representation of
$A^sH_0$ for $0<s<1$ and shows that the Balakrishnan integral with the positive de Bruijn flow $H_t$ diverges at $z=0$ for every $s>0$. It does not determine the zero set of the finite-time flows (1.2), except for the classical order $s=1$.

The accepted report `smy578f5e/m2` treats the order-zero generator power $A^sH_0$ (the $t=0$ derivative of the flow) for non-integer $s>0$; it proves the real-axis asymptotic
$$A^sH_0(x)=-\Phi(0)\Gamma(2s+1)\sin(\pi s)|x|^{-(2s+1)}+O_s(|x|^{-(2s+2)}) \tag{1.4}$$
and, for every non-integer $s>0$, that $A^sH_0$ has only finitely many real zeros and infinitely many non-real zeros. It explicitly makes no claim for finite-time fractional flows $\mathcal H_s(t)$ or for the forward semigroup on the actual $H_0$. The accepted report `smy55x32g/m3` treats the forward fractional semigroup $S_s(t)$ applied to the model Gaussian $e^{-az^2}$, not to $H_0$ and not the positive flow $\mathcal H_s(t)$. Thus the finite-time flow theorem below is not a repetition of either archived result: the leading term in (1.5) is linear in $t$, but the assertion that the flow has non-real zeros for **every fixed** $t\neq0$ is a statement about the whole finite-time function $\mathcal H_s(t,\cdot)$, not about its $t$-derivative at $0$.

### 1.2 The question answered

The natural finite-time question left by Part VII and by the two follow-up reports is:

> For non-integer $s>0$, does the fractional de Bruijn flow
> $\mathcal H_s(t)$ preserve real-zeroedness of the actual function $H_0$
> at positive times $t>0$ (and what happens for the forward semigroup
> $\mathcal H_s(-t)=S_s(t)H_0$)?

Theorem 2.2 answers this completely for all non-integer $s>0$ and all $t\neq0$: the answer is always negative, unconditionally and with an explicit asymptotic constant.

We also use only standard classical results: Poisson summation for the theta function, Hadamard factorization of entire functions of finite order at most $1$, and the fact that every function in the Laguerre--Pólya class has only real zeros.

---

## 2. Main theorem and corollaries

### 2.1 Theta-kernel lemma

**Lemma 2.1 (evenness and strip analyticity of the theta kernel; rapid decay of $H_0$).**
Let $\Phi$ be given by (1.1). Then:

(a) $\Phi$ extends holomorphically to the horizontal strip
$$|\operatorname{Im} u|<\frac{\pi}{8},$$
is even: $\Phi(-u)=\Phi(u)$ for all $u$ in that strip, and all its derivatives decay super-exponentially along $\mathbb R$: for every $j,N\ge0$ there is $C_{j,N}<\infty$ such that
$$|\Phi^{(j)}(u)|\le C_{j,N}(1+|u|)^{-N}e^{-|u|/2},\qquad u\in\mathbb R. \tag{2.1}$$

(b) For every integer $N\ge1$ there exists $C_N<\infty$ such that
$$|H_0(x)|\le C_N |x|^{-N}\qquad(x\in\mathbb R,\ x\neq0). \tag{2.2}$$

### 2.2 The main theorem

**Theorem 2.2 (non-integer fractional de Bruijn flows destroy real-zeroedness).**
Let $s>0$ with $s\notin\mathbb Z$, and let $t\in\mathbb R\setminus\{0\}$. Define $\mathcal H_s(t,z)$ by (1.2), and put
$$\delta:=\min(2,2s)>0,\qquad
  K_{s,t}:=-t\,\Phi(0)\,\Gamma(2s+1)\,\sin(\pi s). \tag{2.3}$$
Then:

(i) $\mathcal H_s(t,\cdot)$ is entire, even, real on the real axis, of order at most $1$, and $\mathcal H_s(t,0)>0$.

(ii) As $|x|\to\infty$ along the real axis,
$$\mathcal H_s(t,x)=K_{s,t}\,|x|^{-(2s+1)}
   +O_{s,t}\!\left(|x|^{-(2s+1+\delta)}\right), \tag{2.4}$$
where $K_{s,t}\neq0$ because $t\neq0$, $\Phi(0)>0$, $\Gamma(2s+1)>0$ and $\sin(\pi s)\neq0$.

(iii) $\mathcal H_s(t,\cdot)$ has only finitely many real zeros and infinitely many non-real zeros. In particular,
$$\mathcal H_s(t,\cdot)\notin\mathcal{LP}. \tag{2.5}$$

All statements are unconditional; RH is not assumed.

### 2.3 Corollaries

**Corollary 2.3 (both flow directions on the actual $H_0$).**
Let $s>0$ be non-integer and let $T>0$.

(a) The positive fractional de Bruijn flow
$\mathcal H_s(T)=e^{TA^s}H_0$ has infinitely many non-real zeros and does not belong to $\mathcal{LP}$.

(b) The forward fractional heat semigroup $S_s(T)H_0=e^{-TA^s}H_0=\mathcal H_s(-T)$ has infinitely many non-real zeros and does not belong to $\mathcal{LP}$.

*Proof.* Apply Theorem 2.2 with $t=T$ and $t=-T$. $\square$

**Corollary 2.4 (contrast at the classical order).**
For $s=1$, archived Part VII proves that under RH every classical de Bruijn flow $H_T=\mathcal H_1(T)$ ($T>0$) has only real zeros and belongs to $\mathcal{LP}$. Thus, within the class of positive real orders, the universal failure of real-zero preservation for the actual $H_0$ holds for every non-integer $s>0$, while the classical integer order $s=1$ is a one-way real-zero endpoint under RH.

No assertion is made here for integer orders $s=m\ge2$.

**Corollary 2.5 (consistency with the archived generator-power asymptotic).**
For fixed $s>0$ non-integer and fixed $x$, as $t\to0$,
$$\mathcal H_s(t,x)=H_0(x)+t\,A^sH_0(x)+O_{x,s}(t^2),$$
and correspondingly the leading coefficient in (2.4) is $t$ times the archived coefficient in (1.4). The theorem strengthens this infinitesimal statement to a statement valid at every positive finite time in both directions.

---

## 3. Proofs

### 3.1 Proof of Lemma 2.1

#### 3.1.1 Analyticity in the strip and positivity

Write $u=\sigma+i\tau$ with $\sigma\in\mathbb R$ and $|\tau|\le\tau_0<\pi/8$. Then
$$\operatorname{Re}(e^{4u})=e^{4\sigma}\cos(4\tau)
 \ge e^{4\sigma}\cos(4\tau_0)>0.$$
Consequently
$$\left|\exp\!\bigl(-\pi n^2e^{4u}\bigr)\right|
 =\exp\!\bigl(-\pi n^2\operatorname{Re}e^{4u}\bigr)
 \le \exp\!\bigl(-\pi n^2e^{4\sigma}\cos(4\tau_0)\bigr).$$
On any compact subset of the strip $|\tau|\le\tau_0$, the factors
$|2\pi^2n^4e^{9u}-3\pi n^2e^{5u}|$ are bounded by a polynomial in $n$ times a constant, while the exponential factor decays super-exponentially in $n$.
Hence the series (1.1) and all its termwise derivatives converge uniformly on compact subsets of $|\operatorname{Im}u|<\pi/8$. In particular $\Phi$ is holomorphic there and smooth on $\mathbb R$. For real $u\ge0$, positivity of every summand was proved in archived Proposition 1.1.

For real $u\to+\infty$, the series also gives the bound
$$0<\Phi(u)\le C_0 e^{9u}e^{-\pi e^{4u}}\qquad(u\ge0), \tag{3.1}$$
used in archived Part VII (and obtained by keeping the $n=1$ exponential and summing the polynomial prefactors against $e^{-\pi n^2e^{4u}}\le e^{-\pi n^2}$ for $u\ge0$).

#### 3.1.2 Evenness of $\Phi$

For $x>0$ put
$$S_j(x):=\sum_{n=1}^{\infty}n^j e^{-\pi n^2x}\qquad(j=0,2,4,\ldots).$$
The theta identity (Poisson summation)
$$\sum_{n\in\mathbb Z}e^{-\pi n^2x}=x^{-1/2}\sum_{n\in\mathbb Z}e^{-\pi n^2/x}\qquad(x>0)$$
gives
$$S_0(x)=\frac{x^{-1/2}-1}{2}+x^{-1/2}S_0(1/x). \tag{3.2}$$
Differentiating (3.2) twice (termwise differentiation is justified by absolute convergence on $x>0$) and using
$$S_0'(x)=-\pi S_2(x),\qquad S_0''(x)=\pi^2 S_4(x), \tag{3.3}$$
one obtains after collecting the $S_0(1/x)$ terms that
$$3x^{5/4}S_0'(x)+2x^{9/4}S_0''(x)
 =\frac{3x\,S_0'(1/x)+2\,S_0''(1/x)}{x^{9/4}}. \tag{3.4}$$
Indeed, from (3.2),
$$S_0'(x)=-\frac{1}{4x^{3/2}}-\frac{S_0(1/x)}{2x^{3/2}}-\frac{S_0'(1/x)}{x^{5/2}},$$
$$S_0''(x)=\frac{3}{8x^{5/2}}+\frac{3S_0(1/x)}{4x^{5/2}}
          +\frac{3S_0'(1/x)}{x^{7/2}}+\frac{S_0''(1/x)}{x^{9/2}},$$
and substituting into the left side of (3.4) cancels the $S_0(1/x)$ and constant terms.

Now let $x=e^{4u}$. Since $e^{9u}=x^{9/4}$, $e^{5u}=x^{5/4}$ and $e^{-\pi n^2e^{4u}}=e^{-\pi n^2x}$,
$$\Phi(u)=2\pi^2x^{9/4}S_4(x)-3\pi x^{5/4}S_2(x)
 =3x^{5/4}S_0'(x)+2x^{9/4}S_0''(x),$$
where (3.3) was used in the second equality. By (3.4) and (3.3) again,
$$\Phi(u)
 =\frac{3x(-\pi S_2(1/x))+2\pi^2S_4(1/x)}{x^{9/4}}
 =-3\pi x^{-5/4}S_2(1/x)+2\pi^2x^{-9/4}S_4(1/x). \tag{3.5}$$
On the other hand, for $-u$ we have $e^{4(-u)}=x^{-1}$ and $e^{9(-u)}=x^{-9/4}$, $e^{5(-u)}=x^{-5/4}$, so the definition (1.1) gives
$$\Phi(-u)=2\pi^2x^{-9/4}S_4(1/x)-3\pi x^{-5/4}S_2(1/x). \tag{3.6}$$
Comparing (3.5) and (3.6) yields $\Phi(u)=\Phi(-u)$ for every real $u$. Both sides are holomorphic in the strip $|\operatorname{Im}u|<\pi/8$, and the real axis is contained in that strip, so the identity theorem gives evenness throughout the strip.

Since $\Phi$ is even, all odd derivatives $\Phi^{(2k+1)}(0)$ vanish. Together with (3.1) and evenness, this gives (2.1) for every $j,N$: the decay at $+\infty$ follows by differentiating the convergent series, and at $-\infty$ from evenness/parity.

#### 3.1.3 Rapid decay of $H_0$

Let $x\in\mathbb R\setminus\{0\}$ and first suppose $x>0$. For any even $C^\infty$ function $\Psi$ on $\mathbb R$ decaying rapidly at $+\infty$,
$$\int_0^\infty\Psi(u)\cos(xu)\,du
 =-\frac1{x^2}\int_0^\infty\Psi''(u)\cos(xu)\,du. \tag{3.7}$$
Indeed, integrating by parts once gives
$\int_0^\infty\Psi\cos(xu)\,du=-\frac1x\int_0^\infty\Psi'\sin(xu)\,du$ (the boundary term vanishes at $0$ and at $\infty$), and integrating by parts again gives
$$\int_0^\infty\Psi'(u)\sin(xu)\,du
 =\frac{\Psi'(0)}{x}+\frac1x\int_0^\infty\Psi''(u)\cos(xu)\,du
 =\frac1x\int_0^\infty\Psi''(u)\cos(xu)\,du,$$
because $\Psi'(0)=0$ for even $\Psi$.

Start with $\Psi=\Phi$ (even by Lemma 2.1) and iterate (3.7) $k$ times. Since $\Phi^{(2j)}$ is even for every $j$, we obtain
$$H_0(x)=(-1)^k x^{-2k}\int_0^\infty\Phi^{(2k)}(u)\cos(xu)\,du . \tag{3.8}$$
By (2.1), $\int_0^\infty|\Phi^{(2k)}(u)|\,du<\infty$, so
$$|H_0(x)|\le x^{-2k}\int_0^\infty|\Phi^{(2k)}(u)|\,du.$$
Given $N\ge1$, choose $k$ with $2k\ge N$; since $H_0$ is even, this proves (2.2) for all $x\neq0$. $\square$

### 3.2 A rotated Watson lemma with a Hölder remainder

We need the following elementary variant of the complex Watson lemma from archived `smy578f5e/m2` (Lemma 3.1), where the hypothesis $F(u)=c+O(u)$ is relaxed to $F(u)=c+O(|u|^\delta)$. The proof is included for completeness.

**Lemma 3.1.** Let $\alpha>0$, $\delta>0$, $v_0\in(0,\pi/8)$ and
$S_{v_0}=\{u\in\mathbb C:\operatorname{Re}u\ge0,\ |\operatorname{Im}u|\le v_0\}$.
Suppose $F$ is holomorphic in $\operatorname{Re}u>0$, $|\operatorname{Im}u|<v_0$, continuous at $0$ with $F(0)=c$, satisfies
$$F(u)=c+O(|u|^\delta)\qquad(u\to0,\ u\in S_{v_0}), \tag{3.9}$$
and for some $C,c_0>0$
$$|F(u)|\le C\exp\!\bigl(9\operatorname{Re}u-\pi c_0e^{4\operatorname{Re}u}\bigr),
 \qquad u\in S_{v_0}. \tag{3.10}$$
Then for real $x\to+\infty$,
$$\int_0^\infty u^\alpha F(u)e^{ixu}\,du
 =c\,\Gamma(\alpha+1)e^{i(\alpha+1)\pi/2}x^{-(\alpha+1)}
 +O\!\left(x^{-(\alpha+1+\delta)}\right). \tag{3.11}$$

*Proof.* Fix $\theta\in(0,\pi/2)$ so small that $R_0:=v_0/\sin\theta$ is at our disposal, and consider the closed sectorial contour bounded by the real segment $[\varepsilon,R]$, the ray $u=re^{i\theta}$ ($\varepsilon\le r\le R$), the horizontal segment from $R_0e^{i\theta}$ to $R+iv_0$, a vertical closing segment, and small/large arcs. On the large vertical piece, the super-exponential decay (3.10) gives $O(e^{-c'R^2})$, while $|e^{ixu}|\le1$; the small arc around $0$ contributes $O(\varepsilon^{\alpha+1})\to0$ because $\alpha>-1$ and $F$ is bounded near $0$. The horizontal piece contributes $O(e^{-xv_0})$, since there $\operatorname{Im}u=v_0$ and $|e^{ixu}|=e^{-xv_0}$. Cauchy's theorem therefore gives
$$\int_0^\infty u^\alpha F(u)e^{ixu}\,du
 =e^{i(\alpha+1)\theta}\int_0^{R_0}r^\alpha F(re^{i\theta})e^{-\lambda r}\,dr
 +O(e^{-xv_0}), \tag{3.12}$$
with $\lambda:=-ixe^{i\theta}=xe^{i(\theta-\pi/2)}$ satisfying $|\lambda|=x$ and $\operatorname{Re}\lambda=x\sin\theta>0$. Using (3.9),
$$F(re^{i\theta})=c+O(r^\delta)$$
uniformly for $0\le r\le R_0$. The main term gives, after extending the integral to $\infty$ (the tail is exponentially small),
$$e^{i(\alpha+1)\theta}c\int_0^\infty r^\alpha e^{-\lambda r}\,dr
 =e^{i(\alpha+1)\theta}c\,\Gamma(\alpha+1)\lambda^{-(\alpha+1)}
 =c\,\Gamma(\alpha+1)e^{i(\alpha+1)\pi/2}x^{-(\alpha+1)}.$$
The error is bounded by a constant times
$$\int_0^{R_0}r^{\alpha+\delta}e^{-x\sin\theta\,r}\,dr
 \le \Gamma(\alpha+\delta+1)(x\sin\theta)^{-(\alpha+\delta+1)}
 =O\!\left(x^{-(\alpha+1+\delta)}\right).$$
This proves (3.11). $\square$

### 3.3 Proof of Theorem 2.2(ii): endpoint asymptotic

Fix $s>0$ with $s\notin\mathbb Z$ and $t\neq0$, and put
$G(u):=(e^{t u^{2s}}-1)\Phi(u)$. For $u\neq0$ in the slit plane $|\arg u|<\pi$ define
$$\widetilde G(u):=\frac{e^{t u^{2s}}-1}{u^{2s}}\,\Phi(u), \tag{3.13}$$
and set $\widetilde G(0):=t\Phi(0)$. Since
$$h(w):=\frac{e^{tw}-1}{w}=\sum_{k=1}^{\infty}\frac{t^k}{k!}w^{k-1}
 \qquad(w\in\mathbb C,\ h(0)=t)$$
is entire, and $u^{2s}$ is holomorphic on $|\arg u|<\pi$, the function $\widetilde G$ is holomorphic in the right half-strip minus $0$ and extends holomorphically/continuously at $0$ with $\widetilde G(0)=t\Phi(0)$. Because $\Phi$ is even and holomorphic near $0$, $\Phi(u)=\Phi(0)+O(u^2)$; also $h(u^{2s})=t+O(|u|^{2s})$. Hence, with $\delta=\min(2,2s)>0$,
$$\widetilde G(u)=t\Phi(0)+O(|u|^\delta)\qquad(u\to0). \tag{3.14}$$

We claim that $\widetilde G$ satisfies the strip bound (3.10) on $S_{v_0}$ for some $v_0>0$. From the elementary inequality $|e^w-1|\le |w|e^{|w|}$ we get
$$|\widetilde G(u)|\le |t|\,e^{|t|\,|u|^{2s}}\,|\Phi(u)|.$$
On $S_{v_0}$ we have $|u|\le\operatorname{Re}u+|{\rm Im}\,u|\le\operatorname{Re}u+v_0$, so
$|t|\,|u|^{2s}\le C_{t,s,v_0}(1+\operatorname{Re}u)^{2s}$.
Since an exponential dominates every fixed power, there is a constant $C'$ such that
$$|t|\,|u|^{2s}\le \frac{\pi c_0}{2}e^{4\operatorname{Re}u}+C',\qquad u\in S_{v_0},$$
where $c_0=c_0(v_0)>0$ is the constant in the archived strip bound for $\Phi$. Absorbing $e^{C'}$ into a constant yields (3.10).

Therefore Lemma 3.1 applies with
$$\alpha:=2s,\qquad F:=\widetilde G,\qquad c=t\Phi(0). \tag{3.15}$$
For $x>0$,
$$\begin{aligned}
\int_0^\infty \bigl(e^{t u^{2s}}-1\bigr)\Phi(u)\cos(xu)\,du
 &=\operatorname{Re}\int_0^\infty u^{2s}\widetilde G(u)e^{ixu}\,du\\
 &=t\Phi(0)\Gamma(2s+1)\,
   \operatorname{Re}\!\left(e^{i(2s+1)\pi/2}\right)x^{-(2s+1)}
   +O\!\left(x^{-(2s+1+\delta)}\right).
\end{aligned}$$
Now
$$\operatorname{Re}\!\left(e^{i(2s+1)\pi/2}\right)
 =\cos\!\left(\pi s+\frac{\pi}{2}\right)=-\sin(\pi s),$$
so
$$\int_0^\infty \bigl(e^{t u^{2s}}-1\bigr)\Phi(u)\cos(xu)\,du
 =-t\Phi(0)\Gamma(2s+1)\sin(\pi s)x^{-(2s+1)}
 +O\!\left(x^{-(2s+1+\delta)}\right). \tag{3.16}$$
Since
$$\mathcal H_s(t,x)=H_0(x)+\int_0^\infty \bigl(e^{t u^{2s}}-1\bigr)\Phi(u)\cos(xu)\,du,$$
and $H_0(x)=O(x^{-N})$ for every $N$ by Lemma 2.1(b), we may absorb $H_0(x)$ into the error and obtain (2.4) for $x\to+\infty$. As $\mathcal H_s(t,z)$ is even in $z$, the same formula holds with $x$ replaced by $|x|$ as $|x|\to\infty$. Finally, $s\notin\mathbb Z$ gives $\sin(\pi s)\neq0$, and $t\neq0$, $\Phi(0)>0$, $\Gamma(2s+1)>0$, so $K_{s,t}\neq0$. This proves (ii).

### 3.4 Proof of Theorem 2.2(i): entireness, growth order and positivity

Entireness: for $z\in\mathbb C$ with $|z|\le R$ we have
$|\cos(zu)|\le e^{Ru}$; by (3.1) and the fact that
$e^{t u^{2s}}\le C_{t,s}e^{(\pi/2)e^{4u}}$ for all $u\ge0$ (for both signs of $t$), the integrand is dominated by an integrable function independent of $z$. Thus the integral (1.2) converges absolutely and uniformly on compact $z$-sets and defines an entire function. It is even and real on the real axis by the cosine factor, and
$$\mathcal H_s(t,0)=\int_0^\infty e^{t u^{2s}}\Phi(u)\,du>0$$
because $\Phi>0$ and the exponential is positive.

For the order bound, let $z\in\mathbb C$ and $y=|\operatorname{Im}z|$. Using (3.1),
$$|\mathcal H_s(t,z)|
 \le C_{t,s}C_0\int_0^\infty
 \exp\!\left((y+9)u-\frac{\pi}{2}e^{4u}\right)du. \tag{3.17}$$
Put $A:=y+9>0$ and $v=e^{4u}$, so $du=dv/(4v)$. Then
$$\int_0^\infty e^{Au-(\pi/2)e^{4u}}\,du
 =\frac14\int_1^\infty v^{A/4-1}e^{-(\pi/2)v}\,dv
 \le\frac14\,\Gamma\!\left(\frac A4\right)\left(\frac{\pi}{2}\right)^{-A/4}. \tag{3.18}$$
By Stirling's bound, $\Gamma(s)\le C s^{s-1/2}e^{-s}$ for $s\ge1$, hence the right-hand side is at most
$\exp(C_1(A+1)\log(2+A))$. Therefore
$$|\mathcal H_s(t,z)|\le \exp\!\bigl(C_2(1+|z|)\log(2+|z|)\bigr),\qquad z\in\mathbb C, \tag{3.19}$$
for constants depending only on $s,t$. Thus the entire order of $\mathcal H_s(t,\cdot)$ is at most $1$. This proves (i).

### 3.5 Proof of Theorem 2.2(iii): real and non-real zeros

**Finitely many real zeros.** By (2.4) and $K_{s,t}\neq0$, there exists $R>0$ such that
$$|\mathcal H_s(t,x)|\ge \frac{|K_{s,t}|}{2}|x|^{-(2s+1)}>0,
 \qquad |x|\ge R. \tag{3.20}$$
Hence every real zero lies in $[-R,R]$. Since $\mathcal H_s(t,\cdot)$ is real analytic on $\mathbb R$ and not identically zero (as $\mathcal H_s(t,0)>0$), it cannot have infinitely many zeros in the compact interval $[-R,R]$. Thus there are only finitely many real zeros.

**Infinitely many non-real zeros.** Suppose for contradiction that $\mathcal H_s(t,\cdot)$ has only finitely many zeros in $\mathbb C$ (counted with multiplicity); this includes in particular the case in which all zeros are real. Since $\mathcal H_s(t,\cdot)$ is entire of order at most $1$, Hadamard's factorization theorem for entire functions of finite order with finitely many zeros gives
$$\mathcal H_s(t,z)=e^{az+b}P(z), \tag{3.21}$$
where $a,b\in\mathbb C$ and $P$ is a non-zero polynomial (of degree equal to the number of zeros, counted with multiplicity). For real $x$,
$$\bigl|\mathcal H_s(t,x)\bigr|
 =e^{\operatorname{Re}(a)x+\operatorname{Re}(b)}|P(x)|. \tag{3.22}$$
If $m:=\deg P\ge0$, then $|P(x)|\sim |c_P|\,|x|^m$ as $|x|\to\infty$ with $c_P\neq0$. Comparing (3.22) with (2.4):

- If $\operatorname{Re}a>0$, then $|\mathcal H_s(t,x)|\to\infty$ as $x\to+\infty$, contradicting (2.4).
- If $\operatorname{Re}a<0$, then $|x|^{2s+1}|\mathcal H_s(t,x)|\to0$ as $x\to+\infty$ (exponential decay beats every power), contradicting the non-zero limit $|K_{s,t}|$ implied by (2.4).
- If $\operatorname{Re}a=0$, then $|x|^{2s+1}|\mathcal H_s(t,x)|$ grows like a positive constant times $|x|^{m+2s+1}\to\infty$ as $|x|\to\infty$ (since $m\ge0$ and $2s+1>1$), again contradicting (2.4).

All cases are impossible. Hence $\mathcal H_s(t,\cdot)$ has infinitely many zeros in $\mathbb C$. Since it has only finitely many real zeros, infinitely many of its zeros are non-real. Therefore it is not in $\mathcal{LP}$. This proves (iii) and Theorem 2.2. $\square$

---

## 4. Relation to archived and accepted material; what is new

**Archived/accepted input (not re-proved).**
1. Archived Part VII (`results/riemann_hypothesis_findings.tex`, `.ultramath/smy3fiw8o/m5/report.md`): definitions of $\xi,\Phi,H_0,H_t,\mathcal H_s(t),S_s(t)$; positivity of $\Phi$ on $[0,\infty)$; theta--Fourier representation; $H_0$ order at most $1$; the de Bruijn flow and its RH equivalence at $s=1$; the Balakrishnan representation and divergence results. This report uses these as inputs.
2. Accepted `smy578f5e/m2`: the endpoint asymptotic (1.4) for the generator power $A^sH_0$ and its zero dichotomy at $t=0$. We use the general methodology of its rotated Watson lemma (Lemma 3.1 there), generalized here to a Hölder remainder in Lemma 3.1 above. We do not reprove its Balakrishnan representation or its $t=0$ theorem.
3. Accepted `smy55x32g/m3`: forward fractional heat semigroups $S_s(t)=e^{-tA^s}$ applied to the model Gaussian $e^{-az^2}$. It does not treat the actual $H_0$ or the positive flow $\mathcal H_s(t)$ and is not duplicated here.

**New content of this report.**
1. The theta-kernel symmetry $\Phi(-u)=\Phi(u)$ and strip analyticity (Lemma 2.1(a)), with the elementary proof via Poisson summation and the theta identity; and the rapid decay $H_0(x)=O(x^{-N})$ for all $N$ (Lemma 2.1(b)).
2. The rotated Watson lemma with a general Hölder remainder exponent $\delta>0$ (Lemma 3.1), needed because for $0<s<1/2$ the quotient $\widetilde G$ has remainder $O(|u|^{2s})$ rather than $O(u)$.
3. **Theorem 2.2:** for every non-integer $s>0$ and every $t\neq0$, the finite-time fractional flow $\mathcal H_s(t)$ is entire of order at most $1$ and has the exact endpoint asymptotic (2.4) with explicit non-zero coefficient $-t\Phi(0)\Gamma(2s+1)\sin(\pi s)$, hence has only finitely many real zeros and infinitely many non-real zeros. This is new relative to the archived $t=0$ generator-power theorem and relative to the model-Gaussian forward-semigroup theorem.
4. **Corollaries 2.3--2.5:** both positive and negative (forward semigroup) finite-time flows acting on the actual $H_0$ fail the Laguerre--Pólya class for every non-integer $s>0$; this failure is unconditional and does not depend on RH; the integer order $s=1$ is contrasted with the archived de Bruijn criterion.

---

## 5. Scope, limitations, and what is not claimed

- **No proof of RH.** The main theorem is unconditional analysis of the completed xi-function's theta kernel. RH appears only in the contrast statement of Corollary 2.4, where it is an explicit hypothesis quoting archived de Bruijn equivalence.
- **Orders covered.** The theorem covers every non-integer real $s>0$ and every $t\neq0$ (both signs). It does not treat $t=0$ (which is $H_0$ itself; under RH $H_0\in\mathcal{LP}$), nor positive integer orders $s=m\ge1$. For $s=1$ the classical de Bruijn theorem applies; integer orders $m\ge2$ are left open.
- **Other operators.** No claim is made for forward fractional semigroups of the model Gaussian (already treated in `smy55x32g/m3`), for negative/complex generator orders $s<0$ or $\operatorname{Im}s\neq0$, or for fractional Caputo time flows of the actual $H_0$ (Open Point 1 of archived Part VII).
- **Location and multiplicity.** The theorem proves existence of infinitely many non-real zeros and gives an explicit real-axis asymptotic, but does not locate the non-real zeros nor prove they are simple. In particular it makes no arithmetic statement about the zeros of $\xi$ or about the de Bruijn--Newman constant.
- **Numerics.** The numerical checks in Section 6 corroborate the exact coefficient, the sign, the evenness identity and one non-real zero; they are not used as a substitute for any analytic proof.
- **Priority.** No literature-priority claim is made.

---

## 6. Deterministic numerical verification

The script `verify.py` (saved output in `verify_output.txt`) uses `mpmath` at 45--50 decimal digits and checks, deterministically:

1. the convergence of the defining series for $\Phi(0)$ and $\Phi(0)>0$ (numerically $\Phi(0)=0.446696900467\ldots$);
2. the evenness identity $\Phi(u)=\Phi(-u)$ at several positive arguments;
3. the archived normalization $H_0(0)=\xi(1/2)/8=\int_0^\infty\Phi(u)\,du$;
4. the rapid decay of $H_0$ along the real axis by comparison with the zeta representation and decay of $|H_0(x)|x^4$;
5. the phase identity $\operatorname{Re}(e^{i(2s+1)\pi/2})=-\sin(\pi s)$ used in (3.16) for several non-integer $s$;
6. the asymptotic formula (2.4) for $s=\frac14,\frac12,\frac34,\frac54,\frac32,\frac73$ and both signs of $t$ (so both the positive and the forward flow directions), at two large real arguments: the sign agrees with $K_{s,t}$, the relative error decreases, and the contribution of $H_0$ to the tail is negligible;
7. the existence of a non-real zero of $\mathcal H_{1/2}(1,\cdot)$: the script verifies $|z|\approx 36.53+10.75\,i$ satisfies $|\mathcal H_{1/2}(1,z)|<10^{-40}$ (with evenness/conjugacy symmetries), and also verifies a real zero near $x\approx23.183$ by evaluation;
8. the fact that $\sin(\pi s)=0$ at the excluded integer orders $s=1,2$, so the leading coefficient (2.3) vanishes precisely at integers.

The output ends with the line `ALL CHECKS PASSED`.
