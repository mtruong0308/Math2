# Non-real zeros of the integer-order ($s=2$) fractional de Bruijn flow of the completed xi-function

## Abstract

Let $A=-\partial_z^2$ and let
$$H_0(z)=\frac18\,\xi\!\left(\frac12+\frac{iz}{2}\right)
      =\int_0^\infty \Phi(u)\cos(zu)\,du$$
be the completed xi-function in the theta--Fourier normalization of archived Part VII. For an integer $m\ge 1$ and real $t$, put
$$\mathcal H_m(t,z):=\int_0^\infty e^{t u^{2m}}\Phi(u)\cos(zu)\,du.$$
Then $\mathcal H_1(t)=H_t$ is the classical de Bruijn flow, while
$\mathcal H_m(t)=e^{tA^m}H_0$.

The accepted report `smy58ipnt/m1` proved that every non-integer real order $s>0$ destroys real-zeroedness for every finite time $t\ne0$, but its leading endpoint coefficient contains the factor $\sin(\pi s)$ and therefore vanishes at every integer order. It explicitly left $s=m\ge2$ open. We settle one sharp point in that open range:

> **Main theorem.** The entire function $\mathcal H_2(155,\cdot)$ has at least one non-real zero and hence is not in the Laguerre--Pólya class $\mathcal{LP}$.

The proof is unconditional. At integer order $s=2$, the fractional endpoint singularity disappears: $u\mapsto e^{t u^4}\Phi(u)$ is an even Schwartz function, so $\mathcal H_2(t,x)$ decays faster than every power on the real axis. This forces infinitely many zeros in $\mathbb C$, but does not by itself decide whether they are real. The decisive obstruction is a fourth-cumulant inequality that is necessary if all zeros are real: writing
$$J_k:=\int_{\mathbb R}u^{2k}e^{155u^4}\Phi(u)\,du,$$
one must have $J_0J_2-3J_1^2<0$. Outward-rounded interval arithmetic certifies instead
$$J_0J_2-3J_1^2>5.9\times10^{-4}>0,$$
so an all-real zero set is impossible. Combined with the rapid-decay elimination of finitely many zeros, this yields a non-real zero.

We also record an elementary sharp critical-time corollary for the universal polynomial test at order $s=2$: the positive integer-order flow acting on $P(z)=(z^2-1)(z^2-4)$ remains hyperbolic for $0\le t<3/32$, acquires double real roots $\pm\sqrt{5/2}$ at $t=3/32$, and has no real zeros for $t>3/32$.

No proof of the Riemann hypothesis is claimed or used.

---

## 1. Setting and archived inputs

Define
$$\xi(s)=\frac12 s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s),\qquad
\Phi(u)=\sum_{n=1}^{\infty}\bigl(2\pi^2n^4e^{9u}-3\pi n^2e^{5u}\bigr)
          \exp\!\bigl(-\pi n^2e^{4u}\bigr). \tag{1.1}$$

The following facts are archived inputs, not re-proved here.

1. **Archived Part VII**, Proposition 1.1 and Section 2:
   - $\Phi(u)>0$ for every $u\ge0$;
   - $H_0(z)=\int_0^\infty\Phi(u)\cos(zu)\,du=\frac18\xi(\frac12+\frac{iz}{2})$ is even, entire of order at most $1$, real on $\mathbb R$, and $H_0(0)>0$;
   - with $A=-\partial_z^2$, the flow $H_t=\int_0^\infty e^{tu^2}\Phi(u)\cos(zu)\,du$ satisfies $\partial_tH_t=AH_t$ and $H_t=e^{tA}H_0$;
   - RH is equivalent to all zeros of $H_0$ being real.
2. **Accepted `smy58ipnt/m1`, Lemma 2.1:** $\Phi(-u)=\Phi(u)$ for real $u$ (in fact in the strip $|\operatorname{Im}u|<\pi/8$), all derivatives of $\Phi$ are rapidly decaying on $\mathbb R$, and $H_0(x)=O(|x|^{-N})$ for every $N\ge1$.
3. **Accepted `smy58ipnt/m1`, Theorem 2.2:** for every non-integer real $s>0$ and every $t\ne0$, the finite-time flow
   $\mathcal H_s(t,z)=\int_0^\infty e^{tu^{2s}}\Phi(u)\cos(zu)\,du$ has infinitely many non-real zeros. Its real-axis coefficient is proportional to $\sin(\pi s)$ and hence vanishes at integers, leaving $s=m\ge2$ undecided.
4. **Classical Hadamard factorization:** an entire function of order at most $1$ with finitely many zeros has the form $e^{az+b}P(z)$ with $P$ a polynomial; with infinitely many zeros, genus at most $1$ canonical factorization applies.
5. Every function in $\mathcal{LP}$ has only real zeros.

For each integer $m\ge1$ we set
$$\mathcal H_m(t,z):=\int_0^\infty e^{tu^{2m}}\Phi(u)\cos(zu)\,du,\qquad t\in\mathbb R. \tag{1.2}$$
This is the integer-order member of the family $\mathcal H_s$ from archived Part VII and `smy58ipnt/m1`. In particular, $\mathcal H_1(t)=H_t$.

---

## 2. Main theorem and corollaries

**Theorem 2.1 (integer order $s=2$ obstruction at $t=155$).**
Let
$$\mathcal H_2(155,z)=\int_0^\infty e^{155u^4}\Phi(u)\cos(zu)\,du.$$
Then:

(i) $\mathcal H_2(155,\cdot)$ is entire, even, real on $\mathbb R$, positive at $0$, and of order at most $1$.

(ii) For every $N\ge1$,
$$\mathcal H_2(155,x)=O(|x|^{-N})\qquad(|x|\to\infty,\ x\in\mathbb R). \tag{2.1}$$

(iii) $\mathcal H_2(155,\cdot)$ has infinitely many zeros in $\mathbb C$ and
$$J_0J_2-3J_1^2>0,
\qquad J_k:=\int_{\mathbb R}u^{2k}e^{155u^4}\Phi(u)\,du. \tag{2.2}$$

(iv) $\mathcal H_2(155,\cdot)$ has at least one non-real zero. In particular,
$$\mathcal H_2(155,\cdot)\notin\mathcal{LP}. \tag{2.3}$$

All statements are unconditional.

**Corollary 2.2 (sharp polynomial critical time at $s=2$).**
Let $P(z)=(z^2-1)(z^2-4)=z^4-5z^2+4$. For the integer-order positive flow $\mathcal H_2(t)=e^{tA^2}$, its action on polynomials is
$$\mathcal H_2(t)P(z)=P(z)+tP^{(4)}(z)=z^4-5z^2+4+24t. \tag{2.4}$$
Consequently:

(a) for $0\le t<3/32$, $\mathcal H_2(t)P$ has four distinct real zeros;

(b) at $t_c=3/32$,
$$\mathcal H_2(3/32)P(z)=\left(z^2-\frac52\right)^2, \tag{2.5}$$
which has double real zeros at $z=\pm\sqrt{5/2}$;

(c) for every $t>3/32$, $\mathcal H_2(t)P$ has no real zeros.

Thus $t_c=3/32$ is the exact loss-of-hyperbolicity time for this quartic under the positive order-$2$ flow.

---

## 3. Proofs

### 3.1 Integer-order Schwartz decay and elimination of finite zero sets

Fix $m\ge1$ and $t\in\mathbb R$, and put
$$F_{m,t}(u):=e^{tu^{2m}}\Phi(u). \tag{3.1}$$
For $u\ge0$, archived Part VII gives
$$0<\Phi(u)\le C_0e^{9u}e^{-\pi e^{4u}}. \tag{3.2}$$
By evenness of $\Phi$, the same double-exponential decay holds for $u\to-\infty$. Since an exponential dominates every fixed power, for each fixed $t,m$ there are constants $C'_{t,m},C_{t,m}<\infty$ such that
$$e^{tu^{2m}}\le C'_{t,m}e^{(\pi/2)e^{4u}}\quad(u\ge0),\qquad
0<F_{m,t}(u)\le C_{t,m}e^{9u}e^{-(\pi/2)e^{4u}}\quad(u\ge0), \tag{3.3}$$
and analogously for $u\le0$ using evenness. Termwise differentiation of the defining series shows that the same double-exponential bound, multiplied by a polynomial, holds for every derivative of $\Phi$; hence
$$F_{m,t}\in\mathcal S(\mathbb R) \tag{3.4}$$
is even and rapidly decreasing on all of $\mathbb R$.

Define
$$\mathcal H_m(t,z):=\int_0^\infty F_{m,t}(u)\cos(zu)\,du. \tag{3.5}$$
For $z\in\mathbb C$ with $y=|\operatorname{Im}z|$, we have $|\cos(zu)|\le e^{yu}$. Uniform convergence on compact $z$-sets follows from (3.3), and differentiation under the integral sign shows that $\mathcal H_m(t,\cdot)$ is entire. Since $F_{m,t}$ is even and real, $\mathcal H_m(t,\cdot)$ is even and real on the real axis, and
$$\mathcal H_m(t,0)=\int_0^\infty F_{m,t}(u)\,du>0. \tag{3.6}$$

For the order bound, (3.3) gives
$$|\mathcal H_m(t,z)|
 \le C_{t,m}\int_0^\infty
 e^{(y+9)u-(\pi/2)e^{4u}}\,du. \tag{3.7}$$
With $v=e^{4u}$, the integral equals
$$\frac14\int_1^\infty v^{(y+9)/4-1}e^{-(\pi/2)v}\,dv
 \le\frac14\Gamma\!\left(\frac{y+9}{4}\right)\left(\frac{\pi}{2}\right)^{-(y+9)/4}. \tag{3.8}$$
Stirling's formula bounds this by $\exp(C(1+|z|)\log(2+|z|))$; therefore the entire order is at most $1$.

Next, because $F_{m,t}$ is even and $C^\infty$ on $\mathbb R$, all its odd derivatives vanish at $0$:
$$F_{m,t}^{(2j-1)}(0)=0\qquad(j\ge1). \tag{3.9}$$
Integration by parts in $\int_0^\infty F_{m,t}(u)\cos(xu)\,du$ (twice at a time) has no boundary contribution at $0$ by (3.9) and no boundary contribution at $\infty$ by (3.4). After $N$ integrations one obtains
$$\mathcal H_m(t,x)=O(|x|^{-N})\qquad(x\to\pm\infty) \tag{3.10}$$
for every $N\ge1$. This proves assertion (ii) of Theorem 2.1 for $m=2,t=155$.

We now record a general consequence used below.

**Lemma 3.1 (no finite zero set).** Let $m\ge1$ and $t\in\mathbb R$. The entire function $\mathcal H_m(t,\cdot)$ cannot have only finitely many zeros in $\mathbb C$.

*Proof.* Suppose it has finitely many zeros. Since its order is at most $1$, Hadamard factorization gives
$$\mathcal H_m(t,z)=e^{az+b}P(z) \tag{3.11}$$
with $a,b\in\mathbb C$ and a nonzero polynomial $P$. For real $x$,
$$|\mathcal H_m(t,x)|=e^{(\operatorname{Re}a)x+\operatorname{Re}b}|P(x)|. \tag{3.12}$$
If $\operatorname{Re}a\ne0$, one of the two real directions grows exponentially, contradicting (3.10). Hence $\operatorname{Re}a=0$, and then (3.12) forces $|\mathcal H_m(t,x)|=e^{\operatorname{Re}b}|P(x)|$. A nonzero polynomial does not tend to $0$ as $|x|\to\infty$, contradicting (3.10) with $N=1$. $\square$

In particular, $\mathcal H_2(155,\cdot)$ has infinitely many zeros, proving the first part of assertion (iii).

### 3.2 The canonical-product fourth-cumulant obstruction

Suppose now that $f(z)=\mathcal H_2(155,z)$ has **all** its zeros real. Since $f(0)>0$, zero is not a zero of $f$; since $f$ is even, its positive zeros can be listed with multiplicity as
$$0<x_1\le x_2\le\cdots\to\infty,$$
and the full zero multiset is $\{\pm x_n\}$. The order of $f$ is at most $1$, hence the exponent of convergence is at most $1$ and in particular
$$\sum_{n=1}^\infty x_n^{-2}<\infty. \tag{3.13}$$
Hadamard's factorization theorem of genus at most $1$, pairing the factors at $x_n$ and $-x_n$, gives
$$f(z)=e^{az+b}\prod_{n=1}^\infty E_1\!\left(\frac{z}{x_n}\right)
       E_1\!\left(-\frac{z}{x_n}\right)
     =e^{az+b}\prod_{n=1}^\infty\left(1-\frac{z^2}{x_n^2}\right), \tag{3.14}$$
because
$$E_1(w)E_1(-w)=(1-w)e^w(1+w)e^{-w}=1-w^2.$$
Evenness of $f$ forces $e^{az+b}=e^{-az+b}$ for all $z$, hence $a=0$. Evaluating at $0$ yields $e^b=f(0)$. Thus
$$f(z)=f(0)\prod_{n=1}^\infty\left(1-\frac{z^2}{x_n^2}\right). \tag{3.15}$$

Put $z=iy$ with real $y$ and $|y|<x_1$. Then every factor is positive:
$$\frac{f(iy)}{f(0)}=\prod_{n=1}^\infty\left(1+\frac{y^2}{x_n^2}\right). \tag{3.16}$$
Taking logarithms and expanding for small $y$ (justified by (3.13) and $|y|<x_1$),
$$\log\frac{f(iy)}{f(0)}
 =\sum_{n=1}^\infty\log\left(1+\frac{y^2}{x_n^2}\right)
 =\left(\sum_{n=1}^\infty x_n^{-2}\right)y^2
  -\frac12\left(\sum_{n=1}^\infty x_n^{-4}\right)y^4
  +O(y^6). \tag{3.17}$$
In particular the coefficient of $y^4$ on the right is strictly negative.

On the other hand, let $w(u):=e^{155u^4}\Phi(u)>0$ and set
$$J_k:=\int_{\mathbb R}u^{2k}w(u)\,du,\qquad k=0,1,2. \tag{3.18}$$
All moments are finite by (3.4), and $f(0)=J_0/2>0$. Since $w$ is even,
$$f(iy)=\int_0^\infty w(u)\cosh(yu)\,du
      =\frac12\int_{\mathbb R}w(u)e^{yu}\,du
      =\frac12 J_0\left(1+\frac{J_1}{J_0}\frac{y^2}{2!}
        +\frac{J_2}{J_0}\frac{y^4}{4!}+O(y^6)\right). \tag{3.19}$$
Therefore
$$\log\frac{f(iy)}{f(0)}
 =\frac{J_1}{J_0}\frac{y^2}{2}
  +\left(\frac{J_2}{24J_0}-\frac{J_1^2}{8J_0^2}\right)y^4+O(y^6)
 =\frac{J_1}{2J_0}y^2
  +\frac{J_0J_2-3J_1^2}{24J_0^2}y^4+O(y^6). \tag{3.20}$$
Comparing (3.17) and (3.20), an all-real zero set necessarily implies
$$J_0J_2-3J_1^2<0. \tag{3.21}$$
(If there are infinitely many zeros, $\sum x_n^{-4}>0$, so the inequality is strict.)

Thus it suffices to prove the opposite inequality (2.2).

### 3.3 Certified interval proof of $J_0J_2-3J_1^2>0$ at $t=155$

For $u\ge0$, write $q=e^{4u}\ge1$. The defining series (1.1) becomes
$$\Phi(u)=\sum_{n=1}^\infty T_n(u),\qquad
T_n(u)=\pi n^2q^{5/4}\bigl(2\pi n^2q-3\bigr)e^{-\pi n^2q}. \tag{3.22}$$
For every $n\ge1$ and $q\ge1$, the factor $2\pi n^2q-3\ge2\pi-3>0$, so all terms are positive, and
$$0<T_n(u)\le 2\pi^2n^4q^{9/4}e^{-\pi n^2q}. \tag{3.23}$$
For fixed $n$ and $q\ge1$, the function $q\mapsto q^{9/4}e^{-\pi n^2q}$ is decreasing because $9/(4q)-\pi n^2\le9/4-\pi<0$. For $n\ge N+1$ its successive ratio is bounded by
$$\rho_N(q_0):=\left(\frac{N+2}{N+1}\right)^4e^{-\pi q_0(2N+3)}<1
\qquad(q\ge q_0\ge1), \tag{3.24}$$
so the tail after $N$ terms is bounded by
$$\sum_{n>N}T_n(u)\le
 \frac{2\pi^2(N+1)^4q_0^{9/4}e^{-\pi(N+1)^2q_0}}{1-\rho_N(q_0)}. \tag{3.25}$$
This gives a rigorous computable enclosure for $\Phi(u)$ on any interval $u\in[a,b]$.

Now partition $[0,1.4]$ into $10^4$ equal subintervals $I_j=[a_j,b_j]$ of width $h=1.4\cdot10^{-4}$. On every $I_j$, evaluate with outward-rounded interval arithmetic:

1. the finite sum $\sum_{n=1}^{6}T_n(u)$ for $u\in[a_j,b_j]$;
2. the positive tail bound (3.25) with $N=6$ and $q_0$ slightly below $e^{4a_j}$ to stay outward-rounded;
3. the positive factors $e^{155u^4}$, $u^2$, and $u^4$;
4. on each $I_j$, bound
   $$\int_{I_j}u^{2k}e^{155u^4}\Phi(u)\,du$$
   below and above by $h$ times the lower and upper interval evaluations of the integrand.

Finally, for $u\ge1.4$ we use the elementary tail estimate
$$\int_{1.4}^{\infty}u^{2k}e^{155u^4}\Phi(u)\,du<10^{-90},
\qquad k=0,1,2. \tag{3.26}$$
Indeed, for $q=e^{4u}\ge e^{5.6}>270$ the geometric bound (3.25) with $N=0$ gives $\Phi(u)\le 21e^{9u}e^{-\pi e^{4u}}$; the derivative of $h(u)=155u^4+9u-\pi e^{4u}$ satisfies
$$h'(u)\le h'(1.4)=620(1.4)^3+9-4\pi e^{5.6}<-1600,$$
so the tail is bounded by $e^{h(1.4)}$ times an elementary Gaussian-like integral, far below $10^{-90}$.

Multiplying by $2$ by evenness yields the certified enclosures
$$\begin{aligned}
J_0&\in[0.16524666409458,\;0.16990706211899],\\
J_1&\in[0.025620373393552,\;0.028804881295256],\\
J_2&\in[0.018651597676567,\;0.021244589500537].
\end{aligned} \tag{3.27}$$
The underlying interval endpoints are rounded outward; they are displayed above to 14 significant digits. In particular,
$$J_0J_2-3J_1^2
 \ge 0.16524666409458\cdot0.018651597676567
    -3(0.028804881295256)^2
 >5.9\times10^{-4}>0. \tag{3.28}$$
More precisely, the certified lower bound is
$$J_0J_2-3J_1^2\ge 0.000592950736786. \tag{3.29}$$
Since $J_0>0$, this also gives
$$\frac{J_0J_2-3J_1^2}{J_0^2}\ge 0.0205397783168>0. \tag{3.30}$$
The complete outward-rounded interval computation is reproduced deterministically in `verify.py` using MPFI interval arithmetic.

### 3.4 Completion of the proof of Theorem 2.1

Assertion (i) follows from (3.5)--(3.8), and assertion (ii) from (3.10). Lemma 3.1 shows that $f=\mathcal H_2(155,\cdot)$ has infinitely many zeros, while (3.28) gives the first inequality in (2.2). If all zeros of $f$ were real, the canonical-product argument (3.15)--(3.21) would force $J_0J_2-3J_1^2<0$, contradicting (3.28). Hence at least one zero of $f$ is non-real. Therefore $f\notin\mathcal{LP}$. This proves (iii) and (iv). $\square$

### 3.5 Proof of Corollary 2.2

Because $A=-\partial_z^2$, we have $A^2=\partial_z^4$, so on the quartic $P(z)=z^4-5z^2+4$,
$$\mathcal H_2(t)P=e^{t\partial_z^4}P=P+t\partial_z^4P=P+24t, \tag{3.31}$$
since $\partial_z^8P=0$ and $P^{(4)}=24$. Thus
$$Q_t(z):=\mathcal H_2(t)P(z)=z^4-5z^2+4+24t. \tag{3.32}$$
Put $y=z^2$; the equation $Q_t(z)=0$ becomes
$$y^2-5y+4+24t=0, \tag{3.33}$$
whose discriminant is
$$\Delta(t)=25-4(4+24t)=9-96t. \tag{3.34}$$
For $0\le t<3/32$, $\Delta(t)>0$; both roots
$y_\pm=(5\pm\sqrt{\Delta(t)})/2$ are positive because $0<\sqrt{\Delta(t)}\le3<5$. Hence there are four distinct real roots $\pm\sqrt{y_\pm}$.

At $t=3/32$, $\Delta=0$ and $y_+=y_-=5/2$, giving (2.5) and double roots at $\pm\sqrt{5/2}$. For $t>3/32$, $\Delta(t)<0$, so the two roots $y$ are non-real; hence $z^2$ is non-real for every root $z$, and no root is real. This proves Corollary 2.2. $\square$

---

## 4. Relation to archived and accepted work; what is new

The input facts (theta kernel, positivity, evenness, theta--Fourier representation, order bound, and the non-integer $s$ theorem) are explicitly listed in Section 1 and in `sources.md`. They are not re-proved as new results.

The new content of this report is:

1. **Integer-order Schwartz phenomenon.** For every integer $m\ge1$ and real $t$, the multiplier $e^{tu^{2m}}$ is entire and even in $u$, so $e^{tu^{2m}}\Phi(u)$ is Schwartz and $\mathcal H_m(t,\cdot)$ has rapid real-axis decay (3.10). This is exactly where integer orders differ from the non-integer orders of `smy58ipnt/m1`, whose endpoint singularity yields a nonzero algebraic tail proportional to $\sin(\pi s)$.
2. **Canonical-product fourth-cumulant test.** Lemma 3.1 and formula (3.21): for any integer-order flow with rapid real decay, an all-real zero set would force the strict negative sign $J_0J_2-3J_1^2<0$.
3. **Certified violation at $s=2,t=155$.** The interval enclosure (3.27)--(3.30) proves $J_0J_2-3J_1^2>0$, and hence establishes unconditionally that $\mathcal H_2(155,\cdot)$ has a non-real zero and is not in $\mathcal{LP}$.
4. **Sharp polynomial critical time.** Corollary 2.2 gives the exact threshold $t_c=3/32$ and double-root multiplicity for the positive order-$2$ flow on the quartic $P=(z^2-1)(z^2-4)$. Archived Part VII, Proposition 3.4 treated the opposite (stable) semigroup $S_m(t)=e^{-tA^m}$ by a large-time argument, with no sharp critical time and not the positive flow $\mathcal H_m(t)$ used here.

No RH assumption is used in the main theorem or in Corollary 2.2.

---

## 5. Scope, limitations, and what is not claimed

- **No RH statement.** The theorem is unconditional analysis of the theta kernel of the completed xi-function. It neither assumes nor proves RH and makes no assertion about the de Bruijn--Newman constant.
- **One time and one integer order for the xi-function.** The non-real-zero conclusion for the actual completed xi-function is proved at order $s=2$ and the single explicit time $t=155$. We do not assert failure at every $t>0$, nor at every integer $m\ge2$, nor for negative times $t<0$. The earlier `smy58ipnt/m1` covers all non-integer $s>0$ and all $t\ne0$.
- **One versus infinitely many non-real zeros.** The proof gives at least one non-real zero (and infinitely many zeros in total). It does not prove that infinitely many zeros are non-real, nor does it locate any non-real zero or determine its multiplicity.
- **Other orders.** No claim is made for negative or complex generator orders, fractional Caputo time flows of $H_0$, or the model Gaussian.
- **Numerical/certified aspect.** The final sign of $J_0J_2-3J_1^2$ is established by outward-rounded interval arithmetic, not by unverified floating-point approximation. The script `verify.py` reproduces the certified enclosures; a separate non-interval quadrature is printed only as corroboration and is not used in the proof.
- **Priority.** No literature-priority claim is made.

---

## 6. Deterministic verification

`verify.py` performs the following deterministic checks and prints `ALL CHECKS PASSED`:

1. positivity of $\Phi(0)$ and sample checks of the evenness $\Phi(u)=\Phi(-u)$;
2. the full outward-rounded interval enclosure (3.27), using $10^4$ subintervals of $[0,1.4]$, six positive theta-series terms, the explicit tail bound (3.25), and the tail cap at $1.4$;
3. certification that $J_0J_2-3J_1^2>5.9\times10^{-4}>0$ and $\kappa_4:=(J_0J_2-3J_1^2)/J_0^2>0.02>0$;
4. an independent high-precision quadrature corroborating $J_0J_2-3J_1^2>0$;
5. the sharp polynomial threshold of Corollary 2.2: double roots at $t=3/32$ and negative discriminant at $t=1/4>3/32$.

The saved output is in `verify_output.txt`.
