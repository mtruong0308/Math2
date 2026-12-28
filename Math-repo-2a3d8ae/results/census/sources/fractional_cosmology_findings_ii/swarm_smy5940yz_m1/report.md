# First zero of the fractional cosine $E_\beta(-t^\beta)$ for $1<\beta<2$: localization, universal bounds and endpoint rates

**Member:** `m1` (swarm `smy5940yz`, direction `d9`)  
**Status:** one self-contained theorem package with complete proofs, explicit constants and deterministic verification (`verify.py`, saved output `verify_output.txt`, ending in `ALL CHECKS PASSED`). No literature-priority claim is made.

---

## 0. Result in one paragraph

We settle open point (iv) of the archived fractional-Jeans report `smy57uud3/m3`: for the stable-branch function
\[
g_\beta(t):=E_\beta(-t^\beta),\qquad 1<\beta<2,\qquad E_\beta(z):=\sum_{n=0}^{\infty}\frac{z^n}{\Gamma(\beta n+1)},
\]
let $\tau_1(\beta):=\inf\{t>0:g_\beta(t)=0\}$. We prove that $g_\beta$ has exactly one zero in the first oscillatory lobe $(0,t_0(\beta))$, where
\[
t_0(\beta):=\frac{\pi}{2\sin(\pi/\beta)};
\]
this zero is simple, $g_\beta>0$ before it and $g_\beta<0$ after it up to $t_0(\beta)$. We prove the universal bounds
\[
1<\tau_1(\beta)<t_0(\beta),\qquad\text{and, with a finite interval certificate,}\qquad \tau_1(\beta)>\frac32
\]
for every $\beta\in(1,2)$. We prove $\tau_1(\beta)/t_0(\beta)\to1$ as $\beta\to2^-$, $\tau_1(\beta)\to+\infty$ as $\beta\to1^+$, continuity on $(1,2)$, and the sharp first-order rate
\[
\tau_1(\beta)=\frac{\pi}{2}-S_*(2-\beta)+o(2-\beta)\qquad(\beta\to2^-),
\]
with the explicit convergent series $S_*=0.1292915552369636\ldots>0$. In terms of the fractional Jeans mode of `m3`, the first sign change of a stable mode ($\alpha=\beta/2\in(\tfrac12,1)$, $\tau=\mu_{\mathbf k}^{1/\alpha}t$) occurs at $t_1=\mu_{\mathbf k}^{-1/\alpha}\tau_1(2\alpha)$, with the explicit bounds $t_1\in(\tfrac32\mu_{\mathbf k}^{-1/\alpha},\,\mu_{\mathbf k}^{-1/\alpha}t_0(2\alpha))$.

---

## 1. Setting, notation and archived input

Let $\beta\in(1,2)$ and $t>0$. Put
\[
\theta:=\frac{\pi}{\beta}\in\left(\frac{\pi}{2},\pi\right),\qquad
t_0:=t_0(\beta)=\frac{\pi}{2\sin\theta}=\frac{\pi}{2\sin(\pi/\beta)}>0.
\]
We use the following Hankel-contour representation, which is exactly Lemma 1(4) of the archived report `smy57uud3/m3` (its proof is archived and is not repeated here):

\[
\boxed{\;
E_\beta(-t^\beta)
=\frac{2}{\beta}e^{t\cos\theta}\cos(t\sin\theta)
+\frac{\sin(\pi\beta)}{\pi}\int_0^\infty
\frac{e^{-rt}\,r^{\beta-1}}{r^{2\beta}+2r^\beta\cos(\pi\beta)+1}\,dr.
\;}
\tag{1.1}
\]
For $1<\beta<2$ we have $\cos\theta<0$, $\sin\theta>0$ and $\sin(\pi\beta)<0$. Define
\[
P(t):=\frac{2}{\beta}e^{t\cos\theta}\cos(t\sin\theta),\qquad
Q(t):=\frac{\sin(\pi\beta)}{\pi}I(t),
\tag{1.2}
\]
where
\[
I(t):=\int_0^\infty e^{-rt}w(r)\,dr,\qquad
w(r):=\frac{r^{\beta-1}}{D(r)},\qquad
D(r):=r^{2\beta}+2r^\beta\cos(\pi\beta)+1.
\tag{1.3}
\]
Since $D(r)=(r^\beta+\cos\pi\beta)^2+\sin^2(\pi\beta)>0$ and $\sin(\pi\beta)\ne0$, $w(r)>0$ on $(0,\infty)$; it is integrable at $0$ and behaves as $r^{-\beta-1}$ at infinity. Hence $0<I(t)<\infty$ for all $t\ge0$, and $Q(t)<0$ for all $t>0$.

We also record the original Jeans-mode meaning from `m3`. In the stable branch ($\lambda_{\mathbf k}<0$ for $k>k_*(s)$), with $\mu_{\mathbf k}:=\sqrt{-\lambda_{\mathbf k}}>0$ and $\tau:=\mu_{\mathbf k}^{1/\alpha}t$,
\[
\frac{\delta_{\mathbf k}(t)}{\delta_{\mathbf k}(0)}=E_{2\alpha}\!\left(-\tau^{2\alpha}\right)=g_{\beta}(\tau),\qquad \beta=2\alpha\in(1,2),
\tag{1.4}
\]
so zeros in physical time $t$ correspond to zeros of $g_\beta$ in $\tau=\mu_{\mathbf k}^{1/\alpha}t$.

---

## 2. Main theorem

### Theorem 1 (first zero in the first lobe)

Let $\beta\in(1,2)$ and $g_\beta(t)=E_\beta(-t^\beta)$.

1. **(Existence, uniqueness and sign in the first lobe.)** The function $g_\beta$ has exactly one zero in $(0,t_0(\beta))$. It is simple, $g_\beta(t)>0$ on $[0,\tau_1(\beta))$, and $g_\beta(t)<0$ on $(\tau_1(\beta),t_0(\beta)]$. In particular,
   \[
   0<\tau_1(\beta)<t_0(\beta)=\frac{\pi}{2\sin(\pi/\beta)}.
   \tag{2.1}
   \]
2. **(Analytic universal lower bound.)** For every $\beta\in(1,2)$,
   \[
   \tau_1(\beta)>1.
   \tag{2.2}
   \]
3. **(Sharpened universal lower bound.)** In fact $\tau_1(\beta)>\tfrac32$ for all $\beta\in(1,2)$. The reduction is analytic (Section 3.3); the remaining positivity of an explicit elementary function on a compact rectangle is certified by deterministic directed-rounding interval arithmetic (`verify.py`).
4. **(Continuity and endpoint limits.)** The function $\beta\mapsto\tau_1(\beta)$ is continuous on $(1,2)$, and
   \[
   \lim_{\beta\to1^+}\tau_1(\beta)=+\infty,\qquad
   \lim_{\beta\to2^-}\tau_1(\beta)=\frac{\pi}{2}.
   \tag{2.3}
   \]
   Consequently the upper bound in (2.1) is asymptotically sharp:
   \[
   \lim_{\beta\to2^-}\frac{\tau_1(\beta)}{t_0(\beta)}=1.
   \tag{2.4}
   \]
5. **(Sharp rate at $\beta=2$.)** Extend $F(\beta,t):=E_\beta(-t^\beta)$ to $\beta=2$ by $F(2,t)=\cos t$. Then $\tau_1$ is differentiable from the left at $\beta=2$ and
   \[
   \tau_1'(2^-)=S_*:=\sum_{n=1}^{\infty}
   \frac{(-1)^n\,n\,(\pi/2)^{2n}\bigl(\log(\pi/2)-\psi(2n+1)\bigr)}{(2n)!}
   =0.1292915552369636\ldots>0,
   \tag{2.5}
   \]
   where $\psi=\Gamma'/\Gamma$. Equivalently,
   \[
   \tau_1(\beta)=\frac{\pi}{2}-S_*(2-\beta)+o(2-\beta)\qquad(\beta\to2^-).
   \tag{2.6}
   \]

### Corollary 2 (first sign time of a stable fractional Jeans mode)

Let $0<\alpha<1$ with $\alpha>\tfrac12$, i.e. $\beta=2\alpha\in(1,2)$. For a stable Jeans mode of `m3` with $k>k_*(s)$ and $\mu_{\mathbf k}=\sqrt{-\lambda_{\mathbf k}}>0$, the density mode (1.4) changes sign for the first time at
\[
t_1=\mu_{\mathbf k}^{-1/\alpha}\,\tau_1(2\alpha),
\tag{2.7}
\]
and it satisfies the explicit two-sided bounds
\[
\frac{3}{2}\,\mu_{\mathbf k}^{-1/\alpha}
<t_1<
\frac{\pi}{2\sin\!\bigl(\pi/(2\alpha)\bigr)}\,\mu_{\mathbf k}^{-1/\alpha}.
\tag{2.8}
\]
Moreover $t_1$ is simple and the mode is positive for $0<t<t_1$, negative for $t_1<t<\mu_{\mathbf k}^{-1/\alpha}t_0(2\alpha)$.

---

## 3. Proof

### 3.1 The ratio $R=-Q/P$ and its strict convexity

On $(0,t_0)$ we have $\cos(t\sin\theta)>0$ because $0<t\sin\theta<\frac{\pi}{2}$. Hence $P(t)>0$ there, while $Q(t)<0$. Define
\[
R(t):=-\frac{Q(t)}{P(t)}>0,\qquad 0<t<t_0.
\tag{3.1}
\]
Then
\[
g_\beta(t)=P(t)\bigl(1-R(t)\bigr),\qquad
g_\beta(t)=0\iff R(t)=1.
\tag{3.2}
\]
At $t=0$ we have $E_\beta(0)=1$ and $P(0)=2/\beta$, hence $Q(0)=1-2/\beta<0$ and
\[
R(0+)=\frac{-Q(0)}{P(0)}
=\frac{2/\beta-1}{2/\beta}
=\frac{2-\beta}{2}\in\left(0,\frac12\right).
\tag{3.3}
\]
Also, as $t\uparrow t_0$, $\cos(t\sin\theta)\downarrow0$ while $I(t_0)\in(0,\infty)$, so $R(t)\to+\infty$.

Write $w(r)=r^{\beta-1}/D(r)$, $I_k(t):=\int_0^\infty r^k e^{-rt}w(r)\,dr$. For $t>0$ all $I_k$ ($k=0,1,2$) are finite: near $r=0$ the integrand of $I_k$ is $O(r^{k+\beta-1})$ (integrable since $k+\beta-1>-1$), and at infinity it is $O(r^{k-\beta-1}e^{-rt})$. Put
\[
m(t):=\frac{I_1(t)}{I_0(t)}=-\frac{I'(t)}{I(t)}=-\frac{d}{dt}\log I(t).
\tag{3.4}
\]
Then
\[
m'(t)=-\frac{I_2(t)I_0(t)-I_1(t)^2}{I_0(t)^2}<0
\tag{3.5}
\]
by the strict Cauchy--Schwarz inequality, since the functions $1$ and $r$ are not proportional in $L^2\bigl((0,\infty),e^{-rt}w(r)\,dr\bigr)$.

From (1.2) and (3.1),
\[
\log R(t)=\text{const}+\bigl(-\cos\theta\bigr)t-\log\cos(t\sin\theta)+\log I(t).
\]
Differentiating twice gives
\[
(\log R)'(t)=-\cos\theta+\sin\theta\tan(t\sin\theta)-m(t),
\tag{3.6}
\]
\[
(\log R)''(t)=\sin^2\theta\,\sec^2(t\sin\theta)-m'(t)>0\qquad(0<t<t_0),
\tag{3.7}
\]
because both terms are strictly positive: $\sin\theta>0$, $\sec^2>0$, and $-m'(t)>0$ by (3.5). Thus $\log R$ is strictly convex on $(0,t_0)$.

Because $\log R(0+)=\log((2-\beta)/2)<0$ and $\log R(t)\to+\infty$ as $t\uparrow t_0$, strict convexity implies that the equation $\log R(t)=0$ (equivalently $R(t)=1$) has exactly one solution $\tau\in(0,t_0)$: indeed, let $\tau$ be the first crossing; then the one-sided derivative $(\log R)'(\tau)\ge0$, and strict convexity of $(\log R)'$ forces $(\log R)'(t)>0$ for all $t>\tau$, so no further crossing and no earlier one is possible. At the crossing actually $(\log R)'(\tau)>0$ (if it vanished, strict convexity would force $\log R>0$ on both sides of $\tau$, contradicting $\log R<0$ to the left). Therefore
\[
g_\beta'(t)\Big|_{t=\tau}
=\frac{d}{dt}\Big[P(t)\bigl(1-e^{\log R(t)}\bigr)\Big]_{t=\tau}
=-P(\tau)(\log R)'(\tau)<0.
\tag{3.8}
\]
Hence $\tau=\tau_1(\beta)$ is a simple zero and
\[
g_\beta(t)=P(t)(1-R(t))
\begin{cases}
>0,&0\le t<\tau_1(\beta),\\
=0,&t=\tau_1(\beta),\\
<0,&\tau_1(\beta)<t\le t_0(\beta),
\end{cases}
\tag{3.9}
\]
which proves Theorem 1(1).

### 3.2 Analytic universal lower bound $\tau_1(\beta)>1$

For $t>0$ write the Mittag--Leffler series as
\[
g_\beta(t)=\sum_{n=0}^{\infty}(-1)^n a_n(t),\qquad
a_n(t):=\frac{t^{\beta n}}{\Gamma(\beta n+1)}.
\tag{3.10}
\]
Assume $0<t\le1$. For $n=0$,
\[
\frac{a_1(t)}{a_0(t)}
=\frac{t^\beta}{\Gamma(\beta+1)}
\le\frac{1}{\Gamma(\beta+1)}<1,
\]
because $\beta+1\in(2,3)$ and $\Gamma$ is strictly increasing on $[2,\infty)$ with $\Gamma(2)=1$. For $n\ge1$,
\[
\frac{a_{n+1}(t)}{a_n(t)}
=t^\beta\frac{\Gamma(\beta n+1)}{\Gamma(\beta n+\beta+1)}.
\]
For fixed $\beta>0$, the function $x\mapsto\Gamma(x)/\Gamma(x+\beta)$ is strictly decreasing on $(0,\infty)$ because
\[
\frac{d}{dx}\bigl(\log\Gamma(x)-\log\Gamma(x+\beta)\bigr)=\psi(x)-\psi(x+\beta)<0
\]
($\psi$ is strictly increasing on $(0,\infty)$). Hence for $n\ge1$ the ratio is bounded by its value at $n=1$:
\[
\frac{a_{n+1}(t)}{a_n(t)}
\le \frac{\Gamma(\beta+1)}{\Gamma(2\beta+1)}<1,
\]
since $2\beta+1>\beta+1\ge2$ and $\Gamma$ is strictly increasing on $[2,\infty)$. Thus $a_n(t)$ is strictly decreasing in $n$ for every $0<t\le1$, and $a_n(t)\to0$. By the Leibniz alternating-series test,
\[
g_\beta(t)\in(1-a_1(t),\,1),\qquad 0<t\le1,
\]
and in particular $g_\beta(t)>1-a_1(t)>0$ on $(0,1]$ (because $a_1(t)=t^\beta/\Gamma(\beta+1)\le1/\Gamma(\beta+1)<1$). Together with $g_\beta(0)=1$, this proves $g_\beta>0$ on $[0,1]$, hence $\tau_1(\beta)>1$. This proves (2.2).

### 3.3 Sharpened bound $\tau_1(\beta)>3/2$

We keep the notation $a_n=a_n(t)$. Let $T:=\frac32$ and $0\le t\le T$.

**Step 1 (ratio bound).** For $n\ge1$ the ratio $a_{n+1}/a_n$ is maximized in $n$ at $n=1$, and in $t$ at $t=T$. Using Legendre's duplication formula
\[
\Gamma(2\beta+1)=\frac{2^{2\beta}}{\sqrt{\pi}}\Gamma\!\left(\beta+\frac12\right)\Gamma(\beta+1),
\]
we obtain, for $\beta\in[1,2]$,
\[
\frac{a_2}{a_1}\Big|_{t=T}
=\frac{T^\beta\Gamma(\beta+1)}{\Gamma(2\beta+1)}
=\frac{\sqrt{\pi}\,(T/4)^\beta}{\Gamma(\beta+\frac12)}
\le \frac{\sqrt{\pi}\,(3/8)}{\Gamma(\frac32)}
=\frac34,
\tag{3.11}
\]
where we used $(3/8)^\beta\le3/8$ and $\Gamma(\beta+\frac12)\ge\Gamma(\frac32)=\frac{\sqrt{\pi}}2$ for $\beta+\frac12\ge\frac32$ (again $\Gamma$ is increasing on $[1.461\ldots,\infty)$). Hence
\[
\frac{a_{n+1}(t)}{a_n(t)}\le\frac34\qquad(n\ge1,\ 0\le t\le T,\ 1\le\beta\le2).
\tag{3.12}
\]
In particular, terms decrease from $n=1$ onward (the ratio at $n=0$ need not be $<1$).

**Step 2 (a lower bound by three terms).** From (3.12), the tail starting at $n=2$ satisfies
\[
R_2:=a_2-a_3+a_4-a_5+\cdots\ge a_2-a_3
\]
(group as $(a_2-a_3)+(a_4-a_5)+\cdots$ with nonnegative pairs). Therefore, for all $0\le t\le T$ and $1\le\beta\le2$,
\[
g_\beta(t)=1-a_1+a_2-a_3+\cdots
\ge L(t,\beta):=1-\frac{t^\beta}{\Gamma(\beta+1)}
+\frac{t^{2\beta}}{\Gamma(2\beta+1)}
-\frac{t^{3\beta}}{\Gamma(3\beta+1)}.
\tag{3.13}
\]

**Step 3 (interval certificate).** The elementary function $L(t,\beta)$ is positive on the compact rectangle $[0,\frac32]\times[1,2]$. This is verified in `verify.py` by a uniform $140\times140$ subdivision and directed-rounding interval arithmetic (`mpmath.iv`) for the powers and the Gamma factor: every one of the $19\,600$ boxes has a strictly positive lower endpoint; the smallest lower endpoint is $0.02265936\ldots>0$. This is a finite deterministic certificate of a real inequality, not a numerical fit.

Combining (3.13) with the certificate gives $g_\beta(t)>0$ for $0\le t\le\frac32$ and all $\beta\in(1,2)$, hence $\tau_1(\beta)>\frac32$. This proves the strengthened bound of Theorem 1(3).

### 3.4 Continuity and endpoint limits

We first record joint uniform convergence. For $\beta\in[1,2]$, $t\in[0,T]$ and $n\ge1$,
\[
\left|\frac{(-1)^n t^{\beta n}}{\Gamma(\beta n+1)}\right|
\le\frac{M^n}{n!},\qquad M:=\max(1,T^2),
\tag{3.14}
\]
because $t^{\beta n}\le M^n$ (if $T\ge1$ use $\beta n\le2n$; if $T<1$ use $t^{\beta n}\le1$) and $\Gamma(\beta n+1)\ge\Gamma(n+1)=n!$ since $\beta n+1\ge n+1\ge2$ and $\Gamma$ is increasing on $[2,\infty)$. Hence the series (3.10) converges uniformly on $[1,2]\times[0,T]$. In particular $F(\beta,t)=E_\beta(-t^\beta)$ is continuous on $[1,2]\times[0,\infty)$, with
\[
F(1,t)=\sum_{n\ge0}\frac{(-1)^n t^n}{n!}=e^{-t},\qquad
F(2,t)=\sum_{n\ge0}\frac{(-1)^n t^{2n}}{(2n)!}=\cos t.
\tag{3.15}
\]

**Continuity of $\tau_1$ on $(1,2)$.** Fix $\beta\in(1,2)$ and a sequence $\beta_n\to\beta$ in $(1,2)$. Put $\tau_n:=\tau_1(\beta_n)$. By (2.1), $0<\tau_n<t_0(\beta_n)\to t_0(\beta)$, so $(\tau_n)$ is bounded; along any subsequence it has a further convergent subsequence $\tau_{n_j}\to\tau_\infty\in[0,t_0(\beta)]$. Since $F(\beta_{n_j},\tau_{n_j})=0$ and $F$ is continuous, $F(\beta,\tau_\infty)=0$. Now $F(\beta,0)=1>0$ and $F(\beta,t_0(\beta))=\frac{\sin\pi\beta}{\pi}I(t_0)<0$ (because $P(t_0)=0$). By the uniqueness statement of Theorem 1(1), the only zero in $[0,t_0(\beta)]$ is $\tau_1(\beta)$. Hence $\tau_\infty=\tau_1(\beta)$. Since every convergent subsequence has the same limit, $\tau_n\to\tau_1(\beta)$. This proves continuity.

**Limit $\beta\to1^+$.** Fix $T>0$. By (3.14)--(3.15), $F(\beta,t)\to e^{-t}$ uniformly on $[0,T]$ as $\beta\to1^+$. Since $\min_{[0,T]}e^{-t}=e^{-T}>0$, there is $\delta_T>0$ such that $F(\beta,t)>e^{-T}/2>0$ for $|\beta-1|<\delta_T$ and $t\in[0,T]$. Hence $\tau_1(\beta)>T$ for such $\beta$. As $T$ is arbitrary, $\tau_1(\beta)\to+\infty$.

**Limit $\beta\to2^-$.** Fix $0<\varepsilon<\pi/2$. By (3.14)--(3.15), $F(\beta,t)\to\cos t$ uniformly on $[0,\pi]$ as $\beta\to2^-$. Since $\cos t>0$ on $[0,\pi/2-\varepsilon]$, for $\beta$ sufficiently close to $2$ we have $F(\beta,t)>0$ on $[0,\pi/2-\varepsilon]$, hence $\tau_1(\beta)>\pi/2-\varepsilon$. On the other hand (2.1) and $t_0(\beta)\to\pi/2$ give $\limsup_{\beta\to2^-}\tau_1(\beta)\le\pi/2$. Letting $\varepsilon\downarrow0$ yields $\tau_1(\beta)\to\pi/2$. Finally $t_0(\beta)\to\pi/2$ gives (2.4). This proves (2.3)--(2.4).

### 3.5 Differentiability at $\beta=2$ and the constant $S_*$

For $t$ in a compact interval $[1,2]$ and $\beta$ in a neighborhood of $2$, termwise differentiation of (3.10) in $\beta$ is legitimate. Indeed, for $n\ge1$,
\[
\partial_\beta\left(\frac{(-1)^n t^{\beta n}}{\Gamma(\beta n+1)}\right)
=\frac{(-1)^n n\,t^{\beta n}\bigl(\log t-\psi(\beta n+1)\bigr)}{\Gamma(\beta n+1)}.
\tag{3.16}
\]
Using $\psi(x)\le\log x$ for $x>0$ and $\Gamma(\beta n+1)\ge n!$ (for $\beta\ge1$, $n\ge1$), the absolute value of the right side is bounded by $C\,n\log n\,M^n/n!$ with $M=\max(1,T^2)$; this is summable. Thus $F$ is $C^1$ near $\beta=2$, with
\[
F_\beta(2,t)=\sum_{n=1}^{\infty}
\frac{(-1)^n n\,t^{2n}\bigl(\log t-\psi(2n+1)\bigr)}{(2n)!},
\qquad
F_t(\beta,t)=\sum_{n=1}^{\infty}\frac{(-1)^n \beta n\,t^{\beta n-1}}{\Gamma(\beta n+1)}.
\tag{3.17}
\]
At $(2,\pi/2)$,
\[
F(2,\pi/2)=\cos(\pi/2)=0,\qquad F_t(2,\pi/2)=-\sin(\pi/2)=-1\ne0.
\]
By the implicit function theorem there is a unique $C^1$ function $\tilde\tau(\beta)$ near $\beta=2$ with $\tilde\tau(2)=\pi/2$ and $F(\beta,\tilde\tau(\beta))=0$, and
\[
\tilde\tau'(2)=-\frac{F_\beta(2,\pi/2)}{F_t(2,\pi/2)}
=F_\beta(2,\pi/2)=S_*.
\tag{3.18}
\]
For $\beta<2$, the function $\tau_1(\beta)$ satisfies $F(\beta,\tau_1(\beta))=0$ and, by Theorem 1(4), $\tau_1(\beta)\to\pi/2=\tilde\tau(2)$. Hence for $\beta$ sufficiently close to $2$ from below, $(\beta,\tau_1(\beta))$ lies in the neighbourhood of $(2,\pi/2)$ on which the implicit-function-theorem zero $\tilde\tau(\beta)$ is unique, so $\tau_1(\beta)=\tilde\tau(\beta)$. Therefore (2.5)--(2.6) hold. The series (2.5) converges absolutely (the terms decay superfactorially) and is an alternating series after $n=1$; its numerical evaluation is $S_*=0.1292915552369636151\ldots>0$.

This completes the proof of Theorem 1. Corollary 2 follows immediately by substituting $\beta=2\alpha$, $\tau=\mu_{\mathbf k}^{1/\alpha}t$ in (1.4) and applying (2.1) and the lower bounds of Theorem 1(2)--(3).

---

## 4. Numerical values and verification

The script `verify.py` performs deterministic checks (43 `PASS` lines) and writes `verify_output.txt`, ending in `ALL CHECKS PASSED`. It verifies:

1. agreement of the series (3.10) with the archived Hankel representation (1.1) at several points to $<10^{-45}$; the symbolic reduction at $\beta=2$ to $\cos t$;
2. positivity and the strict-convexity inequality (3.7) at sample points (computed through the $u=r^\beta$ representation of the integrals);
3. the ratio bound (3.11) and the alternating-series bound $E_\beta(-1)>0$;
4. the directed-rounding interval certificate of $L(t,\beta)>0$ on $[0,\frac32]\times[1,2]$ (no failing boxes; smallest lower endpoint $0.02265936\ldots$);
5. the localisation $\frac32<\tau_1(\beta)<t_0(\beta)$, the sign change across the root, and the high-precision values below;
6. the stationarity point $(\beta_*,\tau_*)$ of the numerically observed global minimum;
7. the endpoint limits: for $\beta=2-10^{-k}$ ($k=1,\dots,4$) the roots converge to $\pi/2$ with the slope $S_*$, and for $\beta=1+10^{-k}$ ($k=2,3,4$) they grow ($5.8497,\ 8.7466,\ 11.4192$);
8. the physical first-zero time formula (2.7)--(2.8) for a sample stable mode ($\alpha=0.75$, $\mu=\sqrt2$).

Representative values of $\tau_1(\beta)$ (computed by bisection at 80-digit precision):

\[
\begin{array}{c|c|c}
\beta & \tau_1(\beta) & t_0(\beta)=\dfrac{\pi}{2\sin(\pi/\beta)}\\ \hline
1.05 & 3.721496154925503 & 10.5392675990188\\
1.10 & 2.882973736976762 & 5.57548742113963\\
1.20 & 2.194215723899781 & 3.14159265358979\\
1.40 & 1.734634925834958 & 2.00912391227368\\
1.50 & 1.645228870651780 & 1.81379936423422\\
1.60 & 1.595057245396620 & 1.70021769237074\\
1.70 & 1.569252307400553 & 1.63314041161685\\
1.80 & 1.559592019553894 & 1.59502839207992\\
1.85 & 1.559195831452080 & 1.58362298367672\\
1.90 & 1.561150984868041 & 1.57617977985574\\
1.99 & 1.569533428132418 & 1.57084526350365
\end{array}
\]

The function is not monotone in $\beta$: it decreases from $+\infty$ as $\beta\to1^+$, reaches a numerical minimum
\[
\tau_*=1.559047119851174577\ldots\quad\text{at}\quad \beta_*=1.832528428892350107\ldots,
\]
and then increases to $\pi/2$. The certified bound $\tau_1>\frac32=1.5$ is therefore within $0.06$ of the true infimum; for $\beta=1.83$ one has $E_{1.83}(-1.55^{1.83})>0>E_{1.83}(-1.56^{1.83})$, so $\inf_\beta\tau_1(\beta)<1.56$. Near $\beta=2$, the numerical slopes $(\pi/2-\tau_1(2-\delta))/\delta$ for $\delta=10^{-3},10^{-4}$ are $0.12899395$ and $0.12926182$, approaching $S_*=0.1292915552$.

---

## 5. Scope, limitations and non-claims

- **Controlled object.** This report concerns only the scalar function $g_\beta(t)=E_\beta(-t^\beta)$ for $1<\beta<2$ that occurs as the stable-branch Jeans mode of the archived controlled model `smy57uud3/m3`. It does not construct a new cosmological model, alter the fractional operator, or revisit the derivation of the Jeans mode.
- **First zero only.** We prove that the first zero is the unique zero inside $(0,t_0(\beta))$. We make no claim about zeros at or beyond $t_0(\beta)$; the residue term in (1.1) oscillates with exponentially decaying amplitude, and $g_\beta$ can have further zeros for larger $t$ (not analysed here). The eventual negative algebraic tail of `m3` is neither needed nor re-proved.
- **Computer-assisted part.** The bound $\tau_1>\frac32$ uses a finite directed-rounding interval certificate for the elementary function $L(t,\beta)$ in `verify.py`. The analytic part of that reduction is self-contained; the certificate is deterministic and machine-checkable.
- **Numerical values.** The global minimum $(\beta_*,\tau_*)$ and the table are high-precision numerical evaluations and are not claimed as closed-form theorems. No fit to physical data and no literature-priority claim is made.
- **Endpoint $\beta\to1^+$ rate.** We prove divergence of $\tau_1(\beta)$ but do not prove a sharp asymptotic law as $\beta\to1^+$; numerically it grows slowly (e.g. $\tau_1(1.0001)=11.4192\ldots$), much slower than $t_0$.

---

## 6. Relation to archived work

The archived report `results/fractional_cosmology_findings/swarm_smy57uud3_m3/report.md` proved, in Theorem 1(d), that for $\tfrac12<\alpha<1$ the stable Jeans mode $E_{2\alpha}(-\tau^{2\alpha})$ has at least one zero and is eventually negative, and listed as open point (iv): "determine sharp estimates for the first zero in the $\frac12<\alpha<1$ stable branch." The present report settles that open point by proving the exact location interval $(0,t_0(\beta))$, the uniqueness and simplicity of the first zero in that interval, universal bounds $1<\tau_1$ and (certified) $\tau_1>\frac32$, endpoint limits, and the sharp derivative at $\beta=2$.

The only archived mathematical input is the Hankel representation (1.1) (m3, Lemma 1(4)) and the mode formula (1.4) (m3, Theorem 1(d)). No archived theorem is re-proved, and no other direction of the present swarm is duplicated.
