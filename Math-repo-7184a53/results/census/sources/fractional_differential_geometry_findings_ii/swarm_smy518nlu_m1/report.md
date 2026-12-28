# Failure of positivity for the scalar spectral fractional heat semigroup on $S^1$ at every order $s>1$

**Member:** `m1` — **swarm:** `smy518nlu` — **direction:** `d1` (Part I, open point "Exact positivity range $1<s<2$").

**Status.** Complete, self-contained proof of one narrow theorem. All statements below are proved; the deterministic script `verify.py` (output in `verify_output.txt`) checks the symbolic identities and high-precision numerical inequalities. No claim of literature priority is made; provenance is separated in `sources.md`.

---

## 1. Setting and conventions

Let $S^1=\mathbb R/2\pi\mathbb Z$ with its standard flat metric and measure $dx$. The Hodge (Laplace--Beltrami) Laplacian on functions is the nonnegative operator
$$
\Delta_0 e^{imx}=m^2e^{imx}\qquad(m\in\mathbb Z).
$$
This is exactly the convention of the archived volume Part I, Section "Conventions, function spaces, and spectral calculus" and "Tori and spheres" (`results/fractional_differential_geometry_findings.tex`, conventions (0.1) and the paragraph on $\mathbb T^n$ with $n=1$).

For $s>0$, the spectral fractional Laplacian is defined by the Borel functional calculus $F_s(\lambda)=\lambda^s$ for $\lambda>0$, $F_s(0)=0$:
$$
\Delta_0^s e^{imx}=|m|^{2s}e^{imx}\quad(m\in\mathbb Z),\qquad
\Delta_0^s 1=0.
$$
The associated scalar spectral heat semigroup is $P_s(t):=e^{-t\Delta_0^s}$, $t\ge0$. For $t>0$ it is given by convolution with the smooth kernel
$$
(P_s(t)f)(x)=\int_{S^1} k_s(t,x-y)f(y)\,dy,\qquad
k_s(t,z)=\frac{1}{2\pi}\sum_{m\in\mathbb Z}e^{-t|m|^{2s}}e^{imz}.
\tag{1.1}
$$
Indeed, for each fixed $t>0$ and each $N\ge0$, $\sum_m |m|^N e^{-t|m|^{2s}}<\infty$, so the Fourier series and all its derivatives converge uniformly; the kernel is $C^\infty$ in $z$ and reproduces the Fourier multiplier $e^{-t|m|^{2s}}$ on $e^{inx}$. (This is the same kernel used in archived Proposition 3.5; the factor $1/(2\pi)$ does not affect signs.)

We say that $P_s(t)$ is **positivity preserving** if $f\ge0$ (a.e.) implies $P_s(t)f\ge0$ (a.e.). For a smooth kernel, positivity preserving for all $t>0$ is equivalent to $k_s(t,\cdot)\ge0$ for all $t>0$.

The archived Proposition 3.5 of Part I proves:
* for $0<s\le1$ and every $t>0$, $k_s(t,\cdot)\ge0$ (by Bernstein subordination);
* for every $s\ge2$, there exists $t>0$ with $k_s(t,\pi)<0$.

The open point is the exact behavior for $1<s<2$. The theorem below settles it (in fact it covers every $s>1$ at once).

---

## 2. Main theorem

### Theorem 2.1 (positivity fails for every order $s>1$)

Let $s>1$ be real and set
$$
a:=2^{2s}>4.
$$
Let $\varphi\in C^\infty(S^1)$ be the nonnegative trigonometric polynomial
$$
\varphi(x):=(1+\cos x)^2=\frac32+2\cos x+\frac12\cos 2x.
\tag{2.1}
$$
Then for every $t>0$,
$$
\bigl(P_s(t)\varphi\bigr)(\pi)
=\frac32-2e^{-t}+\frac12e^{-a t}.
\tag{2.2}
$$
Consequently:
1. For every $t$ with
   $$
   0<t<\frac{2(a-4)}{a^2-4},
   \tag{2.3}
   $$
   one has $\bigl(P_s(t)\varphi\bigr)(\pi)<0$; hence $P_s(t)$ is not positivity preserving.
2. Equivalently, for each such $t$ the integral kernel $k_s(t,\cdot)$ of (1.1) takes a strictly negative value somewhere on $S^1$.

In particular, for every $s\in(1,2)$ (and, by the same argument, for every $s>1$), the scalar spectral fractional heat semigroup on $S^1$ fails to preserve positivity.

### Corollary 2.2 (exact positivity range on $S^1$)

For the scalar spectral fractional heat semigroup $P_s(t)=e^{-t\Delta_0^s}$ on $S^1$ with $s>0$:
* $P_s(t)$ is positivity preserving (with a nonnegative smooth kernel) for all $t>0$ if and only if $0<s\le1$.

The sufficiency $0<s\le1$ and the failure for $s\ge2$ are the archived Proposition 3.5; Theorem 2.1 supplies the missing failure for $1<s<2$ (and a uniform alternative proof for all $s>1$). No re-proof of the archived $0<s\le1$ or $s\ge2$ assertions is claimed here.

---

## 3. Proof of Theorem 2.1

### Lemma 3.1 (elementary exponential bound)

For every real $u\ge0$,
$$
0\le e^{-u}\le 1-u+\frac{u^2}{2}.
\tag{3.1}
$$

**Proof.** Left inequality is the positivity of the exponential. For the right inequality put $h(u):=1-u+\frac{u^2}{2}-e^{-u}$. Then $h(0)=0$, $h'(0)=0$, and
$$
h''(u)=1-e^{-u}\ge0\qquad(u\ge0).
$$
Hence $h'\ge0$ and $h\ge0$ on $[0,\infty)$. $\square$

### Lemma 3.2 (spectral action on $\varphi$)

For every $s>0$ and every $t\ge0$, with $a=2^{2s}$,
$$
\Delta_0^s\varphi=2\cos x+\frac{a}{2}\cos 2x,
\qquad
P_s(t)\varphi=\frac32+2e^{-t}\cos x+\frac a2 e^{-at}\cos 2x.
\tag{3.2}
$$
In particular $\Delta_0^s\varphi(\pi)=-2+\frac a2=-2+2^{2s-1}$.

**Proof.** By (2.1), $\varphi=\frac32+2\cos x+\frac12\cos 2x$. The constant mode satisfies $\Delta_0^s1=0$; the modes satisfy $\Delta_0^s\cos(mx)=|m|^{2s}\cos(mx)$ for $m\ge1$ because $\Delta_0^s e^{\pm imx}=|m|^{2s}e^{\pm imx}$. Hence
$$
\Delta_0^s\varphi=2\cdot1^{2s}\cos x+\frac12\cdot2^{2s}\cos 2x=2\cos x+\frac a2\cos2x.
$$
Applying $P_s(t)=e^{-t\Delta_0^s}$ multiplies the modes $\cos(mx)$ by $e^{-t|m|^{2s}}$: the constant mode is unchanged, the $m=1$ mode by $e^{-t}$, the $m=2$ mode by $e^{-4^s t}=e^{-at}$. This gives (3.2). $\square$

### Lemma 3.3 (sign of the explicit semigroup value)

Let $a>4$ and
$$
g_a(t):=\frac32-2e^{-t}+\frac12e^{-at}\qquad(t\ge0).
\tag{3.3}
$$
Then for every $0<t<\dfrac{2(a-4)}{a^2-4}$ one has $g_a(t)<0$. More precisely, at $t_*:=\dfrac{a-4}{a^2-4}$,
$$
g_a(t_*)\le -\frac{(a-4)^2}{4(a^2-4)}<0.
\tag{3.4}
$$
Moreover $g_a(0)=0$ and $g_a'(0)=2-\frac a2<0$.

**Proof.** Apply (3.1) to $u=t$ and to $u=at$ (both nonnegative):
$$
\begin{aligned}
g_a(t)
&\le \frac32-2\Bigl(1-t+\frac{t^2}{2}\Bigr)
   +\frac12\Bigl(1-at+\frac{a^2t^2}{2}\Bigr)\\
&=\Bigl(2-\frac a2\Bigr)t+\Bigl(\frac{a^2}{4}-1\Bigr)t^2\\
&=-\frac{a-4}{2}\,t+\frac{a^2-4}{4}\,t^2
=\frac t4\Bigl((a^2-4)t-2(a-4)\Bigr).
\end{aligned}
\tag{3.5}
$$
If $a>4$, then $a^2-4>0$, and the bracket is strictly negative exactly when $t<2(a-4)/(a^2-4)$. Evaluating the quadratic upper bound at $t_*=(a-4)/(a^2-4)$ yields
$$
\frac{t_*}{4}\bigl((a-4)-2(a-4)\bigr)
=-\frac{(a-4)^2}{4(a^2-4)}<0,
$$
which is (3.4). The derivative assertions are immediate from differentiating (3.3) at $t=0$. $\square$

### Proof of Theorem 2.1

Let $s>1$, so $a=2^{2s}>2^2=4$. Let $\varphi(x)=(1+\cos x)^2$. Then $\varphi(x)\ge0$ for all $x\in S^1$ (and $\varphi(\pi)=0$).

By Lemma 3.2, evaluating (3.2) at $x=\pi$ (where $\cos\pi=-1$ and $\cos 2\pi=1$) gives
$$
\bigl(P_s(t)\varphi\bigr)(\pi)=\frac32-2e^{-t}+\frac12e^{-at}=g_a(t).
$$
By Lemma 3.3, for every $t$ satisfying (2.3), this number is strictly negative. Hence $P_s(t)\varphi$ is not nonnegative even though $\varphi\ge0$. Therefore $P_s(t)$ is not positivity preserving.

For part 2, assume for contradiction that $k_s(t,z)\ge0$ for every $z\in S^1$. Then by (1.1),
$$
(P_s(t)\varphi)(\pi)=\int_{S^1} k_s(t,\pi-y)\varphi(y)\,dy\ge0,
$$
because $k_s(t,\pi-\cdot)\ge0$ and $\varphi\ge0$. This contradicts $(P_s(t)\varphi)(\pi)<0$. Since $k_s(t,\cdot)$ is continuous and not identically zero (its integral over $S^1$ is $1$, the zero-mode term), it must take a strictly negative value somewhere. This proves Theorem 2.1. $\square$

---

## 4. Sharpness, exact endpoint, and consistency checks

### 4.1 The endpoint $s=1$

At $s=1$ we have $a=4$. Writing $y=e^{-t}\in(0,1)$,
$$
2g_4(t)=3-4y+y^4=(y-1)^2(y^2+2y+3)>0\qquad(0<t<\infty).
\tag{4.1}
$$
Thus the test function $\varphi$ is strictly positive at the cutoff order $s=1$, consistent with the archived positivity theorem for the ordinary heat semigroup. For $s>1$, $a>4$, and the negative time window (2.3) has length
$$
\frac{2(a-4)}{a^2-4}=\frac{2\log 4}{3}\,(s-1)+O\bigl((s-1)^2\bigr)>0,
$$
which shrinks to $0$ as $s\downarrow1$. This explains why the failure is invisible at moderately large times near $s=1$ and why the numerical search must look at small times.

### 4.2 Explicit negative value

For each $s>1$, choosing
$$
t_*:=\frac{a-4}{a^2-4}=\frac{4^{s-1}-1}{4^{2s-1}-1}>0,
\qquad a=4^s,
$$
gives the fully explicit bound
$$
\bigl(e^{-t_*\Delta_0^s}\varphi\bigr)(\pi)
=g_a(t_*)
\le -\frac{(a-4)^2}{4(a^2-4)}
=-\frac{(4^{s-1}-1)^2}{4^{2s-1}-1}
<0.
\tag{4.2}
$$
Indeed, $a^2-4=16^s-4=4(4^{2s-1}-1)$ and $(a-4)^2=(4^s-4)^2=16(4^{s-1}-1)^2$, so $(a-4)^2/[4(a^2-4)]=(4^{s-1}-1)^2/(4^{2s-1}-1)$. For $s=3/2$: $4^{s-1}=2$ and $4^{2s-1}=16$, so the bound is $-1/15$, while $g_a(t_*)=-0.07769086\ldots<-1/15$, consistent with (4.2).

The endpoint formula (4.1), and the numbers $g_a(t_*)$ for a grid of orders, are checked in `verify.py`.

### 4.3 What is and is not proved about the kernel at the antipodal point

Theorem 2.1 proves rigorously that $k_s(t,\cdot)$ is negative somewhere for suitable small $t$. It does not claim the specific value $k_s(t,\pi)<0$ for every $s\in(1,2)$; the archived proof gives $k_s(t_s,\pi)<0$ for $s\ge2$. High-precision evaluations recorded in `verify.py` corroborate negativity of the kernel on a grid at $t=t_*$ and of $k_s(t,\pi)$ for some deterministic tested times $t$; these are numerical corroboration only, not part of the proof.

---

## 5. Verification

`verify.py` is deterministic (fixed symbolic expressions and fixed numerical grids). It checks:
1. the trigonometric identity (2.1);
2. the symbolic spectral computations (3.2) and the derivative identity $g_a'(0)=2-a/2$;
3. the algebra of the quadratic upper bound (3.5) and its evaluation at $t_*$, including the simplification (4.2);
4. the endpoint factorization (4.1);
5. high-precision (60-digit) evaluations of $g_a(t_*)$, of the quadratic bound, and of $g_a$ on a grid inside $(0,t_*)$ for many $s>1$ (including $s\downarrow1$, $s\in(1,2)$, $s=2$, and large $s$);
6. consistency checks at $s=1$ and $s<1$ (positivity of the test-function value) and the explicit convolution/Fourier value;
7. a deterministic Fourier-series evaluation of $k_s(t,z)$ corroborating negative kernel values.

The saved output ends with `ALL CHECKS PASSED`.
