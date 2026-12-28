# Fractional Gram transition for the Riemann–Siegel theta function

**Member:** m6, swarm `smy59z6f0`  
**Board direction:** d5 (fractional calculus of the Riemann–Siegel theta/Gram function and Hardy's \(Z\)-function).  
**Status:** self-contained, unconditional theorem. The Riemann Hypothesis is neither assumed nor proved, and no statement about the zeros of \(\zeta\) or of Hardy's \(Z\)-function is claimed. No literature-priority claim is made.

---

## 0. Summary of the theorem

Let
\[
\theta(t)=\operatorname{Im}\log\Gamma\!\left(\frac14+\frac{it}{2}\right)-\frac{t}{2}\log\pi,
\qquad t\in\mathbb R,
\]
be the Riemann–Siegel theta function, where \(\log\Gamma\) is taken on the half-plane \(\operatorname{Re}z>0\) with its real value at \(z=\frac14\). Thus \(\theta(0)=0\), and set
\[
f(t):=\theta'(t)=\frac12\operatorname{Re}\psi\!\left(\frac14+\frac{it}{2}\right)-\frac12\log\pi ,
\]
where \(\psi=\Gamma'/\Gamma\) is the digamma function.

It is proved in Lemma 1 below that \(f\) is continuous and strictly increasing on \([0,\infty)\), that
\[
f(0)=\frac12\Bigl(\psi\!\left(\tfrac14\right)-\log\pi\Bigr)
=-\frac{\gamma}{2}-\frac{\pi}{4}-\frac32\log 2-\frac12\log\pi<0,
\]
that \(f(t)\to+\infty\) as \(t\to+\infty\), and hence that \(f\) has a unique positive zero \(t_0\). Consequently \(\theta\) decreases on \((0,t_0)\) and increases on \((t_0,\infty)\), is negative at its unique minimum, and has a unique positive zero \(g_0>t_0\), namely the Gram point satisfying \(\theta(g_0)=0\).

For \(\lambda>-1\) and \(t>0\), define
\[
H_\lambda(t):=\int_0^1 (1-u)^\lambda f(tu)\,du ,
\qquad
T(\lambda):=\text{the unique zero of }H_\lambda \text{ on }(0,\infty).
\tag{0.1}
\]
The existence and uniqueness of \(T(\lambda)\) are part of the theorem.

> **Main Theorem (fractional Gram transition).**
> 1. For every \(\lambda>-1\), \(H_\lambda\) is continuous and strictly increasing on \((0,\infty)\), with
>    \[
>    \lim_{t\downarrow0}H_\lambda(t)=\frac{f(0)}{\lambda+1}<0,
>    \qquad
>    \lim_{t\to\infty}H_\lambda(t)=+\infty,
>    \]
>    so \(T(\lambda)\in(0,\infty)\) is well defined.
> 2. The map \(\lambda\mapsto T(\lambda)\) is strictly increasing, continuous, and maps \((-1,\infty)\) bijectively onto \((t_0,\infty)\).
> 3. One has
>    \[
>    T(0)=g_0,
>    \qquad
>    \lim_{\lambda\downarrow-1}T(\lambda)=t_0,
>    \qquad
>    \lim_{\lambda\to\infty}T(\lambda)=+\infty .
>    \]
>    More precisely,
>    \[
>    \frac{T(\lambda)}{\lambda}\longrightarrow x_*\qquad(\lambda\to\infty),
>    \tag{0.2}
>    \]
>    where \(x_*>0\) is the unique solution of either equivalent equation
>    \[
>    K(x):=\int_0^\infty e^{-v}f(xv)\,dv=0
>    \quad\Longleftrightarrow\quad
>    \int_0^\infty e^{-r/x}f(r)\,dr=0 .
>    \tag{0.3}
>    \]
>    Numerically \(x_*=11.9148136370077\ldots\) (corroboration only).
> 4. At the boundary \(\lambda=-1\), the unsubtracted integral
>    \[
>    H_{-1}(t)=\int_0^1\frac{f(tu)}{1-u}\,du
>    \tag{0.4}
>    \]
>    diverges for every \(t\ne t_0\), and at \(t=t_0\) it is finite and strictly negative. Thus \(\lambda=-1\) is a genuine singular endpoint of the family (0.1).

The main consequences for fractional calculus are as follows.

> **Corollary 1 (fractional derivatives of \(\theta\)).**
> Let \(0<\alpha<1\), and let \(D_{0+}^\alpha\) and \({}^{C}D_{0+}^\alpha\) be the left-sided Riemann–Liouville and Caputo derivatives recalled in Section 1. Since \(\theta(0)=0\), both coincide on \(\theta\), and
> \[
> D_{0+}^\alpha\theta(t)
> ={}^{C}D_{0+}^\alpha\theta(t)
> =\frac{t^{1-\alpha}}{\Gamma(1-\alpha)}\,H_{-\alpha}(t)
> \qquad(t>0).
> \tag{0.5}
> \]
> Put \(\tau(\alpha):=T(-\alpha)\). Then \(D_{0+}^\alpha\theta\) has exactly one positive zero, namely \(\tau(\alpha)\), and
> \[
> D_{0+}^\alpha\theta(t)<0\quad(0<t<\tau(\alpha)),
> \qquad
> D_{0+}^\alpha\theta(t)>0\quad(t>\tau(\alpha)).
> \tag{0.6}
> \]
> The map \(\alpha\mapsto\tau(\alpha)\) is continuous and strictly decreasing from
> \[
> \lim_{\alpha\downarrow0}\tau(\alpha)=g_0,
> \qquad
> \lim_{\alpha\uparrow1}\tau(\alpha)=t_0,
> \tag{0.7}
> \]
> and maps \((0,1)\) bijectively onto \((t_0,g_0)\). In particular
> \[
> t_0<\tau(\alpha)<g_0\qquad(0<\alpha<1),
> \tag{0.8}
> \]
> and at the two distinguished points
> \[
> D_{0+}^\alpha\theta(t_0)<0<D_{0+}^\alpha\theta(g_0)
> \qquad(0<\alpha<1).
> \tag{0.9}
> \]

> **Corollary 2 (fractional integrals of \(\theta\)).**
> Let \(\alpha\ge0\), and let \(I_{0+}^\alpha\) be the left-sided Riemann–Liouville fractional integral (with \(I_{0+}^0=\mathrm{id}\)). Then
> \[
> I_{0+}^\alpha\theta(t)
> =\frac{t^{\alpha+1}}{\Gamma(\alpha+1)}\,H_\alpha(t)
> \qquad(t>0).
> \tag{0.10}
> \]
> Put \(\sigma(\alpha):=T(\alpha)\). Then \(I_{0+}^\alpha\theta\) has exactly one positive zero, namely \(\sigma(\alpha)\), with the same sign rule:
> \[
> I_{0+}^\alpha\theta(t)<0\quad(0<t<\sigma(\alpha)),
> \qquad
> I_{0+}^\alpha\theta(t)>0\quad(t>\sigma(\alpha)).
> \tag{0.11}
> \]
> The map \(\alpha\mapsto\sigma(\alpha)\) is continuous and strictly increasing from \(\sigma(0)=g_0\) onto \((g_0,\infty)\); in particular
> \[
> g_0<\sigma(\alpha)\qquad(\alpha>0),
> \qquad
> \lim_{\alpha\to\infty}\sigma(\alpha)=+\infty,
> \qquad
> \lim_{\alpha\to\infty}\frac{\sigma(\alpha)}{\alpha}=x_* .
> \tag{0.12}
> \]
> For every \(0<\alpha<1\) and every \(\beta>0\),
> \[
> t_0<\tau(\alpha)<g_0<\sigma(\beta),
> \qquad
> I_{0+}^\beta\theta(g_0)<0 .
> \tag{0.13}
> \]

Thus fractional differentiation of order \(0<\alpha<1\) moves the unique sign-change point of \(\theta\) continuously from the first positive zero \(g_0\) of \(\theta\) down to the critical point \(t_0\), while fractional integration moves it continuously from \(g_0\) to \(+\infty\). No fractional order in the stated ranges creates more than one positive zero.

---

## 1. Definitions and archived conventions

The left-sided Riemann–Liouville fractional integral and derivative of order \(\alpha>0\) used here are the operators fixed in the project volume `results/riemann_hypothesis_findings.tex`, Part I, formulas (1.4)–(1.6), and repeated in Part II, formulas (1.2)–(1.5):
\[
I_{0+}^\alpha h(t)
=\frac1{\Gamma(\alpha)}\int_0^t (t-s)^{\alpha-1}h(s)\,ds ,
\qquad
D_{0+}^\alpha h(t)=\frac{d^m}{dt^m}I_{0+}^{m-\alpha}h(t),
\quad m=\lceil\alpha\rceil ,
\]
\[
{}^{C}D_{0+}^\alpha h(t)=I_{0+}^{m-\alpha}h^{(m)}(t).
\tag{1.1}
\]
The archived Part I states immediately after (1.6) that for \(0<\alpha<1\) and \(h(0)=0\) the Riemann–Liouville and Caputo derivatives coincide; equivalently, the classical boundary-term identity
\[
D_{0+}^\alpha h(t)={}^{C}D_{0+}^\alpha h(t)+\frac{h(0+)}{\Gamma(1-\alpha)}t^{-\alpha}
\tag{1.2}
\]
(Part II, formula (1.5)) has zero boundary term when \(h(0)=0\). The only use of the archive in this report is these definitions and the quoted coincidence; no other archived theorem is used or re-proved. All fractional powers in (1.1) are powers of positive real numbers, so no branch choice arises.

The Riemann–Siegel theta function \(\theta\) and the standard special-function identities quoted below are classical external background; they are listed separately in `sources.md`.

---

## 2. Convexity of \(\theta\) and its two canonical points

### Lemma 1 (strict convexity and canonical zeros)

Let \(\theta\) and \(f=\theta'\) be as in Section 0. Then:

1. \(f\) is real-analytic and strictly increasing on \([0,\infty)\), with
   \[
   \theta''(t)=-\frac14\operatorname{Im}\psi'\!\left(\frac14+\frac{it}{2}\right)
   =\frac{t}{4}\sum_{n=0}^{\infty}
   \frac{n+\frac14}{\left((n+\frac14)^2+\frac{t^2}{4}\right)^2}
   >0\qquad(t>0).
   \tag{2.1}
   \]
2. \(f(0)=-\tfrac{\gamma}{2}-\tfrac{\pi}{4}-\tfrac32\log2-\tfrac12\log\pi<0\) and
   \[
   f(t)=\frac12\log\frac{t}{2\pi}+O(t^{-2})\longrightarrow+\infty
   \qquad(t\to+\infty).
   \tag{2.2}
   \]
   Hence \(f\) has a unique positive zero \(t_0>0\).
3. \(\theta(0)=0\), \(\theta\) is strictly decreasing on \((0,t_0)\) and strictly increasing on \((t_0,\infty)\), and
   \[
   \theta(t)=\frac t2\log\frac{t}{2\pi}-\frac t2-\frac{\pi}{8}+O(t^{-1})
   \longrightarrow+\infty\qquad(t\to+\infty).
   \tag{2.3}
   \]
   In particular \(\theta(t_0)<0\), and \(\theta\) has a unique positive zero \(g_0>t_0\).

#### Proof

For \(\operatorname{Re}z>0\),
\[
\psi'(z)=\sum_{n=0}^{\infty}\frac{1}{(z+n)^2}.
\tag{2.4}
\]
Put \(z=\frac14+\frac{it}{2}\) and \(a_n=n+\frac14>0\). Then
\[
\operatorname{Im}\frac{1}{(a_n+it/2)^2}
=-\frac{2a_n(t/2)}{\bigl(a_n^2+t^2/4\bigr)^2}<0\qquad(t>0).
\]
Since
\[
f'(t)=\theta''(t)
=\frac12\operatorname{Re}\!\left(\frac i2\psi'(z)\right)
=-\frac14\operatorname{Im}\psi'(z),
\]
summing (2.4) termwise gives (2.1), and \(\theta''(t)>0\) for all \(t>0\). Also \(\theta''(0)=0\), since \(\psi'(\frac14)\) is real; hence \(f\) is strictly increasing on \([0,\infty)\).

The value \(f(0)\) follows from the classical special value
\[
\psi\!\left(\tfrac14\right)=-\gamma-\frac{\pi}{2}\cot\frac{\pi}{4}-3\log 2
=-\gamma-\frac{\pi}{2}-3\log 2 .
\]
The asymptotic (2.2) follows from Stirling's expansion
\(\psi(z)=\log z-\frac{1}{2z}+O(|z|^{-2})\) in the sector \(|\arg z|<\pi-\delta\): with \(z=\frac14+\frac{it}{2}\) one has
\[
\operatorname{Re}\psi(z)=\log\frac t2+O(t^{-2}).
\]
Thus \(f\) increases strictly from a negative value at \(0\) to \(+\infty\), so it has a unique zero \(t_0>0\).

Since \(\theta(0)=0\) and \(\theta'=f<0\) on \((0,t_0)\), \(\theta\) is strictly decreasing there and \(\theta(t_0)<0\). It is strictly increasing on \((t_0,\infty)\). Finally (2.3) follows from Stirling's expansion of \(\log\Gamma\):
\[
\log\Gamma(z)=\Bigl(z-\frac12\Bigr)\log z-z+\frac12\log(2\pi)+O(|z|^{-1}),
\]
whose imaginary part with \(z=\frac14+\frac{it}{2}\) gives
\(\operatorname{Im}\log\Gamma(z)=\frac t2\log\frac t2-\frac t2-\frac{\pi}{8}+O(t^{-1})\), and subtracting \(\frac t2\log\pi\) yields (2.3). Hence \(\theta(t)\to+\infty\), so exactly one positive zero \(g_0\) exists, and it satisfies \(g_0>t_0\) because \(\theta<0\) on \((0,t_0]\). This proves Lemma 1. \(\square\)

---

## 3. The master weighted-mean family

We isolate the analysis of (0.1).

### Lemma 2 (unique weighted zero and monotonicity in \(\lambda\))

Let \(f:[0,\infty)\to\mathbb R\) be continuous and strictly increasing, with \(f(0)<0\) and \(\lim_{t\to\infty}f(t)=+\infty\). For every \(\lambda>-1\) and \(t>0\) put
\[
H_\lambda(t):=\int_0^1(1-u)^\lambda f(tu)\,du .
\tag{3.1}
\]
Then:

1. For every \(\lambda>-1\), \(H_\lambda\) is continuous and strictly increasing on \((0,\infty)\),
   \[
   \lim_{t\downarrow0}H_\lambda(t)=\frac{f(0)}{\lambda+1}<0,
   \qquad
   \lim_{t\to\infty}H_\lambda(t)=+\infty.
   \tag{3.2}
   \]
   Hence \(H_\lambda\) has a unique zero \(T(\lambda)\in(0,\infty)\).
2. If \(-1<\lambda_1<\lambda_2\), then \(T(\lambda_1)<T(\lambda_2)\).
3. \(T:(-1,\infty)\to(0,\infty)\) is continuous.

#### Proof

For fixed \(\lambda>-1\), the weight \((1-u)^\lambda\) is integrable on \([0,1]\) since \(\lambda>-1\), and \(f\) is continuous on \([0,t]\). If \(0<t_1<t_2\), then \(f(t_2u)>f(t_1u)\) for every \(u\in(0,1)\), so
\[
H_\lambda(t_2)-H_\lambda(t_1)
=\int_0^1(1-u)^\lambda\bigl(f(t_2u)-f(t_1u)\bigr)\,du>0 .
\]
Thus \(H_\lambda\) is strictly increasing. As \(t\downarrow0\), \(f(tu)\to f(0)\) uniformly in \(u\in[0,1]\), so dominated convergence gives the first limit in (3.2). For the second, take any \(u_0\in(0,1)\); then for \(u\in(u_0,1]\) one has \(tu\ge tu_0\), hence \(f(tu)\ge f(tu_0)\), and therefore
\[
H_\lambda(t)\ge f(tu_0)\int_{u_0}^1(1-u)^\lambda\,du\longrightarrow+\infty .
\]
The intermediate value theorem gives a unique root \(T(\lambda)\).

For monotonicity in \(\lambda\), write \(w_i(u):=(1-u)^{\lambda_i}\) and
\(Z_i:=\int_0^1w_i(u)\,du=1/(\lambda_i+1)\). Let \(\mu_i\) be the probability measure with density \(w_i/Z_i\). Put
\[
g(u):=f\bigl(T(\lambda_2)u\bigr),
\qquad
r(u):=\frac{w_2(u)}{w_1(u)}=(1-u)^{-(\lambda_2-\lambda_1)} .
\]
Then \(g\) is strictly increasing and \(r\) is strictly decreasing on \((0,1)\). The elementary rearrangement (Chebyshev) identity
\[
\mathbb E_{\mu_1}[rg]-\mathbb E_{\mu_1}[r]\,\mathbb E_{\mu_1}[g]
=\frac{1}{2Z_1^2}\int_0^1\!\!\int_0^1
w_1(u)w_1(v)\bigl(r(u)-r(v)\bigr)\bigl(g(u)-g(v)\bigr)\,du\,dv
\]
shows that the left side is strictly negative, because the two differences have opposite signs whenever \(u\ne v\). Since \(w_2=w_1r\), this says
\[
\mathbb E_{\mu_2}[g]
=\frac{\mathbb E_{\mu_1}[rg]}{\mathbb E_{\mu_1}[r]}
<\mathbb E_{\mu_1}[g] .
\]
At \(t=T(\lambda_2)\) we have \(H_{\lambda_2}(t)=Z_2\mathbb E_{\mu_2}[g]=0\). Hence \(\mathbb E_{\mu_1}[g]>0\), i.e. \(H_{\lambda_1}(T(\lambda_2))>0\). Since \(H_{\lambda_1}\) is strictly increasing and vanishes at \(T(\lambda_1)\), this forces \(T(\lambda_1)<T(\lambda_2)\).

Finally, \(H_\lambda(t)\) is continuous in \((\lambda,t)\in(-1,\infty)\times(0,\infty)\). Indeed, on a compact rectangle \(\lambda\in[a,b]\subset(-1,\infty)\), \(t\in[\delta,M]\), one has \((1-u)^\lambda\le (1-u)^a+(1-u)^b\) (taking \(a<0<b\) without loss), which is integrable, and \(f(tu)\) is bounded; dominated convergence gives joint continuity. If \(\lambda_j\to\lambda\), the monotonicity \(T(\lambda_j)\in[T(\lambda-\delta),T(\lambda+\delta)]\) for large \(j\) shows that \(T(\lambda_j)\) is bounded; any convergent subsequence has limit \(L\) satisfying \(H_\lambda(L)=0\), hence \(L=T(\lambda)\). Thus \(T(\lambda_j)\to T(\lambda)\), proving continuity. \(\square\)

### Lemma 3 (endpoint \( \lambda=-1 \), value at \(0\), and large-\(\lambda\) asymptotics)

With the notation of Lemma 2 and \(f=\theta'\) as in Lemma 1:

1. \(T(0)=g_0\).
2. \(\displaystyle \lim_{\lambda\downarrow-1}T(\lambda)=t_0\).
3. The function
   \[
   K(x):=\int_0^\infty e^{-v}f(xv)\,dv,\qquad x>0,
   \tag{3.3}
   \]
   is well defined, continuous and strictly increasing, with
   \(\lim_{x\downarrow0}K(x)=f(0)<0\) and \(\lim_{x\to\infty}K(x)=+\infty\). It has a unique zero \(x_*>0\), and
   \[
   \lim_{\lambda\to\infty}\frac{T(\lambda)}{\lambda}=x_* .
   \tag{3.4}
   \]
4. At \(\lambda=-1\), the integral \(H_{-1}(t)=\int_0^1(1-u)^{-1}f(tu)\,du\) diverges for every \(t\ne t_0\), while at \(t=t_0\)
   \[
   H_{-1}(t_0)=\int_0^1\frac{f(t_0(1-v))}{v}\,dv<0
   \tag{3.5}
   \]
   is finite. Hence \(H_{-1}\) has no zero on \((0,\infty)\).

#### Proof

**1.** Since \(\theta(0)=0\) and \(\theta(t)=\int_0^t f(s)\,ds\),
\[
H_0(t)=\int_0^1 f(tu)\,du=\frac{\theta(t)}{t}.
\]
Thus \(H_0(t)=0\) iff \(\theta(t)=0\), and the unique positive zero is \(g_0\). Hence \(T(0)=g_0\).

**2.** Let \(\lambda\downarrow-1\). If \(0<t<t_0\), then \(f(tu)\le f(t)<0\) for all \(u\in[0,1]\), so
\[
H_\lambda(t)\le\frac{f(t)}{\lambda+1}\longrightarrow-\infty .
\]
Thus \(H_\lambda(t)<0\) for \(\lambda\) close to \(-1\), and \(T(\lambda)>t\). If \(t>t_0\), choose \(\delta\in(0,1)\) so that \(t(1-\delta)>t_0\), and set \(\eta:=f(t(1-\delta))>0\). On \([1-\delta,1]\) we have \(f(tu)\ge\eta\), hence
\[
H_\lambda(t)\ge \eta\int_{1-\delta}^1(1-u)^\lambda\,du
+f(0)\int_0^{1-\delta}(1-u)^\lambda\,du
=\eta\,\frac{\delta^{\lambda+1}}{\lambda+1}
+f(0)\,\frac{1-\delta^{\lambda+1}}{\lambda+1}.
\]
As \(\lambda\downarrow-1\), the first term tends to \(+\infty\), while the second tends to \(-f(0)\log\delta\), a finite constant. Hence \(H_\lambda(t)\to+\infty\), so \(T(\lambda)<t\) for \(\lambda\) close to \(-1\). Letting \(t\uparrow t_0\) and \(t\downarrow t_0\) gives \(T(\lambda)\to t_0\).

**3.** By Lemma 1, \(f\) is continuous, strictly increasing, \(f(0)<0\), \(f(x)\to\infty\), and Stirling's formula gives the bound
\[
|f(t)|\le C\bigl(1+\log(e+t)\bigr)\qquad(t\ge0)
\tag{3.6}
\]
for some absolute \(C<\infty\). Hence for fixed \(x>0\), \(v\mapsto e^{-v}f(xv)\) is integrable on \((0,\infty)\), because for \(v\ge1\) it is bounded by \(e^{-v}\) times a linear function of \(\log v\). This proves that \(K(x)\) is well defined. Continuity in \(x\) follows by dominated convergence on compact \(x\)-intervals using (3.6). If \(0<x_1<x_2\), then \(f(x_2v)>f(x_1v)\) for every \(v>0\), and hence \(K(x_2)>K(x_1)\): \(K\) is strictly increasing. As \(x\downarrow0\), for \(0<x\le1\) one has \(f(0)\le f(xv)\le f(v)\), so dominated convergence using (3.6) yields \(K(x)\to f(0)\int_0^\infty e^{-v}\,dv=f(0)<0\). As \(x\to\infty\), for \(v\in[1,2]\) we have \(f(xv)\ge f(x)\), so
\[
K(x)\ge e^{-2}f(x)\longrightarrow+\infty .
\]
Thus \(K\) has a unique zero \(x_*>0\).

Now fix \(x>0\) and put \(t=\lambda x\). Substituting \(u=v/\lambda\) in (3.1) gives
\[
\lambda H_\lambda(\lambda x)
=\int_0^\lambda \left(1-\frac v\lambda\right)^\lambda f(xv)\,dv .
\tag{3.7}
\]
As \(\lambda\to\infty\), the integrand converges pointwise to \(e^{-v}f(xv)\), and it is dominated by
\(e^{-v}|f(xv)|\le C_x e^{-v}(1+\log(e+v))\), which is integrable. Hence, by dominated convergence,
\[
\lim_{\lambda\to\infty}\lambda H_\lambda(\lambda x)=K(x).
\tag{3.8}
\]
If \(0<x<x_*\), then \(K(x)<0\), so \(H_\lambda(\lambda x)<0\) for all sufficiently large \(\lambda\), which implies \(\lambda x<T(\lambda)\). If \(x>x_*\), then \(K(x)>0\), so \(H_\lambda(\lambda x)>0\) and \(T(\lambda)<\lambda x\) for large \(\lambda\). Therefore
\[
x\le\liminf_{\lambda\to\infty}\frac{T(\lambda)}{\lambda}
\le\limsup_{\lambda\to\infty}\frac{T(\lambda)}{\lambda}\le x'
\]
for every \(0<x<x_*<x'\). Letting \(x\uparrow x_*\) and \(x'\downarrow x_*\) proves (3.4). The equivalence of the two equations in (0.3) follows from the substitution \(r=xv\), which gives \(\int_0^\infty e^{-v}f(xv)\,dv=\frac1x\int_0^\infty e^{-r/x}f(r)\,dr\).

**4.** Substitute \(u=1-v\):
\[
H_{-1}(t)=\int_0^1\frac{f(t(1-v))}{v}\,dv .
\tag{3.9}
\]
If \(t\ne t_0\), then \(f(t)\ne0\); as \(v\downarrow0\), the numerator tends to \(f(t)\ne0\), so the integral diverges logarithmically to \(\operatorname{sign}(f(t))\cdot\infty\). If \(t=t_0\), then \(f(t_0)=0\) and \(f'(t_0)=\theta''(t_0)>0\) by (2.1), so
\[
f\bigl(t_0(1-v)\bigr)=-t_0 f'(t_0)v+O(v^2)
\qquad(v\downarrow0),
\]
and the quotient \(f(t_0(1-v))/v\) extends continuously to \(v=0\) with value \(-t_0f'(t_0)<0\). At \(v=1\) it equals \(f(0)<0\). Since also \(f(t_0(1-v))<0\) for every \(v\in(0,1]\) (because \(0<t_0(1-v)<t_0\) and \(f<0\) on \((0,t_0)\)), the integral in (3.5) is finite and strictly negative. This proves (3.5) and the last assertion. \(\square\)

### Proof of the Main Theorem

Part 1 is Lemma 2(1). Strict increase and continuity of \(T\) are Lemma 2(2)–(3). The three limits are Lemma 3(1), (2), (3). Since \(T\) is continuous and strictly increasing with \(\lim_{\lambda\downarrow-1}T(\lambda)=t_0\) and \(\lim_{\lambda\to\infty}T(\lambda)=+\infty\), its image is exactly \((t_0,\infty)\), giving the bijection assertion. Lemma 3(4) gives the singular endpoint statement. This proves the Main Theorem. \(\square\)

---

## 4. Fractional derivatives and integrals of \(\theta\)

### Proof of Corollary 1

Let \(0<\alpha<1\). Since \(\theta\) is smooth and \(\theta(0)=0\), the archived definitions (1.1) and the coincidence of RL and Caputo derivatives give
\[
D_{0+}^\alpha\theta(t)
={}^{C}D_{0+}^\alpha\theta(t)
=\frac{1}{\Gamma(1-\alpha)}\int_0^t(t-s)^{-\alpha}f(s)\,ds .
\]
Substitute \(s=tu\), \(ds=t\,du\):
\[
\int_0^t(t-s)^{-\alpha}f(s)\,ds
=t^{1-\alpha}\int_0^1(1-u)^{-\alpha}f(tu)\,du
=t^{1-\alpha}H_{-\alpha}(t),
\]
which is (0.5). The prefactor \(t^{1-\alpha}/\Gamma(1-\alpha)\) is strictly positive for \(t>0\), \(\alpha<1\). Since \(-1<-\alpha<0\), Lemma 2 gives that \(H_{-\alpha}(t)\) is strictly increasing with unique zero \(T(-\alpha)\), negative to its left and positive to its right. This proves (0.6) with \(\tau(\alpha)=T(-\alpha)\).

Because \(\lambda\mapsto T(\lambda)\) is strictly increasing and \(\alpha\mapsto-\alpha\) is strictly decreasing, \(\tau\) is strictly decreasing. By continuity and the endpoint limits \(T(0)=g_0\) and \(\lim_{\lambda\downarrow-1}T(\lambda)=t_0\),
\[
\lim_{\alpha\downarrow0}\tau(\alpha)=T(0)=g_0,
\qquad
\lim_{\alpha\uparrow1}\tau(\alpha)=\lim_{\lambda\downarrow-1}T(\lambda)=t_0 .
\]
The strict inequalities \(t_0<\tau(\alpha)<g_0\) follow from
\(-1<-\alpha<0\) and the strict increase of \(T\). The sign assertions (0.9) follow by evaluating (0.6) at \(t_0<\tau(\alpha)\) and \(g_0>\tau(\alpha)\). This proves Corollary 1. \(\square\)

### Proof of Corollary 2

For \(\alpha>0\), use \(\theta(s)=\int_0^s f(v)\,dv\) and Fubini's theorem (all integrands are continuous on compact simplices):
\[
\int_0^t(t-s)^{\alpha-1}\theta(s)\,ds
=\int_0^t f(v)\int_v^t(t-s)^{\alpha-1}\,ds\,dv
=\frac1\alpha\int_0^t(t-v)^\alpha f(v)\,dv .
\]
Dividing by \(\Gamma(\alpha)\) and substituting \(v=tu\) yields
\[
I_{0+}^\alpha\theta(t)
=\frac{1}{\Gamma(\alpha+1)}\int_0^t(t-v)^\alpha f(v)\,dv
=\frac{t^{\alpha+1}}{\Gamma(\alpha+1)}\int_0^1(1-u)^\alpha f(tu)\,du
=\frac{t^{\alpha+1}}{\Gamma(\alpha+1)}H_\alpha(t),
\]
which is (0.10). At \(\alpha=0\), \(I_{0+}^0\theta=\theta\) and (0.10) reads \(tH_0(t)=\theta(t)\), consistent with \(H_0(t)=\theta(t)/t\). Since the prefactor is strictly positive, the sign rule (0.11) and the unique zero \(\sigma(\alpha)=T(\alpha)\) follow from Lemma 2. Because \(\alpha\mapsto T(\alpha)\) is strictly increasing on \([0,\infty)\), \(\sigma(0)=g_0\), and \(\sigma(\alpha)>g_0\) for \(\alpha>0\). Lemma 3(3) gives \(\sigma(\alpha)=T(\alpha)\to\infty\) and \(\sigma(\alpha)/\alpha=T(\alpha)/\alpha\to x_*\). Finally (0.13) is the combination of \(t_0<\tau(\alpha)<g_0<\sigma(\beta)\), and \(I_{0+}^\beta\theta(g_0)<0\) follows from (0.11) since \(g_0<\sigma(\beta)\). This proves Corollary 2. \(\square\)

---

## 5. Numerical corroboration

The companion script `verify.py` (run from this directory as `python3 verify.py`) performs deterministic checks with `mpmath`; its saved output is `verify_output.txt` and ends with `ALL CHECKS PASSED`. The checks corroborate, but do not replace, the analytic proof. Representative values:

| quantity | value |
|---|---|
| \(t_0\) (unique zero of \(\theta'\)) | \(6.289835988836902779665\ldots\) |
| \(g_0\) (unique positive zero of \(\theta\)) | \(17.845599540410860816826\ldots\) |
| \(\theta(t_0)\) | \(-3.5309728290166074377\ldots\) |
| \(x_*\) from (0.3) | \(11.914813637007734529192\ldots\) |

Sample values of the fractional root map:
\[
\begin{array}{c|cccccc}
\lambda & -0.9 & -0.3 & 0.5 & 1 & 2 & 5\\ \hline
T(\lambda) & 7.4138356359 & 14.3307613394 & 23.7386997409 & 29.6553920375 & 41.5219442014 & 77.2088542387
\end{array}
\]
The script also checks:
* the closed form of \(\theta'(0)\) and positivity of \(\theta''\) on a grid;
* residuals \(|H_\lambda(T(\lambda))|\) and monotonicity of \(T(\lambda)\);
* for \(\alpha=0.25,0.5,0.75\), the signs \(D_{0+}^\alpha\theta(t_0)<0<D_{0+}^\alpha\theta(g_0)\) and the zero residuals;
* for \(\alpha=0.5,1,2\), the signs \(I_{0+}^\alpha\theta(g_0)<0\) and zero residuals;
* the endpoint limit \(T(-1+\varepsilon)\to t_0\) along \(\varepsilon=10^{-1},10^{-2},10^{-3}\);
* the asymptotic ratios \(T(\lambda)/\lambda\) along \(\lambda=5,10,20\) approaching \(x_*\).

The decimal values are floating-point corroboration, not certified interval enclosures, and are not used in the proof.

---

## 6. Scope, limitations, and what is not claimed

* **Riemann Hypothesis.** RH is neither assumed nor proved; no statement is made about the location of zeros of \(\zeta\), about Hardy's \(Z\)-function, or about Gram's law. The object studied is the deterministic Riemann–Siegel theta phase \(\theta(t)\) alone.
* **Range of fractional orders.** The master family \(H_\lambda\) is considered for all \(\lambda>-1\). It yields all Riemann–Liouville fractional integrals \(I_{0+}^\alpha\theta\) for \(\alpha\ge0\), and all Riemann–Liouville/Caputo fractional derivatives of orders \(0<\alpha<1\). At \(\alpha=1\) the derivative is the ordinary \(\theta'\), whose zero \(t_0\) is recovered as the limit \(\lim_{\alpha\uparrow1}\tau(\alpha)\); the unsubtracted \(H_{-1}\) integral itself diverges away from \(t_0\). Derivatives of order \(\alpha>1\) (where boundary terms at \(0\) appear) and derivatives of \(\theta'\) are not treated here. Complex orders and other base points are also not treated.
* **Relation to archived open questions.** The archived volumes and follow-up reports listed in the project do not treat the Riemann–Siegel theta function or fractional derivatives of it; this report therefore addresses the separate board direction d5 rather than re-proving an archived theorem. It uses only the archived definitions of the Riemann–Liouville and Caputo operators (Part I, (1.4)–(1.6); Part II, (1.2)–(1.5)), quoted in Section 1 and separated in `sources.md`.
* **Numerics.** The script gives deterministic floating-point corroboration only, not a certified proof of the numerical values of \(t_0,g_0,x_*\). The proof of the theorem is independent of those numerical values.
* **No literature-priority claim.** The classical special-function identities used in Lemma 1 are standard; the weighted-mean theorem, its endpoint/asymptotic analysis, and the fractional Gram-transition corollaries are proved here directly. No claim of priority in the literature is made.
