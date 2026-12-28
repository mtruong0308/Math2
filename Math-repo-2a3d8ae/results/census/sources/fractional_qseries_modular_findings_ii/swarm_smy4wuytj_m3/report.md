# The $q\to1^-$ limit of fractional $q$-operators and of $q$-Mittag-Leffler solutions

**Swarm:** `smy4wuytj`, member `m3` (direction `d4`).  
**Topic:** Open Question 3 of the first volume, part attributed to the previous `m3`: the limit as $q\to1^-$ of the Al-Salam fractional $q$-integral $I_q^\alpha$, the Riemann-Liouville and Caputo fractional $q$-derivatives $D_q^\alpha,{}^CD_q^\alpha$, and of the $q$-Mittag-Leffler solutions of fractional $q$-difference equations, beyond the termwise limit of the series.

**Conventions.** Throughout $0<q<1$, logarithms are natural, $q^z=e^{z\log q}$, and $x^\alpha=e^{\alpha\log x}$ for $x>0$. The parameter ranges are $\alpha>0$ and $\beta>0$ unless stated otherwise; the limiting base is $q\to1^-$. All convergence statements are as $q\to1^-$ with $q\in(0,1)$.

---

## 0. Summary of results and their status

We prove the following unconditional theorems (complete proofs in §§2–6; imported classical facts are collected in §1 and in `sources.md`).

1. **Fractional $q$-integral on analytic and continuous data.** For every $\alpha>0$ and every $f$ analytic on $|z|<R$ (or merely $f\in C[0,X]$), $I_q^\alpha f\to I^\alpha f$ as $q\to1^-$, uniformly on compact subsets of the domain (Theorem 3.1, Theorem 3.2). On analytic data the proof is a dominated-convergence argument based on the sharp coefficient bound
   $$0<\frac{\Gamma_q(n+1)}{\Gamma_q(n+\alpha+1)}=\frac{(1-q)^\alpha}{(q^{n+1};q)_\alpha}\le \frac1{\Gamma_q(\alpha+1)}.$$
   On continuous data one uses positivity of the Al-Salam kernel, the uniform operator norm bound
   $\|I_q^\alpha\|_{C[0,X]\to C[0,X]}\le X^\alpha/\Gamma_q(\alpha+1)$,
   and the Weierstrass approximation theorem.

2. **Integer Jackson derivatives on $C^m$ data.** For $m\ge1$ and $0<q<1$ there is a positive finite Borel measure $\mu_{q,m}$ on $[q^m,1]$ of total mass $[m]_q!/m!$ such that
   $$D_q^m f(x)=\int_{[q^m,1]} f^{(m)}(xs)\,d\mu_{q,m}(s),\qquad f\in C^m([0,X]),\ 0<x\le X.$$
   Consequently $D_q^m f\to f^{(m)}$ uniformly on $[0,X]$ (Theorem 4.1, Theorem 4.2). On analytic data we have an explicit $O(1-q)$ rate on compact subsets of the disc of analyticity (Proposition 4.3).

3. **Riemann-Liouville and Caputo fractional $q$-derivatives.**
   For $f$ analytic on $|z|<R$, every noninteger $\alpha>0$ with $m=\lfloor\alpha\rfloor+1$ satisfies
   $${}^CD_q^\alpha f\to{}^CD^\alpha f,\qquad D_q^\alpha f\to D^\alpha f\qquad(q\to1^-)$$
   uniformly on compact subsets of $(0,R)$ (Theorem 5.2). For $0<\alpha<1$ and $f\in C^1[0,X]$, the same statements hold with $${}^CD_q^\alpha f\to{}^CD^\alpha f$$ uniformly on $[0,X]$ and $D_q^\alpha f\to D^\alpha f$ uniformly on compact subsets of $(0,X]$ (Theorem 5.3). Thus the critical order range $0<\alpha<1$ is covered both on analytic germs and on $C^1$ (in particular compactly supported smooth) data.

4. **$q$-Mittag-Leffler functions and solutions, beyond termwise limits.** For all $\alpha,\beta>0$,
   $$E^{(q)}_{\alpha,\beta}(z)=\sum_{n=0}^\infty\frac{z^n}{\Gamma_q(\alpha n+\beta)}\ \longrightarrow\ E_{\alpha,\beta}(z)=\sum_{n=0}^\infty\frac{z^n}{\Gamma(\alpha n+\beta)}$$
   **locally uniformly on $\mathbb C$** as $q\to1^-$ (Theorem 6.2), with uniform Cauchy coefficient bounds on every fixed disc. Consequently, for every $\lambda\in\mathbb C$ and all $j\ge0$,
   $$\frac{d^j}{dx^j}\left[x^{\beta-1}E^{(q)}_{\alpha,\beta}(\lambda x^\alpha)\right]\longrightarrow \frac{d^j}{dx^j}\left[x^{\beta-1}E_{\alpha,\beta}(\lambda x^\alpha)\right]$$
   locally uniformly on $(0,\infty)$, and the fractional $q$-difference equations converge to the classical Riemann-Liouville and Caputo equations (Corollary 6.3). The fixed-$q$ disc of convergence of $E^{(q)}_{\alpha,\beta}$ has radius $(1-q)^{-\alpha}\to\infty$, so the finite-$q$ domains exhaust $\mathbb C$ (Lemma 6.1).

5. **Explicit rates in representative cases.** For the $q$-exponential ($\alpha=\beta=1$) we prove
   $$\left|\log E^{(q)}_{1,1}(z)-z\right|\le \frac{R^2(1-q)}{2(1-R(1-q))}\qquad(|z|\le R),$$
   hence $|E^{(q)}_{1,1}(z)-e^z|=O(1-q)$ locally uniformly (Proposition 6.4). For $I_q^1$ on $C^1$ data we prove the explicit estimate
   $$\left|I_q^1 f(x)-\int_0^x f(t)\,dt\right|\le \frac{x^2(1-q)}{1+q}\,\|f'\|_\infty$$
   (Proposition 6.5). Sharp rates for general $\alpha,\beta$ are not claimed and remain open.

**Scope and limitations.** (i) All claims are for real $q\in(0,1)$ and real order $\alpha>0$; complex $q$ near $1$ is not treated. (ii) We prove convergence for analytic data, for $C^0$ data for the integral, for $C^m$ data for integer derivatives, and for $C^1$ data for $0<\alpha<1$. We do not study general $\alpha\in(1,\infty)$ on arbitrary $C^m$ data except the analytic case; such extensions are not needed for the settled question but remain natural further work. (iii) No modularity, arithmetic or coefficient-asymptotic statement is made here.

---

## 1. Definitions and imported facts

### 1.1 The operators

For $0<q<1$ and $z\in\mathbb C$ set
$$[z]_q=\frac{1-q^z}{1-q},\qquad (a;q)_n=\prod_{k=0}^{n-1}(1-aq^k),\qquad (a;q)_\infty=\prod_{k=0}^\infty(1-aq^k).$$
For $\alpha\in\mathbb C$ we use the meromorphic extension
$$(a;q)_\alpha=\frac{(a;q)_\infty}{(aq^\alpha;q)_\infty}.$$
The $q$-Gamma function is
$$\Gamma_q(z)=\frac{(1-q)^{1-z}(q;q)_\infty}{(q^z;q)_\infty},\qquad z\in\mathbb C\setminus\{0,-1,-2,\dots\},$$
with $\Gamma_q(z+1)=[z]_q\Gamma_q(z)$, $\Gamma_q(1)=\Gamma_q(2)=1$ and
$$\frac1{\Gamma_q(z)}=(1-q)^{z-1}\frac{(q^z;q)_\infty}{(q;q)_\infty}. \tag{1.1}$$

The Jackson derivative and Jackson integral are
$$(D_qf)(x)=\frac{f(x)-f(qx)}{(1-q)x}\quad(x\ne0),\qquad D_qx^n=[n]_q x^{n-1}, \tag{1.2}$$
$$\int_0^x f(t)\,d_qt:=x(1-q)\sum_{k=0}^\infty q^k f(xq^k). \tag{1.3}$$

For $\alpha>0$ the Al-Salam fractional $q$-integral is
$$(I_q^\alpha f)(x)=\frac{x^{\alpha-1}}{\Gamma_q(\alpha)}\int_0^x (qt/x;q)_{\alpha-1}f(t)\,d_qt,\qquad x>0, \tag{1.4}$$
and we set $I_q^\alpha f(0)=0$ for $\alpha>0$. For $\alpha>0$, with $m=\lfloor\alpha\rfloor+1$ when $\alpha\notin\mathbb N$ and $m=\alpha$ when $\alpha\in\mathbb N$, the Riemann-Liouville and Caputo fractional $q$-derivatives are
$$D_q^\alpha f=D_q^m I_q^{m-\alpha}f,\qquad {}^CD_q^\alpha f=I_q^{m-\alpha}D_q^mf. \tag{1.5}$$
In particular, for $0<\alpha<1$,
$$D_q^\alpha f=D_qI_q^{1-\alpha}f,\qquad {}^CD_q^\alpha f=I_q^{1-\alpha}D_qf. \tag{1.6}$$

The corresponding classical operators on $(0,\infty)$ are
$$I^\alpha f(x)=\frac1{\Gamma(\alpha)}\int_0^x (x-t)^{\alpha-1}f(t)\,dt,\qquad
D^\alpha f=\frac{d^m}{dx^m}I^{m-\alpha}f,\qquad {}^CD^\alpha f=I^{m-\alpha}f^{(m)}. \tag{1.7}$$

### 1.2 Imported facts

We use the following standard facts, identified explicitly in `sources.md`.

* **(F1) Archived diagonal and equation formulas.** From the first-volume report of member `m3` (and the classical Al-Salam–Agarwal calculus) we import, for $0<q<1$:
  $$I_q^\alpha x^\beta=\frac{\Gamma_q(\beta+1)}{\Gamma_q(\beta+\alpha+1)}x^{\beta+\alpha}\quad(\Re\beta>-1,\ \alpha>0), \tag{1.8}$$
  $$D_q^\alpha x^n=\frac{\Gamma_q(n+1)}{\Gamma_q(n+1-\alpha)}x^{n-\alpha}\quad(\alpha\notin\mathbb N), \tag{1.9}$$
  and on analytic germs $f(z)=\sum_{n\ge0}a_nz^n$,
  $$I_q^\alpha f(x)=\sum_{n=0}^\infty a_n\frac{\Gamma_q(n+1)}{\Gamma_q(n+\alpha+1)}x^{n+\alpha},\qquad
  D_q^\alpha f(x)=\sum_{n=0}^\infty a_n\frac{\Gamma_q(n+1)}{\Gamma_q(n+1-\alpha)}x^{n-\alpha}, \tag{1.10}$$
  together with the Caputo–Riemann-Liouville relation (for $\alpha\notin\mathbb N$, $m=\lfloor\alpha\rfloor+1$)
  $${}^CD_q^\alpha f(x)=D_q^\alpha f(x)-\sum_{k=0}^{m-1}\frac{D_q^kf(0)}{\Gamma_q(k+1-\alpha)}x^{k-\alpha}. \tag{1.11}$$
  Also imported are the definition and convergence of $E^{(q)}_{\alpha,\beta}$ of the first-volume report, including the identity
  $$E^{(q)}_{1,1}(z)=\frac{1}{((1-q)z;q)_\infty}\qquad(|z|<(1-q)^{-1}). \tag{1.12}$$
  The formulas (1.8)–(1.10) are precisely the classical Al-Salam–Agarwal diagonal action; their proofs in the archive use the $q$-beta integral and the $q$-Gauss summation. We do not re-prove them here.

* **(F2) Limit of the $q$-Gamma function.** $\displaystyle \lim_{q\to1^-}\Gamma_q(z)=\Gamma(z)$ locally uniformly on $\Re z>0$ (DLMF 5.18.10; Gasper–Rahman §1.10). In particular, for every fixed $z>0$, $\Gamma_q(z)\to\Gamma(z)\in(0,\infty)$ and $1/\Gamma_q(z)\to1/\Gamma(z)$. Since $1/\Gamma_q$ and $1/\Gamma$ are entire functions, the reciprocal limit holds locally uniformly on $\mathbb C$ as well (Zeros of $1/\Gamma_q$ occur at the poles $0,-1,-2,\dots$ of $\Gamma_q$; see (1.1)).

* **(F3) Monotonicity of $\Gamma_q(x)$ in $q$.** If $0<q<r<1$, then $\Gamma_q(x)<\Gamma_r(x)$ for $0<x<1$ or $x>2$ (and the inequality is reversed for $1<x<2$); $\Gamma_q(1)=\Gamma_q(2)=1$ (DLMF 5.18.8–5.18.9). We only use the case $x>2$.

* **(F4) Classical fractional calculus on analytic germs.** For $f(z)=\sum a_nz^n$ analytic on $|z|<R$ and $0<x<R$,
  $$I^\alpha f(x)=\sum_{n=0}^\infty a_n\frac{\Gamma(n+1)}{\Gamma(n+\alpha+1)}x^{n+\alpha},\qquad
  D^\alpha f(x)=\sum_{n=0}^\infty a_n\frac{\Gamma(n+1)}{\Gamma(n+1-\alpha)}x^{n-\alpha}\quad(\alpha\notin\mathbb N), \tag{1.13}$$
  and ${}^CD^\alpha f(x)=\sum_{n\ge m}a_n\frac{\Gamma(n+1)}{\Gamma(n+1-\alpha)}x^{n-\alpha}$. These are the standard monomial formulas of Riemann–Liouville and Caputo calculus (Kilbas–Srivastava–Trujillo, Ch. 2), the first obtained from the beta integral and the others by termwise differentiation/integration.

* **(F5) Standard analysis.** We use the Weierstrass approximation theorem for continuous functions on compact intervals; Cauchy's coefficient estimates and the Weierstrass theorem on locally uniform convergence of holomorphic functions (with all derivatives); the ratio test and Stirling's asymptotic for the classical Gamma function, which imply that $E_{\alpha,\beta}(z)=\sum z^n/\Gamma(\alpha n+\beta)$ is entire of order $1/\alpha$.

---

## 2. A monotonicity lemma and sharp coefficient bounds

**Lemma 2.1.** Fix $0<q<1$ and $\alpha>0$. The function $a\mapsto(q^a;q)_\alpha$ is strictly increasing on $(0,\infty)$.

*Proof.* We have $(q^a;q)_\alpha=(q^a;q)_\infty/(q^{a+\alpha};q)_\infty$, and both products converge absolutely and are positive for $a>0$. Differentiating the logarithm,
$$\frac{d}{da}\log(q^a;q)_\alpha
=(-\log q)\left[\sum_{j=0}^\infty \frac{q^{a+j}}{1-q^{a+j}}
-\sum_{j=0}^\infty \frac{q^{a+\alpha+j}}{1-q^{a+\alpha+j}}\right].$$
The derivative with respect to $u$ of $\varphi(u)=q^u/(1-q^u)$ equals $(\log q)q^u/(1-q^u)^2<0$, so $\varphi$ is strictly decreasing. Hence every term of the first sum is strictly larger than the corresponding term of the second sum, the bracket is positive and $-\log q>0$. Thus the derivative is positive. $\square$

**Corollary 2.2 (coefficient bounds).** For $n\in\mathbb N_0$, $\alpha>0$, $0<q<1$, put
$$R_n^{(\alpha)}(q):=\frac{\Gamma_q(n+1)}{\Gamma_q(n+\alpha+1)}.$$
Then
$$R_n^{(\alpha)}(q)=\frac{(1-q)^\alpha}{(q^{n+1};q)_\alpha},\qquad
0<R_n^{(\alpha)}(q)\le R_0^{(\alpha)}(q)=\frac{1}{\Gamma_q(\alpha+1)}, \tag{2.1}$$
and $R_n^{(\alpha)}(q)$ is strictly decreasing in $n$. For the classical coefficients
$c_n^{(\alpha)}:=\Gamma(n+1)/\Gamma(n+\alpha+1)$ one has
$$0<c_n^{(\alpha)}\le c_0^{(\alpha)}=\frac{1}{\Gamma(\alpha+1)}. \tag{2.2}$$

*Proof.* Using (1.1),
$$\frac{\Gamma_q(n+1)}{\Gamma_q(n+\alpha+1)}
=(1-q)^\alpha\frac{(q^{n+\alpha+1};q)_\infty}{(q^{n+1};q)_\infty}
=\frac{(1-q)^\alpha}{(q^{n+1};q)_\alpha}.$$
By Lemma 2.1 the denominator $(q^{n+1};q)_\alpha$ increases with $n$, so $R_n^{(\alpha)}(q)$ decreases. At $n=0$,
$$R_0^{(\alpha)}(q)=\frac{(1-q)^\alpha}{(q;q)_\alpha}
=\frac{(1-q)^\alpha(q^{\alpha+1};q)_\infty}{(q;q)_\infty}
=\frac1{\Gamma_q(\alpha+1)}.$$
Finally $c_{n+1}^{(\alpha)}/c_n^{(\alpha)}=(n+1)/(n+\alpha+1)<1$, which gives (2.2). $\square$

We shall also use the general ratio identity, valid for $a>0,\ \alpha>0$:
$$\frac{\Gamma_q(a)}{\Gamma_q(a+\alpha)}=\frac{(1-q)^\alpha}{(q^a;q)_\alpha}. \tag{2.3}$$

---

## 3. The limit $I_q^\alpha\to I^\alpha$

### 3.1 Analytic data

**Theorem 3.1.** Let $\alpha>0$ and let $f(z)=\sum_{n=0}^\infty a_nz^n$ be analytic in $|z|<R$ with $0<R\le\infty$. Then for every $0<x<R$,
$$\lim_{q\to1^-} I_q^\alpha f(x)
=\lim_{q\to1^-}\sum_{n=0}^\infty a_n R_n^{(\alpha)}(q)x^{n+\alpha}
=\sum_{n=0}^\infty a_n c_n^{(\alpha)}x^{n+\alpha}
=I^\alpha f(x). \tag{3.1}$$
More precisely, for every $q_0\in(0,1)$ and every $x_1\in(0,R)$,
$$\lim_{q\to1^-}\sup_{0\le x\le x_1}\left|I_q^\alpha f(x)-I^\alpha f(x)\right|=0. \tag{3.2}$$

*Proof.* The series representation is (1.10). By Corollary 2.2, for $q\in[q_0,1)$
$$\left|a_nR_n^{(\alpha)}(q)x^{n+\alpha}\right|
\le |a_n|\,\frac{1}{\Gamma_q(\alpha+1)}\,x_1^\alpha x_1^n
\le C\,|a_n|\,x_1^n,$$
where $C=\sup_{q\in[q_0,1)}1/\Gamma_q(\alpha+1)<\infty$ because $\Gamma_q(\alpha+1)\to\Gamma(\alpha+1)>0$. Since $x_1<R$, the power series $\sum |a_n|x_1^n$ converges, so the sequence is dominated by a summable sequence independent of $q$ and $x\in[0,x_1]$. For each fixed $n$, (F2) gives $R_n^{(\alpha)}(q)\to c_n^{(\alpha)}$. Termwise passage to the limit and the classical series (1.13) yield (3.1)–(3.2) by dominated convergence. $\square$

### 3.2 Continuous data and the operator norm

For $f\in C[0,X]$ and $x>0$, inserting (1.3) into (1.4) gives the positive-kernel representation
$$(I_q^\alpha f)(x)=\frac{x^\alpha(1-q)}{\Gamma_q(\alpha)}
\sum_{k=0}^\infty q^k (q^{k+1};q)_{\alpha-1} f(xq^k), \tag{3.3}$$
where every weight $w_k(q):=(1-q)q^k(q^{k+1};q)_{\alpha-1}/\Gamma_q(\alpha)$ is positive. By (1.8) with $\beta=0$,
$$(I_q^\alpha 1)(x)=\frac{x^\alpha}{\Gamma_q(\alpha+1)},\qquad
\sum_{k=0}^\infty w_k(q)=\frac{1}{\Gamma_q(\alpha+1)}. \tag{3.4}$$
Here $1$ denotes the constant function; this identity holds for $x>0$ and both sides vanish at $x=0$ (our convention). Therefore, for $x\in[0,X]$,
$$\left|I_q^\alpha f(x)\right|\le \|f\|_{C[0,X]}\,\frac{X^\alpha}{\Gamma_q(\alpha+1)}. \tag{3.5}$$
The classical operator satisfies the analogous bound $\|I^\alpha\|_{C[0,X]\to C[0,X]}\le X^\alpha/\Gamma(\alpha+1)$.

**Theorem 3.2.** Let $\alpha>0$, $X>0$ and $f\in C[0,X]$. Then
$$\lim_{q\to1^-}\sup_{0\le x\le X}|I_q^\alpha f(x)-I^\alpha f(x)|=0. \tag{3.6}$$
In particular, the conclusion holds on compactly supported continuous functions by restriction.

*Proof.* Let $\varepsilon>0$. By the Weierstrass approximation theorem choose a polynomial $p$ with $\|f-p\|_{C[0,X]}<\varepsilon$. By Theorem 3.1, applied to the entire polynomial $p$ with $x_1=X<R=\infty$, we have $\|I_q^\alpha p-I^\alpha p\|_{C[0,X]}\to0$. Using (3.5) and its classical analogue,
$$\|I_q^\alpha f-I^\alpha f\|_\infty
\le \|I_q^\alpha\|\,\|f-p\|_\infty
+\|I_q^\alpha p-I^\alpha p\|_\infty
+\|I^\alpha\|\,\|p-f\|_\infty.$$
The first and third terms are at most $C\varepsilon$ and $C'\varepsilon$ uniformly in $q$ close to $1$ (because $\Gamma_q(\alpha+1)\to\Gamma(\alpha+1)$), and the middle term tends to $0$. Letting $q\to1^-$ and then $\varepsilon\downarrow0$ proves (3.6). $\square$

---

## 4. Integer Jackson derivatives

### 4.1 A positive measure representation for $D_q^m$

We first record the monomial rule, a special case of (1.10) for integer order:
$$D_q^m x^n=
\begin{cases}
\displaystyle\prod_{j=0}^{m-1}[n-j]_q\,x^{n-m},& n\ge m,\\[1ex]
0,&0\le n<m.
\end{cases} \tag{4.1}$$
Hence $D_q^m(x^m/m!)=\frac{[m]_q!}{m!}$, where $[m]_q!:=\prod_{k=1}^m[k]_q=\Gamma_q(m+1)$.

**Theorem 4.1 (positive measure representation).** Let $m\in\mathbb N$, $0<q<1$. There exists a positive finite Borel measure $\mu_{q,m}$ on $[q^m,1]$ with
$$\mu_{q,m}([q^m,1])=\frac{[m]_q!}{m!} \tag{4.2}$$
such that for every $X>0$, every $f\in C^m([0,X])$ and every $x\in(0,X]$,
$$D_q^m f(x)=\int_{[q^m,1]} f^{(m)}(xs)\,d\mu_{q,m}(s). \tag{4.3}$$

*Proof.* We prove by induction on $m$. For $m=1$,
$$D_qf(x)=\frac{f(x)-f(qx)}{(1-q)x}=\frac{1}{(1-q)x}\int_{qx}^x f'(u)\,du=\frac1{1-q}\int_q^1 f'(xs)\,ds, \tag{4.4}$$
so we may take $d\mu_{q,1}(s)=\mathbf 1_{[q,1]}(s)\,ds/(1-q)$; its mass is $1=[1]_q!/1!$.

Suppose (4.3) holds for $m$ with measure $\mu=\mu_{q,m}$. Put $h=D_q^mf$. Then $h(x)=\int_{[q^m,1]}f^{(m)}(xs)\,d\mu(s)$ and, by differentiation under the integral sign (legitimate since $f^{(m+1)}$ is continuous on $[0,X]$ and $s\in[q^m,1]$ is bounded),
$$h'(x)=\int_{[q^m,1]} s\,f^{(m+1)}(xs)\,d\mu(s).$$
Applying (4.4) to $h$ gives
$$D_q^{m+1}f(x)=D_qh(x)=\frac1{1-q}\int_q^1 h'(xt)\,dt
=\frac1{1-q}\int_q^1\int_{[q^m,1]} s\,f^{(m+1)}(xts)\,d\mu(s)\,dt. \tag{4.5}$$
Let $\mu_{q,m+1}$ be the pushforward of the positive measure
$\frac{1}{1-q}\mathbf 1_{[q,1]}(t)\,dt\otimes s\,d\mu(s)$ under $(t,s)\mapsto ts$. Its support lies in $[q^{m+1},1]$, and (4.5) is (4.3) for $m+1$. Its total mass is determined by testing against $f(x)=x^{m+1}/(m+1)!$: the right side of (4.3) equals $\mu_{q,m+1}([q^{m+1},1])\cdot1$, while the left side equals $D_q^{m+1}(x^{m+1}/(m+1)!)=[m+1]_q!/(m+1)!$ by (4.1). This proves (4.2) for $m+1$. $\square$

**Theorem 4.2 (uniform convergence on $C^m$).** Let $m\ge1$, $X>0$ and $f\in C^m([0,X])$. Then
$$\lim_{q\to1^-}\sup_{0\le x\le X}\left|D_q^m f(x)-f^{(m)}(x)\right|=0. \tag{4.6}$$
In particular, the conclusion holds for compactly supported $C^m$ functions by restriction.

*Proof.* By (4.3) and (4.2), for $x\in[0,X]$,
$$\left|D_q^mf(x)-f^{(m)}(x)\right|
\le \int_{[q^m,1]}\left|f^{(m)}(xs)-f^{(m)}(x)\right|d\mu_{q,m}(s)
+\left|\frac{[m]_q!}{m!}-1\right|\left|f^{(m)}(x)\right|. \tag{4.7}$$
For $s\in[q^m,1]$ and $x\in[0,X]$ one has $xs\in[0,X]$ and $|xs-x|\le(1-q^m)X\to0$ as $q\to1^-$. Since $f^{(m)}$ is uniformly continuous on $[0,X]$, the first integral is uniformly small for $q$ close to $1$. Also $[m]_q!=\prod_{k=1}^m(1+q+\dots+q^{k-1})\to m!$, so the second term tends to $0$ uniformly. At $x=0$ we use the continuous extension $D_q^mf(0):=\lim_{x\downarrow0}D_q^mf(x)$ (which for $f\in C^m$ exists by (4.3) and equals $[m]_q!f^{(m)}(0)/m!$); the same bound (4.7) then holds with $x=0$, and the mass factor tends to $1$. $\square$

### 4.2 Analytic data and an explicit rate

**Proposition 4.3.** Let $f(z)=\sum_{n=0}^\infty a_nz^n$ be analytic in $|z|<R$, $m\in\mathbb N$, and $0<X<R$. Then
$$\sup_{0\le x\le X}\left|D_q^m f(x)-f^{(m)}(x)\right|\le C_{m,X,R}\,(1-q), \tag{4.8}$$
with a constant depending only on $m,X,R$ and $f$.

*Proof.* By (1.10) and (4.1),
$$D_q^mf(x)=\sum_{n=m}^\infty a_n P_n(q)x^{n-m},\qquad
P_n(q)=\prod_{j=0}^{m-1}[n-j]_q,\qquad
f^{(m)}(x)=\sum_{n=m}^\infty a_n n^{\underline m}x^{n-m}.$$
For $0<q<1$ and $k\ge1$,
$$0\le k-[k]_q=\sum_{i=0}^{k-1}(1-q^i)\le (1-q)\sum_{i=0}^{k-1}i\le \frac{k(k-1)}{2}(1-q).$$
For nonnegative numbers $A_j=n-j$ and $B_j=[n-j]_q\le A_j$,
$$\prod_{j=0}^{m-1}A_j-\prod_{j=0}^{m-1}B_j
\le \sum_{j=0}^{m-1}(A_j-B_j)\prod_{\ell\ne j}A_\ell
\le (1-q)\sum_{j=0}^{m-1}\frac{(n-j)(n-j-1)}{2}\prod_{\ell\ne j}(n-\ell)
\le C_m'(1-q)n^{m+1}.$$
Choose $r$ with $X<r<R$. Since $f$ is analytic on $|z|<R$, there is $M_r<\infty$ with $|a_n|\le M_r r^{-n}$ for all $n$. Therefore, for $x\in[0,X]$,
$$\left|D_q^mf(x)-f^{(m)}(x)\right|
\le C_m'(1-q)\sum_{n=m}^\infty |a_n|\,n^{m+1}x^{n-m}
\le C_m'(1-q)M_r\sum_{n=m}^\infty n^{m+1}X^{n-m}r^{-n}.$$
The last series converges, giving (4.8). $\square$

**Remark 4.4 (sharpness of regularity).** The $C^1$ hypothesis in Theorem 4.2 for $m=1$ cannot be dropped: for $f(x)=|x-1|$ and $x=1$ one has $D_qf(1)=-1$ for every $q\in(0,1)$ while $f'(1)$ does not exist. In contrast, Theorem 3.2 for the integral operator requires only continuity. No sharp constant in (4.8) is claimed.

---

## 5. Riemann-Liouville and Caputo fractional $q$-derivatives

### 5.1 A parameter-dependent analytic continuity lemma

**Lemma 5.1.** Let $R>0$, $q_0\in(0,1)$ and $\beta>0$. Suppose that for $q\in[q_0,1)$ the functions $g_q(z)=\sum_{n=0}^\infty b_n(q)z^n$ are analytic in $|z|<R$, that $b_n(q)\to b_n$ as $q\to1^-$ for every $n$, and that for every $r\in(0,R)$,
$$M_r:=\sup_{q\in[q_0,1)}\max_{|z|\le r}|g_q(z)|<\infty. \tag{5.1}$$
Let $g(z)=\sum b_nz^n$. Then for every $0<x<R$, $I_q^\beta g_q(x)\to I^\beta g(x)$, uniformly on compact subsets of $(0,R)$.

*Proof.* Fix $r\in(0,R)$ with $r>x$. By Cauchy's estimates, $|b_n(q)|\le M_r r^{-n}$ for all $n$ and $q\in[q_0,1)$. Using the series (1.10) for $I_q^\beta g_q$ and Corollary 2.2,
$$\left|b_n(q)R_n^{(\beta)}(q)x^{n+\beta}\right|\le M_rC_\beta\,(x/r)^n x^\beta, \qquad C_\beta:=\sup_{q\in[q_0,1)}\frac1{\Gamma_q(\beta+1)}<\infty.$$
The bounding series in $n$ converges. Since $b_n(q)\to b_n$ and $R_n^{(\beta)}(q)\to c_n^{(\beta)}$ for each $n$, dominated convergence yields $I_q^\beta g_q(x)\to\sum b_nc_n^{(\beta)}x^{n+\beta}=I^\beta g(x)$. The same domination is uniform for $x\le x_1<r$, which yields locally uniform convergence. $\square$

### 5.2 Analytic data

**Theorem 5.2.** Let $\alpha>0$, $\alpha\notin\mathbb N$, $m=\lfloor\alpha\rfloor+1$, and let $f(z)=\sum a_nz^n$ be analytic in $|z|<R$. Then for $0<x<R$,
$$\lim_{q\to1^-}{}^CD_q^\alpha f(x)={}^CD^\alpha f(x),\qquad
\lim_{q\to1^-}D_q^\alpha f(x)=D^\alpha f(x), \tag{5.2}$$
and both limits are uniform on compact subsets of $(0,R)$. For $\alpha=m\in\mathbb N$ one has $D_q^m f\to f^{(m)}$ uniformly on compact subsets of $(0,R)$ by Proposition 4.3.

*Proof.* Put $g_q=D_q^mf$. By (4.1),
$$g_q(z)=\sum_{n=m}^\infty a_n\Big(\prod_{j=0}^{m-1}[n-j]_q\Big)z^{n-m},\qquad
g(z):=f^{(m)}(z)=\sum_{n=m}^\infty a_n\,n^{\underline m}z^{n-m}.$$
The coefficients $\prod_{j=0}^{m-1}[n-j]_q$ lie in $[0,n^{\underline m}]$ and tend to $n^{\underline m}$ as $q\to1^-$. For $|z|\le r<R$,
$$\sum_{n=m}^\infty |a_n|\,n^{\underline m}r^{n-m}<\infty$$
(choose $r<\rho<R$ and use $|a_n|\le C_\rho\rho^{-n}$), so (5.1) holds and $g_q\to g$ locally uniformly by dominated convergence. By (1.5), ${}^CD_q^\alpha f=I_q^{m-\alpha}g_q$; Lemma 5.1 with $\beta=m-\alpha>0$ gives
$${}^CD_q^\alpha f(x)\longrightarrow I^{m-\alpha}f^{(m)}(x)={}^CD^\alpha f(x).$$
Next, by (1.11),
$$D_q^\alpha f(x)={}^CD_q^\alpha f(x)+\sum_{k=0}^{m-1}\frac{D_q^kf(0)}{\Gamma_q(k+1-\alpha)}x^{k-\alpha}. \tag{5.3}$$
Since $D_q^kf(0)=a_k[k]_q!\to a_k\,k!=f^{(k)}(0)$ and $\Gamma_q(k+1-\alpha)\to\Gamma(k+1-\alpha)\ne0$ (because $\alpha\notin\mathbb N$), the finite sum in (5.3) tends to $\sum_{k=0}^{m-1}f^{(k)}(0)x^{k-\alpha}/\Gamma(k+1-\alpha)$. Together with the classical termwise formula (1.13) and the Caputo expression, this gives the second limit in (5.2). Uniformity on compact subsets of $(0,R)$ follows from the same estimates. $\square$

### 5.3 The critical range $0<\alpha<1$ on $C^1$ data

**Theorem 5.3.** Let $0<\alpha<1$, $X>0$ and $f\in C^1([0,X])$. Then
$$\lim_{q\to1^-}\sup_{0\le x\le X}\left|{}^CD_q^\alpha f(x)-{}^CD^\alpha f(x)\right|=0, \tag{5.4}$$
and for every $0<a<X$,
$$\lim_{q\to1^-}\sup_{a\le x\le X}\left|D_q^\alpha f(x)-D^\alpha f(x)\right|=0. \tag{5.5}$$

*Proof.* By (1.6), ${}^CD_q^\alpha f=I_q^{1-\alpha}(D_qf)$. Let $g_q=D_qf$ and $g=f'$. By Theorem 4.2 with $m=1$, $\|g_q-g\|_{C[0,X]}\to0$. Let $\beta=1-\alpha\in(0,1)$. By Theorem 3.2 applied to the fixed continuous function $g$, $\|I_q^\beta g-I^\beta g\|_{C[0,X]}\to0$, and by (3.5),
$$\|I_q^\beta g_q-I_q^\beta g\|_\infty\le \frac{X^\beta}{\Gamma_q(\beta+1)}\|g_q-g\|_\infty\to0.$$
Hence $I_q^\beta g_q\to I^\beta g={}^CD^\alpha f$ uniformly on $[0,X]$, proving (5.4). For the Riemann-Liouville derivative, the archived identity (1.11) with $m=1$ gives
$$D_q^\alpha f(x)={}^CD_q^\alpha f(x)+\frac{f(0)}{\Gamma_q(1-\alpha)}x^{-\alpha}. \tag{5.6}$$
Since $\Gamma_q(1-\alpha)\to\Gamma(1-\alpha)$ and $x^{-\alpha}$ is bounded on $[a,X]$, (5.5) follows from (5.4). $\square$

---

## 6. $q$-Mittag-Leffler functions and solutions

For $\alpha,\beta>0$ define
$$E^{(q)}_{\alpha,\beta}(z)=\sum_{n=0}^\infty\frac{z^n}{\Gamma_q(\alpha n+\beta)},\qquad
E_{\alpha,\beta}(z)=\sum_{n=0}^\infty\frac{z^n}{\Gamma(\alpha n+\beta)}. \tag{6.1}$$
We denote the coefficients by
$$c_n(q)=c_n^{(\alpha,\beta)}(q):=\frac1{\Gamma_q(\alpha n+\beta)},\qquad
c_n=c_n^{(\alpha,\beta)}:=\frac1{\Gamma(\alpha n+\beta)}>0.$$

**Lemma 6.1 (fixed $q$ radius).** For every fixed $0<q<1$,
$$\frac{c_{n+1}(q)}{c_n(q)}
=\frac{\Gamma_q(\alpha n+\beta)}{\Gamma_q(\alpha n+\alpha+\beta)}
=\frac{(1-q)^\alpha}{(q^{\alpha n+\beta};q)_\alpha}\ \longrightarrow\ (1-q)^\alpha\qquad(n\to\infty). \tag{6.2}$$
Hence $E^{(q)}_{\alpha,\beta}$ is analytic for $|z|<(1-q)^{-\alpha}$ and diverges for $|z|>(1-q)^{-\alpha}$. (This radius statement is already recorded in the first-volume report; (6.2) is displayed for later use.)

### 6.1 Local uniform convergence on $\mathbb C$

**Theorem 6.2.** Let $\alpha>0$, $\beta>0$. As $q\to1^-$,
$$E^{(q)}_{\alpha,\beta}(z)\longrightarrow E_{\alpha,\beta}(z) \tag{6.3}$$
locally uniformly on $\mathbb C$. More quantitatively, for every $R>0$ there exist $q_0\in(0,1)$ and $M_R<\infty$ such that
$$|c_n(q)|\le \frac{M_R}{(R+1)^n}\qquad\text{for all }n\ge0,\ q\in[q_0,1), \tag{6.4}$$
and for $|z|\le R$,
$$\left|E^{(q)}_{\alpha,\beta}(z)-E_{\alpha,\beta}(z)\right|\longrightarrow0
\quad\text{uniformly in }|z|\le R. \tag{6.5}$$

*Proof.* Fix $R>0$ and put $R':=R+1$. Choose $q_0\in(0,1)$ so close to $1$ that
$$R'<(1-q_0)^{-\alpha}. \tag{6.6}$$
Then for every $q\in[q_0,1)$ the radius $(1-q)^{-\alpha}\ge(1-q_0)^{-\alpha}>R'$, so $E^{(q)}_{\alpha,\beta}$ is analytic on the closed disc $|z|\le R'$.

Choose $N\in\mathbb N_0$ so large that $\alpha N+\beta>2$. For $n\ge N$ and $q\in[q_0,1)$, if $q>q_0$ then (F3) applied to $x=\alpha n+\beta>2$ gives $\Gamma_{q_0}(x)<\Gamma_q(x)$, hence
$$0<c_n(q)=\frac1{\Gamma_q(\alpha n+\beta)}\le\frac1{\Gamma_{q_0}(\alpha n+\beta)}=c_n(q_0); \tag{6.7}$$
the inequality is equality at $q=q_0$. For $0\le n<N$, the finitely many coefficients $c_n(q)$ are bounded on $q\in[q_0,1)$ because $\Gamma_q(\alpha n+\beta)\to\Gamma(\alpha n+\beta)>0$ by (F2). Setting
$$B:=\max_{0\le n<N}\ \sup_{q\in[q_0,1)}c_n(q)<\infty,$$
we obtain, for $|z|\le R'$ and $q\in[q_0,1)$,
$$|E^{(q)}_{\alpha,\beta}(z)|
\le\sum_{n=0}^{N-1}c_n(q)R'^n+\sum_{n=N}^\infty c_n(q_0)R'^n
\le B\sum_{n=0}^{N-1}R'^n+E^{(q_0)}_{\alpha,\beta}(R')=:M_R<\infty. \tag{6.8}$$
Here the last sum is finite by Lemma 6.1 and (6.6). Since the coefficients $c_n(q)$ are positive, Cauchy's estimates on the circle $|z|=R'$ give
$$0<c_n(q)\le \frac{M_R}{R'^n}\qquad(n\ge0,\ q\in[q_0,1)),$$
which is (6.4).

The classical function $E_{\alpha,\beta}$ is entire (F5) and has positive coefficients; hence $M_R^0:=E_{\alpha,\beta}(R')<\infty$ and Cauchy's estimates give $0<c_n\le M_R^0/R'^n$. For $|z|\le R$,
$$\left|E^{(q)}_{\alpha,\beta}(z)-E_{\alpha,\beta}(z)\right|
\le\sum_{n=0}^\infty |c_n(q)-c_n|R^n. \tag{6.9}$$
The summands satisfy
$$|c_n(q)-c_n|R^n\le (M_R+M_R^0)\left(\frac{R}{R'}\right)^n,$$
a summable dominating sequence independent of $q$, while for each fixed $n$, $c_n(q)\to c_n$ by (F2). Dominated convergence in (6.9) gives (6.5). Since $R>0$ is arbitrary, (6.3) follows. $\square$

### 6.2 Convergence of solutions and of the fractional equations

**Corollary 6.3.** Let $\alpha,\beta>0$ and $\lambda\in\mathbb C$. Define
$$y^{(q)}(x):=x^{\beta-1}E^{(q)}_{\alpha,\beta}(\lambda x^\alpha),\qquad
y(x):=x^{\beta-1}E_{\alpha,\beta}(\lambda x^\alpha),\qquad x>0.$$
Then for every compact interval $[a,b]\subset(0,\infty)$ and every $j\ge0$,
$$\frac{d^j}{dx^j}y^{(q)}\longrightarrow \frac{d^j}{dx^j}y\qquad(q\to1^-) \tag{6.10}$$
uniformly on $[a,b]$. Moreover,
$$D_q^\alpha y^{(q)}(x)\longrightarrow D^\alpha y(x)
=\lambda y(x)+\frac{x^{\beta-1-\alpha}}{\Gamma(\beta-\alpha)} \tag{6.11}$$
(for $\beta=\alpha$ interpret $1/\Gamma(0)=0$), and for $0<\alpha<1$ the Caputo solution
$y^{(q)}_0(x)=E^{(q)}_{\alpha,1}(\lambda x^\alpha)$ satisfies
${}^CD_q^\alpha y^{(q)}_0=\lambda y^{(q)}_0$, $y^{(q)}_0(0)=1$, and converges together with all derivatives on compact subsets of $(0,\infty)$ to the classical Caputo solution $E_{\alpha,1}(\lambda x^\alpha)$.

*Proof.* On any compact interval $[a,b]\subset(0,\infty)$ the set
$K=\{\lambda x^\alpha:x\in[a,b]\}$ is compact in $\mathbb C$. Choose a disc $D$ containing $K$ and so small that $D\subset\{|z|\le R'\}$ for some fixed $R'$, and let $q_0$ be close enough to $1$ that $(1-q)^{-\alpha}>R'$ for $q\in[q_0,1)$ (Theorem 6.2). On $D$ all $E^{(q)}_{\alpha,\beta}$ are holomorphic for $q\in[q_0,1)$ and converge uniformly to the holomorphic function $E_{\alpha,\beta}$. By the Weierstrass theorem on holomorphic functions, all derivatives in $z$ converge uniformly on compact subsets of $D$. Composing with $z=\lambda x^\alpha$ and using the chain rule (all factors are smooth on $(0,\infty)$) gives (6.10).

For (6.11), the first-volume Theorem 6.1 (whose termwise proof uses only the diagonal identity (1.8) and is valid verbatim for complex $\lambda$) gives, for fixed $q$,
$$D_q^\alpha y^{(q)}(x)=\lambda y^{(q)}(x)+\frac{x^{\beta-1-\alpha}}{\Gamma_q(\beta-\alpha)}. \tag{6.12}$$
Letting $q\to1^-$ and using (6.10) and (F2) yields (6.11). The right side of (6.11) is the standard Riemann-Liouville identity for $x^{\beta-1}E_{\alpha,\beta}(\lambda x^\alpha)$, obtained by applying (1.13) termwise; see also Kilbas–Srivastava–Trujillo for the classical Mittag-Leffler solution theorem. The Caputo statement for $0<\alpha<1$ follows from the archived identity ${}^CD_q^\alpha y^{(q)}_0=\lambda y^{(q)}_0$ (Theorem 6.1 of the first-volume report) and the same locally uniform convergence. $\square$

### 6.3 Explicit rate for the $q$-exponential

**Proposition 6.4.** Let $R>0$ and assume $0<q<1$ satisfies $R(1-q)<1$. Then for $|z|\le R$,
$$\left|\log E^{(q)}_{1,1}(z)-z\right|
\le \delta_q(R):=\frac{R^2(1-q)}{2\bigl(1-R(1-q)\bigr)}, \tag{6.13}$$
where the logarithm is the branch agreeing with $0$ at $z=0$ (consistent with (1.12)). Consequently, if $\delta_q(R)\le1$,
$$\left|E^{(q)}_{1,1}(z)-e^z\right|\le e^R\bigl(e^{\delta_q(R)}-1\bigr)=O(1-q) \tag{6.14}$$
uniformly for $|z|\le R$, as $q\to1^-$.

*Proof.* By (1.12), $E^{(q)}_{1,1}(z)=1/((1-q)z;q)_\infty$. For $|(1-q)z|<1$, expand $\log(1-(1-q)zq^k)$ absolutely and interchange sums:
$$\log E^{(q)}_{1,1}(z)
=\sum_{k=0}^\infty\Bigl[-\log\bigl(1-(1-q)zq^k\bigr)\Bigr]
=\sum_{n=1}^\infty\frac{(1-q)^nz^n}{n}\sum_{k=0}^\infty q^{kn}
=\sum_{n=1}^\infty\frac{(1-q)^nz^n}{n(1-q^n)}. \tag{6.15}$$
The $n=1$ term is $z$. Writing $1-q^n=(1-q)S_n(q)$ with $S_n(q)=1+q+\dots+q^{n-1}\ge1$, we obtain for $n\ge2$
$$\left|\frac{(1-q)^n z^n}{n(1-q^n)}\right|
\le \frac{R^n(1-q)^{n-1}}{n}.$$
Summing,
$$\left|\log E^{(q)}_{1,1}(z)-z\right|
\le \sum_{n=2}^\infty \frac{R^n(1-q)^{n-1}}{n}
\le \frac{R^2(1-q)}{2}\sum_{m=0}^\infty\bigl(R(1-q)\bigr)^m
=\delta_q(R),$$
which is (6.13). Finally,
$|E^{(q)}_{1,1}(z)-e^z|=|e^z|\,|e^{\log E^{(q)}_{1,1}(z)-z}-1|
\le e^R(e^{\delta_q(R)}-1)$,
giving (6.14). $\square$

**Proposition 6.5 (explicit rate for the Jackson integral).** Let $f\in C^1([0,X])$. Then for every $x\in[0,X]$,
$$\left|I_q^1 f(x)-\int_0^x f(t)\,dt\right|
\le \frac{x^2(1-q)}{1+q}\,\|f'\|_{C[0,x]}. \tag{6.16}$$

*Proof.* For $x>0$ decompose $(0,x]=\bigcup_{k\ge0}[xq^{k+1},xq^k]$ and let $w_k=x(1-q)q^k$ be the length of the $k$-th interval. Then by (1.3),
$$I_q^1 f(x)=\sum_{k=0}^\infty w_k f(xq^k),\qquad
\int_0^x f(t)\,dt=\sum_{k=0}^\infty\int_{xq^{k+1}}^{xq^k}f(t)\,dt.$$
On the $k$-th interval $|t-xq^k|\le w_k$, so
$$\left|\int_{xq^{k+1}}^{xq^k}f(t)\,dt-w_kf(xq^k)\right|
\le w_k\,\|f'\|_{C[0,x]}\,w_k.$$
Summing gives
$$\left|I_q^1f(x)-\int_0^x f\right|
\le \|f'\|_\infty\sum_{k=0}^\infty w_k^2
=\|f'\|_\infty\,x^2(1-q)^2\sum_{k=0}^\infty q^{2k}
=\frac{x^2(1-q)}{1+q}\,\|f'\|_\infty. \quad\square$$

---

## 7. What is settled and what remains open

**Settled (this report).**

* The $q\to1^-$ limit of the Al-Salam fractional integral $I_q^\alpha$ to the Riemann-Liouville integral $I^\alpha$, with a sharp uniform coefficient estimate on analytic data and an operator-norm/density theorem on continuous data (Theorems 3.1–3.2).
* The $q\to1^-$ limit of integer Jackson derivatives $D_q^m$ to ordinary derivatives on $C^m$ data via an explicit positive measure representation, and an explicit $O(1-q)$ rate on analytic data (Theorems 4.1–4.2, Proposition 4.3).
* The $q\to1^-$ limits of the Riemann-Liouville and Caputo fractional $q$-derivatives $D_q^\alpha,{}^CD_q^\alpha$ to their classical counterparts, on analytic germs for all noninteger $\alpha>0$ and on $C^1$ data for the critical range $0<\alpha<1$ (Theorems 5.2–5.3).
* The local uniform convergence $E^{(q)}_{\alpha,\beta}\to E_{\alpha,\beta}$ on all of $\mathbb C$ (not merely termwise at fixed $z$), with uniform Cauchy coefficient estimates, and the consequent convergence of the $q$-Mittag-Leffler solutions and their fractional $q$-difference equations to the classical Mittag-Leffler solutions of Riemann-Liouville and Caputo type (Theorem 6.2, Corollary 6.3).
* Explicit $O(1-q)$ rates for the $q$-exponential and for the order-one Jackson integral (Propositions 6.4–6.5).

**Remains open / not addressed.**

* Sharp (and possibly non-O$(1-q)$) rates for $I_q^\alpha$ and $E^{(q)}_{\alpha,\beta}$ for general $\alpha,\beta$, uniform in $z$ on fixed compact sets. Our convergence proofs for general parameters are qualitative; only the special cases above have explicit rates.
* $q\to1^-$ limits of noninteger fractional $q$-derivatives of order $\alpha>1$ on $C^m$ (non-analytic) data. The analytic theorem covers all $\alpha>0$, and the $C^1$ theorem covers $0<\alpha<1$; the intermediate smooth theory for $\alpha\ge1$ is not developed here.
* Complex $q$ near $1$ and uniformity in complex parameters $(\alpha,\beta)$ are not treated.
* None of the modular, arithmetic or coefficient-asymptotic questions of the follow-up volume is addressed here; this report settles only the $q\to1^-$ operator/solution question.

---

## 8. Numerical verification

`verify.py` deterministically checks all the displayed identities and convergence statements at fixed high precision (`mpmath`, 40 decimal digits), with fixed parameter grids and tolerances. The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`. The checks include:

* the identity (1.1), the recurrence $\Gamma_q(z+1)=[z]_q\Gamma_q(z)$, the limit $\Gamma_q\to\Gamma$, and the monotonicity statements of Lemma 2.1 and (F3);
* the coefficient bound (2.1) and the ratio identity (2.3);
* the analytic and continuous-data convergence theorems 3.1–3.2, including direct Jackson-sum versus series checks;
* the positive-measure representation (Theorem 4.1) for $m=1,2$, the uniform convergence and the $O(1-q)$ rate of Proposition 4.3;
* the Caputo and Riemann-Liouville convergence of Theorems 5.2–5.3, including the $0<\alpha<1$ $C^1$ case and the direct operator compositions of (1.5)–(1.6);
* the local uniform convergence theorem 6.2 for $E^{(q)}_{\alpha,\beta}$, the explicit rate (6.13)–(6.14), and the solution/equation convergence of Corollary 6.3.

All numerical statements are consistency checks of the proven theorems; the proofs above do not depend on them.
