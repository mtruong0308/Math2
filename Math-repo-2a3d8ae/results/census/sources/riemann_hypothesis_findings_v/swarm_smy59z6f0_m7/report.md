# Nonlinear fractional moments of the Riemann zeta function on vertical lines: exact limits up to order 4 and the exact boundedness abscissa for $2\le p\le 4$

**Member:** m7, swarm `smy59z6f0`  
**Direction:** `d6` (fractional moments of the zeta function itself on vertical lines).  
**Status:** self-contained theorem, unconditional except where an explicit hypothesis (Lindelöf or Riemann hypothesis) is labelled. The Riemann hypothesis is neither asserted nor proved. All numerical checks are corroborative only.

## 0. The archived open point addressed

The archived report of swarm `smy3fiw8o`, member m2 (Volume I, Part III; archive file `.ultramath/smy3fiw8o/m2/report.md`, also `results/riemann_hypothesis_findings.tex`, Part III), defines
\[
  M_p(\sigma,T):=\frac{1}{2T}\int_{-T}^{T}|\zeta(\sigma+it)|^p\,dt,\qquad p>0.
\]
Its Proposition 3.8 settles the elementary range $0<p\le2$ and the necessity for $p>2$; its Remark 3.9 and Open Point 2 state explicitly:

> “For $p>2$ and $1/2<\sigma\le1$, determining the exact boundedness threshold of $M_p(\sigma,T)$ is a separate, harder mean-value problem; it is not needed for any result of this report (see Open Points).”

The same open point is noted as untouched in the later accepted report `results/riemann_hypothesis_findings_iii/swarm_smy58ipnt_m7/report.md` (Section 1 and Scope). The present report proves one narrow, complete theorem family in that direction:

* it gives an **exact limit formula** for $M_p(\sigma,T)$ for all real $0<p<4$ and every $\sigma>1/2$;
* it determines the **exact boundedness abscissa** $\beta(p)$ for every $2\le p\le4$, namely $\beta(p)=1/2$ (the endpoint $p=2$ is already implicit in the archived Proposition 3.8 and Lemma 1.2; the new range is $2<p\le4$);
* it gives exact limits in the full classical Titchmarsh higher-moment ranges $\sigma>1-1/K$ for $p\le2K$, hence explicit unconditional upper bounds on $\beta(p)$ for $p>4$;
* it proves conditionally, under the Lindelöf hypothesis (and therefore under RH), the exact limit and $\beta(p)=1/2$ for every real $p>0$ (in particular every $p\ge2$).

No proof of RH, LH, or of the unresolved $p>4$ unconditional abscissa is claimed. See Scope/Limitations.

---

## 1. Main results

Let
\[
  I_p(r):=\frac{1}{2\pi}\int_0^{2\pi}|1-re^{i\theta}|^{-p}\,d\theta
  \qquad(0<r<1,\ p>0),
\]
and
\[
  C_p(\sigma):=\prod_{\ell\ \mathrm{prime}} I_p(\ell^{-\sigma})
  \qquad(\sigma>1/2,\ p>0).
\]
The product converges absolutely to a finite positive number for every fixed $p>0$ and $\sigma>1/2$ (Lemma 1 below).

**Theorem 1 (Unconditional fractional-moment limits in the Titchmarsh ranges).**
Let $K\ge2$ be an integer.

1. For every real $p$ with $0<p<2K$ and every $\sigma>1-1/K$,
   \[
     \lim_{T\to\infty}M_p(\sigma,T)=C_p(\sigma).
   \]
2. For $p=2K$ and every $\sigma>1-1/K$,
   \[
     \lim_{T\to\infty}M_{2K}(\sigma,T)
       =\sum_{n=1}^{\infty}\frac{d_K(n)^2}{n^{2\sigma}}
       =C_{2K}(\sigma),
   \]
   where $d_K(n)$ is the $K$-fold divisor function (number of ordered factorisations $n=n_1\cdots n_K$); the case $K=2$ is the classical fourth-moment theorem (Titchmarsh Theorem 7.5) and the case $K\ge3$ is Titchmarsh Theorem 7.7.

In particular, taking $K=2$:
\[
  \lim_{T\to\infty}M_p(\sigma,T)=C_p(\sigma)\quad
  (0<p<4,\ \sigma>1/2),
  \qquad
  \lim_{T\to\infty}M_4(\sigma,T)=\frac{\zeta(2\sigma)^4}{\zeta(4\sigma)}
  \quad(\sigma>1/2),
\]
and
\[
  C_2(\sigma)=\zeta(2\sigma),\qquad
  C_4(\sigma)=\frac{\zeta(2\sigma)^4}{\zeta(4\sigma)}.
\]

**Theorem 2 (Exact boundedness abscissa $2\le p\le4$ and bounds for $p>4$).**
Define
\[
  \beta(p):=\inf\Bigl\{\sigma\in\mathbb R:\ \sup_{T\ge2}M_p(\sigma,T)<\infty\Bigr\}.
\]

1. For every real $p$ with $2\le p\le4$, one has
   \[
     \boxed{\ \beta(p)=\frac12\ }.
   \]
   More precisely:
   * if $2\le p<4$ and $\sigma>1/2$, then $M_p(\sigma,T)\to C_p(\sigma)\in(0,\infty)$;
   * if $p=4$ and $\sigma>1/2$, then $M_4(\sigma,T)\to\zeta(2\sigma)^4/\zeta(4\sigma)$;
   * if $p\ge2$ and $\sigma\le1/2$, then $M_p(\sigma,T)$ is unbounded as $T\to\infty$. At the endpoint $\sigma=1/2$,
     \[
       M_p(1/2,T)\ge M_2(1/2,T)^{p/2}\longrightarrow\infty
       \qquad(p\ge2).
     \]
2. For every real $p>4$,
   \[
     \boxed{\ \frac12\ \le\ \beta(p)\ \le\ 1-\frac{1}{\lceil p/2\rceil}\ }.
   \]
   The upper end is obtained from Theorem 1 with $K=\lceil p/2\rceil$; the lower end is the unconditional unboundedness at $\sigma\le1/2$ for $p\ge2$.

**Theorem 3 (Conditional resolution under Lindelöf; consequence under RH).**
Assume the Lindelöf hypothesis (LH). Then for every real $p>0$ and every $\sigma>1/2$,
\[
  \lim_{T\to\infty}M_p(\sigma,T)=C_p(\sigma).
\]
Consequently, under LH,
\[
  \beta(p)=\frac12\qquad\text{for every }p\ge2.
\]
Since RH implies LH, the same conditional conclusions hold under RH. (For $2\le p\le4$ the conclusion is unconditional by Theorem 2.)

For integer $2K$, the limit formula of Theorem 3 for every $\sigma>1/2$ is a classical theorem equivalent to LH (Titchmarsh, 2nd ed., Theorem 13.2); we quote it, and do not claim a new equivalence.

---

## 2. Prior inputs, separated from new material

We use the following **archived project inputs** verbatim.

* **A1 (B² expansion of $\zeta$).** Archive `.ultramath/smy3fiw8o/m2/report.md`, Theorem 3.2 (Volume I, Part III). For every fixed $\sigma>1/2$,
  \[
    \zeta(\sigma+it)=\sum_{n=1}^{\infty}n^{-\sigma}e^{-it\log n}
    \quad\text{in }B^2,\qquad
    \|\zeta(\sigma+\cdot)\|_{B^2}^2=\zeta(2\sigma),
  \]
  and for every fixed integer $n\ge1$,
  \[
    \lim_{T\to\infty}\frac1{2T}\int_{-T}^{T}\zeta(\sigma+it)e^{it\log n}\,dt=n^{-\sigma}
    \qquad\text{(Archived Lemma 3.1).}
    \tag{A1}
  \]
* **A2 (Mean square).** Archive `.ultramath/smy3fiw8o/m2/report.md`, Lemma 1.2: for $\sigma>1/2$,
  \[
    \lim_{T\to\infty}\frac1{2T}\int_{-T}^{T}|\zeta(\sigma+it)|^2\,dt=\zeta(2\sigma),
    \tag{A2}
  \]
  while for $\sigma\le1/2$ the normalized mean square is unbounded (and grows like $\log T$ at $\sigma=1/2$).
* **A3 (Elementary $L^p$ facts).** Archive `.ultramath/smy3fiw8o/m2/report.md`, Proposition 3.8: for $0<p\le2$ and $\sigma>1/2$,
  \[
    \limsup_{T\to\infty}M_p(\sigma,T)\le \zeta(2\sigma)^{p/2}<\infty,
    \tag{A3}
  \]
  and for $p\ge2$, if the normalized $p$-th moments are bounded at some $\sigma$, then necessarily $\sigma\ge1/2$; at $\sigma=1/2$, $M_2(1/2,T)\to+\infty$.

We use the following **classical external inputs**, quoted by theorem number.

* **T5 (Fourth moment).** E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function* (2nd ed., revised by D. R. Heath-Brown, Oxford, 1986), Theorem 7.5:
  \[
    \lim_{T\to\infty}\frac1T\int_1^T|\zeta(\sigma+it)|^4\,dt
      =\frac{\zeta(2\sigma)^4}{\zeta(4\sigma)}
      \qquad(\sigma>1/2).
    \tag{T5}
  \]
* **T7 (Higher integer moments).** Titchmarsh, Theorem 7.7 (or first edition Chapter VII, Theorem 7.7): for every integer $K\ge3$ and every real $\sigma>1-1/K$,
  \[
    \int_1^T|\zeta(\sigma+it)|^{2K}\,dt
      \sim T\sum_{n=1}^{\infty}\frac{d_K(n)^2}{n^{2\sigma}}.
    \tag{T7}
  \]
* **T13 (Lindelöf equivalence).** Titchmarsh, 2nd ed., Theorem 13.2, as stated explicitly in J. Najnudel and F. Wei, arXiv:2611.21551v2, Section 1, equation (1): LH is equivalent to the assertion that for every positive integer $K$ and every fixed $\sigma>1/2$,
  \[
    \lim_{T\to\infty}\frac1T\int_1^T|\zeta(\sigma+it)|^{2K}\,dt
      =\sum_{n=1}^{\infty}\frac{d_K(n)^2}{n^{2\sigma}}.
    \tag{T13}
  \]
* Standard probability/analysis tools used only in the proofs below and quoted in place: Weyl–Kronecker equidistribution on a finite torus, Kolmogorov's convergence theorem for independent zero-mean random variables with summable variances, Hölder's and Lyapunov's inequalities. Full statements are recalled where used.

Everything in Section 3 not labelled (A1)–(A3) or (T5)/(T7)/(T13) is proved here.

---

## 3. Proofs

### 3.1 Lemma 1: the product moment constants $C_p(\sigma)$

**Lemma 1.** Fix $p>0$. As $r\downarrow0$,
\[
  I_p(r)=1+\frac{p^2}{4}r^2+O_p(r^3).
  \tag{3.1}
\]
Hence for every $\sigma>1/2$ the product $C_p(\sigma)=\prod_\ell I_p(\ell^{-\sigma})$ converges absolutely and defines a finite positive number. Moreover
\[
  I_2(r)=\frac1{1-r^2},\qquad
  I_4(r)=\frac{1+r^2}{(1-r^2)^3},
  \tag{3.2}
\]
and for every integer $K\ge1$ and every finite set of primes $\mathcal P$,
\[
  \prod_{\ell\in\mathcal P}I_{2K}(\ell^{-\sigma})
   =\sum_{\substack{n\ge1\\ n\ \mathcal P\text{-smooth}}}
       \frac{d_K(n)^2}{n^{2\sigma}}.
  \tag{3.3}
\]
Consequently
\[
  C_{2K}(\sigma)=\sum_{n=1}^{\infty}\frac{d_K(n)^2}{n^{2\sigma}}
  \qquad(\sigma>1/2),
  \tag{3.4}
\]
and in particular $C_2(\sigma)=\zeta(2\sigma)$ and
$C_4(\sigma)=\zeta(2\sigma)^4/\zeta(4\sigma)$.

*Proof.* For $r<1$,
$\log|1-re^{i\theta}|=-\sum_{m\ge1}r^m\cos(m\theta)/m$.
Writing $S(\theta)=\sum_{m\ge1}r^m\cos(m\theta)/m$, we have
\[
  |1-re^{i\theta}|^{-p}=\exp\bigl(pS(\theta)\bigr).
\]
For $r\le1/2$, $|S(\theta)|\le C r$ uniformly in $\theta$, so
\[
  \exp(pS)=1+pS+\frac{p^2}{2}S^2+O_p(r^3).
\]
The average of $S$ is $0$, while
\[
  \frac1{2\pi}\int_0^{2\pi}S(\theta)^2\,d\theta
  =\frac12\sum_{m\ge1}\frac{r^{2m}}{m^2}
  =\frac{r^2}{2}+O(r^4).
\]
Thus $I_p(r)=1+\frac{p^2}{2}\cdot\frac{r^2}{2}+O_p(r^3)
=1+\frac{p^2}{4}r^2+O_p(r^3)$, proving (3.1). For all primes $\ell$ with $\ell^{-\sigma}\le1/2$, this gives
\[
  \log I_p(\ell^{-\sigma})=O_p(\ell^{-2\sigma}),
\]
so the sum over primes converges because $2\sigma>1$. The finitely many primes with $\ell^{-\sigma}>1/2$ cause no difficulty since $I_p(r)>0$ for $0<r<1$ (the integrand is positive and finite).

For (3.2), use the standard Poisson-kernel expansion valid for $|r|<1$,
\[
  \frac1{1-2r\cos\theta+r^2}
   =\frac1{1-r^2}\sum_{k\in\mathbb Z}r^{|k|}e^{ik\theta}.
\]
Its average gives $I_2(r)=1/(1-r^2)$. Squaring and averaging gives
\[
  I_4(r)=\frac1{(1-r^2)^2}\sum_{k\in\mathbb Z}r^{2|k|}
        =\frac{1}{(1-r^2)^2}\cdot\frac{1+r^2}{1-r^2}
        =\frac{1+r^2}{(1-r^2)^3}.
\]
For (3.3), write $x_\ell=\ell^{-\sigma}\in(0,1)$. Since
\[
  (1-x_\ell e^{i\theta_\ell})^{-K}
   =\sum_{m=0}^{\infty}\binom{K+m-1}{m}x_\ell^m e^{im\theta_\ell},
\]
orthogonality in $\theta_\ell$ gives
\[
  \frac1{2\pi}\int_0^{2\pi}|1-x_\ell e^{i\theta_\ell}|^{-2K}\,d\theta_\ell
  =\sum_{m=0}^{\infty}\binom{K+m-1}{m}^2x_\ell^{2m}
  =\sum_{m=0}^{\infty}d_K(\ell^m)^2\ell^{-2m\sigma}.
\]
Multiplying over $\ell\in\mathcal P$ and expanding the finite product yields (3.3), because $d_K$ is multiplicative and $d_K(n)=\prod_{\ell^m\parallel n}d_K(\ell^m)$. Letting $\mathcal P$ exhaust the primes and using monotone convergence on the nonnegative right side of (3.3) gives (3.4). Taking $K=1$ in (3.4) gives $C_2(\sigma)=\sum n^{-2\sigma}=\zeta(2\sigma)$; taking $K=2$ gives the classical Dirichlet-series identity
\[
  \sum_{n=1}^{\infty}\frac{d_2(n)^2}{n^{s}}
   =\frac{\zeta(s)^4}{\zeta(2s)}
  \qquad(\Re s>1),
\]
at $s=2\sigma$, i.e. $C_4(\sigma)=\zeta(2\sigma)^4/\zeta(4\sigma)$. This also follows directly from (3.2) and the Euler product:
\[
  \prod_\ell\frac{1+\ell^{-2\sigma}}{(1-\ell^{-2\sigma})^3}
   =\frac{\zeta(2\sigma)^4}{\zeta(4\sigma)}.
\]
$\square$

---

### 3.2 Lemma 2: finite Euler products approximate $\zeta$ in mean square

For a finite set of primes $\mathcal P$, put
\[
  Z_{\mathcal P}(t):=\prod_{\ell\in\mathcal P}(1-\ell^{-\sigma-it})^{-1}
   =\sum_{\substack{n\ge1\\ n\ \mathcal P\text{-smooth}}}
       n^{-\sigma}e^{-it\log n}.
  \tag{3.5}
\]
The series on the right converges absolutely, because
$\sum_{n\ \mathcal P\text{-smooth}}n^{-\sigma}=\prod_{\ell\in\mathcal P}(1-\ell^{-\sigma})^{-1}<\infty$.

**Lemma 2.** Fix $\sigma>1/2$. For every finite prime set $\mathcal P$,
\[
  \lim_{T\to\infty}\frac1{2T}\int_{-T}^{T}
    |\zeta(\sigma+it)-Z_{\mathcal P}(t)|^2\,dt
   =\sum_{\substack{n\ge1\\ n\ \text{not }\mathcal P\text{-smooth}}}
       \frac1{n^{2\sigma}}
   =:\delta_{\mathcal P},
  \tag{3.6}
\]
and $\delta_{\mathcal P}\to0$ as $\mathcal P$ exhausts the primes.

*Proof.* First let $M\ge1$ and truncate
\[
  Z_{\mathcal P,M}(t):=\sum_{\substack{n\le M\\ n\ \mathcal P\text{-smooth}}}
       n^{-\sigma}e^{-it\log n}.
\]
For any finitely supported coefficients $(a_n)$, with $R(t)=\sum_n a_n e^{-it\log n}$, archived Lemma 3.1 (formula (A1)) and orthogonality of distinct frequencies give
\[
  \lim_{T\to\infty}\frac1{2T}\int_{-T}^T|\zeta(\sigma+it)-R(t)|^2\,dt
   =\zeta(2\sigma)-2\Re\sum_n a_n n^{-\sigma}+\sum_n|a_n|^2.
\]
Here we used the evenness of $|\zeta(\sigma-it)|=|\zeta(\sigma+it)|$ and (A2) for the term $\zeta(2\sigma)$. Taking $a_n=n^{-\sigma}$ for $n\le M$, $n$ $\mathcal P$-smooth, and $a_n=0$ otherwise, we obtain
\[
  \lim_{T\to\infty}\frac1{2T}\int_{-T}^T|\zeta(\sigma+it)-Z_{\mathcal P,M}(t)|^2\,dt
   =\zeta(2\sigma)-\sum_{\substack{n\le M\\ n\ \mathcal P\text{-smooth}}}n^{-2\sigma}.
  \tag{3.7}
\]
The tail $Z_{\mathcal P}-Z_{\mathcal P,M}$ satisfies, uniformly in $T$,
\[
  \left(\frac1{2T}\int_{-T}^T|Z_{\mathcal P}(t)-Z_{\mathcal P,M}(t)|^2\,dt\right)^{1/2}
   \le \sum_{\substack{n>M\\ n\ \mathcal P\text{-smooth}}}n^{-\sigma}\longrightarrow0
   \qquad(M\to\infty),
\]
by absolute convergence of the defining series of $Z_{\mathcal P}$. Letting first $T\to\infty$ in (3.7) and then $M\to\infty$ (using the triangle inequality in the normalized $L^2([-T,T])$ norm) gives (3.6), since
\[
  \zeta(2\sigma)-\sum_{\substack{n\ge1\\ n\ \mathcal P\text{-smooth}}}n^{-2\sigma}
  =\sum_{\substack{n\ge1\\ n\ \text{not }\mathcal P\text{-smooth}}}n^{-2\sigma}.
\]
Finally, as $\mathcal P$ exhausts the primes, for each fixed $n$ the indicator of “$n$ is not $\mathcal P$-smooth” eventually vanishes, and the sum is dominated by the convergent series $\sum_n n^{-2\sigma}$; hence $\delta_{\mathcal P}\to0$ by dominated convergence (or monotone convergence applied to the complements). $\square$

---

### 3.3 Lemma 3: weak limit to the random Euler product

Let $(\Omega,\mathbb P)$ be a probability space carrying independent random variables
$\theta_\ell\sim\mathrm{Unif}[0,2\pi)$ indexed by the primes. Define, for a finite prime set $\mathcal P$,
\[
  Z_{\mathcal P}^{\mathrm{rand}}
    :=\prod_{\ell\in\mathcal P}\bigl(1-\ell^{-\sigma}e^{i\theta_\ell}\bigr)^{-1}.
  \tag{3.8}
\]
For $\sigma>1/2$, the infinite product
\[
  Z^{\mathrm{rand}}:=\prod_{\ell}\bigl(1-\ell^{-\sigma}e^{i\theta_\ell}\bigr)^{-1}
  \tag{3.9}
\]
converges almost surely and in $L^2(\mathbb P)$.

Indeed, for each prime $\ell$,
\[
  \log Z_{\mathcal P}^{\mathrm{rand}}
   =\sum_{\ell\in\mathcal P}\sum_{m=1}^{\infty}
      \frac{\ell^{-m\sigma}e^{im\theta_\ell}}{m}
\]
with convergence in $L^2$ for each factor. The prime-indexed summands
$Y_\ell=\sum_{m\ge1}\ell^{-m\sigma}e^{im\theta_\ell}/m$
are independent with $\mathbb E Y_\ell=0$, and
\[
  \sum_\ell\mathbb E|Y_\ell|^2
  =\sum_\ell\sum_{m\ge1}\frac{\ell^{-2m\sigma}}{m^2}
  \le \sum_\ell\frac{\ell^{-2\sigma}}{1-\ell^{-2\sigma}}<\infty
\]
because $2\sigma>1$. Kolmogorov's convergence theorem (equivalently, $L^2$ boundedness of the martingale of partial sums of independent zero-mean terms) gives almost-sure and $L^2$ convergence of $\sum_\ell Y_\ell$, hence of $Z_{\mathcal P}^{\mathrm{rand}}$ to $Z^{\mathrm{rand}}$ almost surely.

**Lemma 3.** Fix $\sigma>1/2$. Let $\mu_T$ be the probability measure $dt/(2T)$ on $[-T,T]$ and let $t\mapsto\zeta(\sigma+it)$ be viewed as a complex random variable on $([-T,T],\mu_T)$. Then, as $T\to\infty$,
\[
  \zeta(\sigma+i\,\cdot)\ \xrightarrow{\ \mathrm{distribution}\ }\ Z^{\mathrm{rand}}
  \qquad(\text{complex distribution}).
  \tag{3.10}
\]

*Proof.* Let $\varphi:\mathbb C\to\mathbb C$ be bounded and Lipschitz. We show
$\mathbb E_{\mu_T}\varphi(\zeta(\sigma+i\cdot))\to\mathbb E\varphi(Z^{\mathrm{rand}})$.

Fix a finite prime set $\mathcal P$. The frequencies $\{\log\ell:\ell\in\mathcal P\}$ are linearly independent over $\mathbb Q$ (unique prime factorisation). Weyl's criterion (or Fourier expansion on the torus) gives, for every continuous $2\pi$-periodic $F$ on $\mathbb R^{|\mathcal P|}$,
\[
  \lim_{T\to\infty}\frac1{2T}\int_{-T}^{T}
   F(t\log\ell_1,\dots,t\log\ell_r)\,dt
  =\frac1{(2\pi)^r}\int_{[0,2\pi]^r}F(\theta)\,d\theta.
  \tag{3.11}
\]
Applying this to $F(\theta)=\varphi\bigl(\prod_{\ell\in\mathcal P}(1-\ell^{-\sigma}e^{i\theta_\ell})^{-1}\bigr)$ (bounded and continuous on the torus) yields
\[
  \lim_{T\to\infty}\mathbb E_{\mu_T}\varphi(Z_{\mathcal P}(t))
   =\mathbb E\varphi(Z_{\mathcal P}^{\mathrm{rand}}).
  \tag{3.12}
\]
Also, by Lemma 2,
\[
  \mathbb E_{\mu_T}\bigl|\zeta(\sigma+i\,\cdot)-Z_{\mathcal P}(\cdot)\bigr|^2
  \longrightarrow \delta_{\mathcal P}
  \qquad(T\to\infty),
  \tag{3.13}
\]
and, for fixed $\mathcal P$, (3.12) holds. By boundedness and almost-sure convergence $Z_{\mathcal P}^{\mathrm{rand}}\to Z^{\mathrm{rand}}$ (dominated convergence),
\[
  \mathbb E\varphi(Z_{\mathcal P}^{\mathrm{rand}})\to\mathbb E\varphi(Z^{\mathrm{rand}})
  \qquad(\mathcal P\to\text{all primes}).
  \tag{3.14}
\]
Choose $\varepsilon>0$. First choose $\mathcal P$ so large that
$\delta_{\mathcal P}<\varepsilon^2$ and
$|\mathbb E\varphi(Z_{\mathcal P}^{\mathrm{rand}})-\mathbb E\varphi(Z^{\mathrm{rand}})|<\varepsilon$.
Using Lemma 2 and the definition of $\delta_{\mathcal P}$, choose $T_0$ so that for all $T\ge T_0$,
\[
  \mathbb E_{\mu_T}|\zeta(\sigma+i\,\cdot)-Z_{\mathcal P}|^2\le 2\delta_{\mathcal P},
  \qquad
  |\mathbb E_{\mu_T}\varphi(Z_{\mathcal P})-\mathbb E\varphi(Z_{\mathcal P}^{\mathrm{rand}})|<\varepsilon.
\]
Then for $T\ge T_0$, by the Lipschitz property,
\[
  \bigl|\mathbb E_{\mu_T}\varphi(\zeta)-\mathbb E\varphi(Z^{\mathrm{rand}})\bigr|
  \le \mathrm{Lip}(\varphi)\,(2\delta_{\mathcal P})^{1/2}
      +\varepsilon+\varepsilon
  \le (2^{1/2}\mathrm{Lip}(\varphi)+2)\varepsilon.
\]
Letting $\varepsilon\downarrow0$ proves (3.10), because bounded Lipschitz functions determine weak convergence on $\mathbb C$. $\square$

---

### 3.4 Lemma 4: uniform integrability and passage to moments

**Lemma 4.** Fix $\sigma>1/2$ and $p>0$. Suppose there exists $q>p$ such that
\[
  \sup_{T\ge2}M_q(\sigma,T)<\infty.
  \tag{3.15}
\]
Then, under $\mu_T$, the family $X_T:=|\zeta(\sigma+i\,\cdot)|^p$ is uniformly integrable. Moreover, if the distributional limit in (3.10) holds, then
\[
  \lim_{T\to\infty}M_p(\sigma,T)
   =\mathbb E|Z^{\mathrm{rand}}|^p=C_p(\sigma).
  \tag{3.16}
\]

*Proof.* Set $C_q:=\sup_{T\ge2}M_q(\sigma,T)<\infty$. Since $p<q$, Hölder's inequality on the probability space $([-T,T],\mu_T)$ gives
\[
  M_p(\sigma,T)^{1/p}\le M_q(\sigma,T)^{1/q}
  \quad\Longrightarrow\quad
  M_p(\sigma,T)\le C_q^{p/q}.
\]
Hence $\mu_T(X_T>R)\le M_p(\sigma,T)/R\le C_q^{p/q}/R$. Also
$\mathbb E_{\mu_T}X_T^{q/p}=M_q(\sigma,T)\le C_q$.
By Hölder,
\[
  \mathbb E_{\mu_T}\bigl[X_T\,\mathbf 1_{\{X_T>R\}}\bigr]
   \le \bigl(\mathbb E_{\mu_T}X_T^{q/p}\bigr)^{p/q}
        \mu_T(X_T>R)^{1-p/q}
   \le C_q^{p/q}\bigl(C_q^{p/q}/R\bigr)^{1-p/q}\longrightarrow0
\]
uniformly in $T$ as $R\to\infty$. Thus $\{X_T\}$ is uniformly integrable.

Now assume $\zeta(\sigma+i\,\cdot)\to Z^{\mathrm{rand}}$ in distribution. Since $z\mapsto|z|^p$ is continuous, $X_T\to|Z^{\mathrm{rand}}|^p$ in distribution. Uniform integrability and convergence in distribution imply convergence of expectations (truncate at $R$ and use the bounded continuous function $\min(x,R)$; the tails are uniformly small). Thus
\[
  \lim_{T\to\infty}M_p(\sigma,T)=\mathbb E|Z^{\mathrm{rand}}|^p.
\]
It remains to identify the last expectation with $C_p(\sigma)$. For finite $\mathcal P$, independence and (3.8) give
\[
  \mathbb E|Z_{\mathcal P}^{\mathrm{rand}}|^p
   =\prod_{\ell\in\mathcal P}I_p(\ell^{-\sigma}).
\]
Choose an integer $K$ with $2K>p$. By Lemma 1, for every finite $\mathcal P$,
\[
  \mathbb E|Z_{\mathcal P}^{\mathrm{rand}}|^{2K}
   =\prod_{\ell\in\mathcal P}I_{2K}(\ell^{-\sigma})
   \le C_{2K}(\sigma)<\infty.
\]
Therefore $|Z_{\mathcal P}^{\mathrm{rand}}|^p$ is uniformly integrable in $\mathcal P$ (the same $L^{2K}$ bound with exponent $2K/p>1$ gives the tail estimate as above). Since $Z_{\mathcal P}^{\mathrm{rand}}\to Z^{\mathrm{rand}}$ almost surely, we conclude
\[
  \mathbb E|Z^{\mathrm{rand}}|^p
   =\lim_{\mathcal P}\mathbb E|Z_{\mathcal P}^{\mathrm{rand}}|^p
   =\lim_{\mathcal P}\prod_{\ell\in\mathcal P}I_p(\ell^{-\sigma})
   =C_p(\sigma).
\]
This proves (3.16). $\square$

---

### 3.5 Proof of Theorem 1

Fix $K\ge2$, $0<p<2K$ and $\sigma>1-1/K$. Note that $1-1/K\ge1/2$, so $\sigma>1/2$.

The classical Titchmarsh mean-value theorem (T5 for $K=2$; T7 for $K\ge3$) gives
\[
  \sup_{T\ge2}M_{2K}(\sigma,T)<\infty,
  \tag{3.17}
\]
indeed the limit is finite. Applying Lemma 4 with $q=2K>p$ and using Lemma 3 yields
\[
  \lim_{T\to\infty}M_p(\sigma,T)=\mathbb E|Z^{\mathrm{rand}}|^p=C_p(\sigma).
\]
This proves Assertion 1 of Theorem 1.

For $p=2K$, Titchmarsh's theorem (T5/T7) gives
\[
  \lim_{T\to\infty}M_{2K}(\sigma,T)
   =\sum_{n=1}^{\infty}\frac{d_K(n)^2}{n^{2\sigma}}.
\]
By Lemma 1, formula (3.4), this equals $C_{2K}(\sigma)$. This proves Assertion 2 and completes the proof of Theorem 1. $\square$

---

### 3.6 Proof of Theorem 2

First, let $p\ge2$ and $\sigma\le1/2$. Archived Lemma 1.2 (A2) says that $M_2(\sigma,T)$ is unbounded as $T\to\infty$ (and $M_2(1/2,T)\to\infty$). The Lyapunov inequality on the probability space $([-T,T],\mu_T)$ gives, for $p\ge2$,
\[
  \left(\frac1{2T}\int_{-T}^{T}|\zeta(\sigma+it)|^2\,dt\right)^{1/2}
  \le
  \left(\frac1{2T}\int_{-T}^{T}|\zeta(\sigma+it)|^p\,dt\right)^{1/p},
\]
i.e.
\[
  M_p(\sigma,T)\ge M_2(\sigma,T)^{p/2}.
  \tag{3.18}
\]
Hence $M_p(\sigma,T)$ is unbounded for every $p\ge2$ and every $\sigma\le1/2$, and at $\sigma=1/2$ it tends to infinity.

Now let $2\le p\le4$.

* For $\sigma>1/2$ and $2\le p<4$, Theorem 1 with $K=2$ gives the limit $M_p(\sigma,T)\to C_p(\sigma)<\infty$.
* For $p=4$ and $\sigma>1/2$, (T5) gives the limit $\zeta(2\sigma)^4/\zeta(4\sigma)<\infty$.
* For $\sigma\le1/2$, (3.18) gives unboundedness.

Therefore the set of $\sigma$ at which $M_p$ is bounded as $T\to\infty$ contains $(1/2,\infty)$ and is disjoint from $(-\infty,1/2]$; hence $\beta(p)=1/2$. This proves Assertion 1.

Next let $p>4$, and set $K:=\lceil p/2\rceil\ge3$. Then $p\le2K$ (with equality when $p$ is even). By Theorem 1, $M_p(\sigma,T)$ is bounded (indeed converges to $C_p(\sigma)$) for every $\sigma>1-1/K$. Hence
\[
  \beta(p)\le1-\frac1K=1-\frac1{\lceil p/2\rceil}.
\]
On the other hand $p>4\ge2$, and (3.18) shows unboundedness for all $\sigma\le1/2$, so $\beta(p)\ge1/2$. This proves Assertion 2 and completes the proof of Theorem 2. $\square$

---

### 3.7 Proof of Theorem 3

Assume LH. By the classical Titchmarsh equivalence (T13), for every integer $K\ge1$ and every fixed $\sigma>1/2$,
\[
  \lim_{T\to\infty}M_{2K}(\sigma,T)
    =\sum_{n=1}^{\infty}\frac{d_K(n)^2}{n^{2\sigma}}
    <\infty.
  \tag{3.19}
\]
In particular, $M_{2K}(\sigma,T)$ is bounded on that line.

Fix any real $p>0$ and $\sigma>1/2$. Choose an integer $K\ge1$ with $2K\ge p$. If $p=2K$ exactly, (3.19) itself gives the limit $M_p(\sigma,T)\to\sum_n d_K(n)^2n^{-2\sigma}=C_p(\sigma)$ by Lemma 1. If $2K>p$, then (3.19) gives
\[
  \sup_{T\ge2}M_{2K}(\sigma,T)<\infty,
\]
and Lemma 4 with $q=2K$ and Lemma 3 yield
\[
  \lim_{T\to\infty}M_p(\sigma,T)
   =\mathbb E|Z^{\mathrm{rand}}|^p=C_p(\sigma).
\]
This proves the conditional limit for every $p>0$ and $\sigma>1/2$.

For $p\ge2$, the lower bound $\beta(p)\ge1/2$ is unconditional by (3.18), and the upper bound $\beta(p)\le1/2$ follows because $M_p(\sigma,T)$ is bounded for every $\sigma>1/2$ by the conditional limit above. Hence $\beta(p)=1/2$ under LH. Since RH implies LH (classical), the same holds under RH. $\square$

---

## 4. Constants, sharpness, and endpoint discussion

* **Exact constants.** The limit constants are explicit:
  \[
    C_2(\sigma)=\zeta(2\sigma),\qquad
    C_4(\sigma)=\frac{\zeta(2\sigma)^4}{\zeta(4\sigma)},\qquad
    C_{2K}(\sigma)=\sum_{n\ge1}\frac{d_K(n)^2}{n^{2\sigma}}.
  \]
  For non-integer $0<p<4$ the constant $C_p(\sigma)$ is given by the convergent prime product $\prod_\ell I_p(\ell^{-\sigma})$, with
  $I_p(r)=1+\frac{p^2}{4}r^2+O_p(r^3)$.
* **Endpoint $\sigma=1/2$.** For every $p\ge2$ and every $\sigma\le1/2$, unboundedness holds unconditionally. At $\sigma=1/2$ the lower bound (3.18) is explicit:
  \[
    M_p(1/2,T)\ge M_2(1/2,T)^{p/2}\longrightarrow\infty.
  \]
  Thus for $2\le p\le4$ the endpoint $\sigma=1/2$ is excluded, which together with boundedness on $(1/2,\infty)$ gives the exact abscissa $1/2$; for $p>4$ the same endpoint exclusion gives only the lower bound $\beta(p)\ge1/2$.
* **Endpoint $p=4$.** The fourth moment has the exact limit $\zeta(2\sigma)^4/\zeta(4\sigma)$ for $\sigma>1/2$, and is unbounded at $\sigma=1/2$. No statement about the precise rate of divergence at $\sigma=1/2$ beyond the lower bound above is used here.
* **Titchmarsh boundary $\sigma=1-1/K$ for $K\ge3$.** Theorem 1 is stated for strict $\sigma>1-1/K$, exactly the range of Titchmarsh Theorem 7.7; no boundedness claim at the boundary $\sigma=1-1/K$ is made for $K\ge3$.
* **Sharpness for $2\le p\le4$.** Since boundedness holds on $(1/2,\infty)$ and fails on $(-\infty,1/2]$, the infimum $\beta(p)$ is exactly $1/2$, not merely an upper bound.
* **What remains for $p>4$.** Theorem 1 with $K=\lceil p/2\rceil$ gives the unconditional bracket
  \[
    \frac12\le\beta(p)\le1-\frac{1}{\lceil p/2\rceil}.
  \]
  Under LH (hence RH), Theorem 3 sharpens this to $\beta(p)=1/2$ for all $p\ge2$. Without LH, the exact value of $\beta(p)$ for $p>4$ is not determined here; it is the classical higher-moment abscissa problem. In particular, for integer $p=2K$ with $K\ge3$, the stronger statement that the limit in (3.19) holds for every $\sigma>1/2$ is equivalent to LH by Titchmarsh Theorem 13.2. Thus proving that stronger limit statement unconditionally would already prove LH.

---

## 5. Scope, limitations, and what is not claimed

1. **RH is not proved or disproved.** Every statement is either unconditional or explicitly labelled “under LH” / “under RH”. The $p\le4$ theorems and the bracket for $p>4$ are unconditional. The all-$p$ limit and $\beta(p)=1/2$ for $p>4$ are conditional on LH, hence conditional on RH. No assertion about the location of any zero of $\zeta$ is proved here; all results concern the value distribution of $|\zeta|$ on vertical lines.
2. **The $p>4$ unconditional abscissa is not settled.** Only the explicit bracket $\frac12\le\beta(p)\le1-\frac1{\lceil p/2\rceil}$ is proved. No claim is made that either endpoint is sharp for a given $p>4$ (except that $\beta(p)\ge1/2$ is unconditional). Improvements of Titchmarsh's higher-moment ranges in the literature could sharpen the upper bound, but are not used or claimed here.
3. **Non-integer $p$ for $p>4$ unconditionally.** Theorem 1 gives limits only on $\sigma>1-1/\lceil p/2\rceil$; no claim is made below that abscissa without LH.
4. **$0<p<2$.** The exact limit $C_p(\sigma)$ on $\sigma>1/2$ follows from our $K=2$ theorem too, extending the archived upper bound (A3) to an exact limit; however, we do not claim the exact value of $\beta(p)$ for $0<p<2$ (in particular, endpoint $\sigma=1/2$ behavior for $0<p<2$ is not decided here).
5. **Critical-line moment asymptotics for large $p$.** Nothing is claimed about $\int_0^T|\zeta(1/2+it)|^{2K}dt$ for $K>2$ beyond what is quoted from classical inputs; the paper avoids all unproved critical-line moment conjectures.
6. **Classical inputs.** The proofs use Titchmarsh Theorems 7.5, 7.7, and 13.2, the archived B² expansion (A1), and standard equidistribution/probability tools. The Titchmarsh Theorems are quoted, not reproved. The Lindelöf equivalence (T13) is quoted; no new equivalence with LH or RH is claimed.
7. **Numerical work.** `verify.py` checks algebraic identities, product formulas, interpolation exponents, and sample moment convergence deterministically; these checks are corroborative only and are not used in any proof.
8. **Literature priority.** No literature-priority claim is made.
