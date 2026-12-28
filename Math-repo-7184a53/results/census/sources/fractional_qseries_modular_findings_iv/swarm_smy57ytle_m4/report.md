# No product-eta evaluation of the partial-theta fractional $q$-transform: exact cusp asymptotics and a logarithmic obstruction

**Member m4, swarm `smy57ytle`, direction `d9`.** All statements below are unconditional. The only imported analytic inputs are the archived transform (5.2) of volume~I `m3` and the archived $q$-Gamma ratio lemma of volume~III `m3`, together with the classical facts listed in `sources.md`. Numerical checks are in `verify.py`; `verify_output.txt` ends with `ALL CHECKS PASSED`.

---

## 0. Result in brief

Let $0<q<1$, let
\[
  \vartheta(x):=\sum_{n=0}^{\infty}q^{n^{2}}x^{n},
  \qquad
  F_\alpha(q):=I_q^\alpha\vartheta(1)\quad(\alpha>0),
\]
where $I_q^\alpha$ is the Al--Salam fractional $q$-integral. Volume~I `m3` proved the exact transforms
\[
  F_\alpha(q)=\frac{1}{\Gamma_q(1+\alpha)}
   \sum_{n=0}^{\infty}q^{n^{2}}\frac{(q;q)_n}{(q^{1+\alpha};q)_n}
   =\sum_{n=0}^{\infty}q^{n^{2}}\frac{\Gamma_q(n+1)}{\Gamma_q(n+\alpha+1)},
  \qquad
  F_1(q)=(1-q)\sum_{n=0}^{\infty}\frac{q^{n^{2}}}{1-q^{n+1}},
\tag{0.1}
\]
and explicitly left open the question of a product or eta evaluation of these transforms.

Put $q=e^{-t}$, $t\to0^{+}$. We prove the following complete cusp phase transition.

**Theorem A (cusp asymptotics of $F_\alpha$).** Fix $\alpha>0$.
1. If $0<\alpha<1$, then
   \[
     F_\alpha(e^{-t})
       =\frac{\Gamma\!\big(\frac{1-\alpha}{2}\big)}{2}\,
          t^{-(1-\alpha)/2}+O_\alpha(1).
   \tag{0.2}
   \]
2. If $\alpha=1$, then
   \[
     F_1(e^{-t})
       =-\frac12\log t+\frac{\gamma}{2}+O(\sqrt t),
   \tag{0.3}
   \]
   where $\gamma$ is Euler's constant.
3. If $\alpha>1$, then
   \[
     \lim_{t\to0^{+}}F_\alpha(e^{-t})=\frac{1}{\Gamma(\alpha-1)}.
   \tag{0.4}
   \]

Consequently the three regimes are separated by a genuine logarithmic singularity at $\alpha=1$: $F_1$ neither tends to a finite limit nor diverges as a power of $t$.

**Theorem B (no product/eta evaluation).** Let $\mathcal G$ denote the class of functions which, for $q\in(0,1)$ sufficiently close to $1$, are finite $\mathbb C$-linear combinations of expressions of the form
\[
  R(q^{1/M})\prod_{\nu=1}^{r}(q^{a_\nu};q^{b_\nu})_\infty^{m_\nu},
\tag{0.5}
\]
where $M\ge1$ and $r\ge0$ are integers, $R$ is a rational function, $a_\nu,b_\nu\in\mathbb Q_{>0}$, and $m_\nu\in\mathbb Z$ are fixed. This class contains all finite rational combinations of eta quotients $\prod_{\delta\mid N}\eta(\delta\tau)^{r_\delta}$ (take $q=e^{2\pi i\tau}$, $a_\nu=b_\nu=\delta$) and all finite products of generalized $q$-Pochhammer symbols with rational linear arguments. Then no $F_\alpha$ with $\alpha=1$ belongs to $\mathcal G$: there is no product or eta evaluation of $F_1(q)=I_q\vartheta(1)$ of the form (0.5). In particular the open product/eta evaluation question of volume~I `m3` has a negative answer for the partial-theta transform at $\alpha=1$ and $x=1$.

The obstruction is quantitative: every nonzero $G\in\mathcal G$ has a radial cusp asymptotic of the form
\[
   G(e^{-t})=c\,t^{\beta}e^{-A/t}\big(1+o(1)\big),
   \qquad c\ne0,\quad A\in\pi^{2}\mathbb Q,\quad \beta\in\mathbb Q,
\tag{0.6}
\]
after combining all terms of the same exponential type, whereas (0.3) has an additive $-\frac12\log t$ term. The logarithmic singularity in (0.3) is therefore an exact cusp invariant separating $F_1$ from every product-eta expression in $\mathcal G$.

---

## 1. Notation and imported facts

We use the standard conventions of volume~I `m3`:
\[
  (a;q)_n=\prod_{k=0}^{n-1}(1-aq^k),\qquad
  (a;q)_\infty=\prod_{k=0}^\infty(1-aq^k),
  \qquad
  \Gamma_q(z)=\frac{(1-q)^{1-z}(q;q)_\infty}{(q^z;q)_\infty},
\]
and
\[
  (I_q^\alpha f)(x)=\frac{x^{\alpha-1}}{\Gamma_q(\alpha)}
   \int_0^x(qt/x;q)_{\alpha-1}f(t)\,d_qt,
  \qquad
  \int_0^x g(t)\,d_qt:=x(1-q)\sum_{k=0}^\infty q^k g(xq^k).
\tag{1.1}
\]
We import from volume~I `m3` the diagonal action
\[
  I_q^\alpha x^n=\frac{\Gamma_q(n+1)}{\Gamma_q(n+\alpha+1)}x^{n+\alpha}
\tag{1.2}
\]
and the partial-theta transform obtained by applying it to $\vartheta$:
\[
  F_\alpha(q)=\sum_{n=0}^{\infty}q^{n^{2}}\frac{\Gamma_q(n+1)}{\Gamma_q(n+\alpha+1)}.
\tag{1.3}
\]
For $\alpha=1$ this gives the second formula in (0.1). We also import from volume~III `m3`, Lemma~4 (there denoted $R_m^{(\alpha)}$), the uniform $q$-Gamma ratio estimate: for fixed $\alpha>0$ there exist $t_\alpha>0$ and $C_\alpha<\infty$ such that, for $0<t\le t_\alpha$ and every integer $n\ge1$,
\[
  R_{n,t}(\alpha):=\frac{\Gamma_{e^{-t}}(n+1)}{\Gamma_{e^{-t}}(n+\alpha+1)}
   =t^\alpha\big(1-e^{-t(n+1)}\big)^{-\alpha}\big(1+\rho_{n,t}(\alpha)\big),
  \qquad
  |\rho_{n,t}(\alpha)|\le C_\alpha\Big(\frac1n+t\Big).
\tag{1.4}
\]
Classical inputs used below are: the convergence $\Gamma_q(z)\to\Gamma(z)$ as $q\to1^-$ for fixed $z>0$; the beta integral; the monotone integral comparison for decreasing functions; Euler's constant identity
\[
  \gamma=\int_0^1\frac{1-e^{-u}}u\,du-\int_1^\infty\frac{e^{-u}}u\,du;
\tag{1.5}
\]
and the modular transformation $\eta(-1/\tau)=\sqrt{-i\tau}\,\eta(\tau)$ of the Dedekind eta function. Full references and separation of archived and classical inputs are in `sources.md`.

We write
\[
  R_{n,t}(\alpha):=\frac{\Gamma_{e^{-t}}(n+1)}
   {\Gamma_{e^{-t}}(n+\alpha+1)},\qquad
  a_n(\alpha):=\frac{\Gamma(n+1)}{\Gamma(n+\alpha+1)}
   =\frac{1}{\Gamma(\alpha)}\int_0^1 x^n(1-x)^{\alpha-1}\,dx.
\tag{1.6}
\]
Notice $a_n(\alpha)\sim n^{-\alpha}$ as $n\to\infty$ and $a_0(\alpha)=1/\Gamma(1+\alpha)$.

---

## 2. Two elementary lemmas

### Lemma 2.1 (comparison of the $q$-Gamma ratio with $n^{-\alpha}$)

Fix $\alpha>0$. There exist $t_\alpha>0$ and $C_\alpha<\infty$ such that for $0<t\le t_\alpha$:
1. $R_{0,t}(\alpha)=1/\Gamma_{e^{-t}}(1+\alpha)\to1/\Gamma(1+\alpha)=a_0(\alpha)$ and $R_{0,t}(\alpha)=O_\alpha(1)$;
2. for every $n\ge1$ with $t(n+1)\le1$,
   \[
     \big|R_{n,t}(\alpha)-n^{-\alpha}\big|
       \le C_\alpha n^{-\alpha}\Big(\frac1n+t(n+1)+t\Big);
   \tag{2.1}
   \]
3. for every $n\ge1$ with $t(n+1)\ge1$,
   \[
     R_{n,t}(\alpha)\le C_\alpha t^\alpha
   \tag{2.2}
   \]
   and hence also $|R_{n,t}(\alpha)-n^{-\alpha}|\le C_\alpha t^\alpha$.

**Proof.** Part 1 is the classical limit $\Gamma_q\to\Gamma$, and positivity gives the uniform bound. For parts 2–3 put $x=t(n+1)$ and $\varphi(x):=(x/(1-e^{-x}))^\alpha$. Then (1.4) reads
\[
   R_{n,t}(\alpha)=(n+1)^{-\alpha}\varphi(x)\big(1+\rho_{n,t}(\alpha)\big).
\]
For $0<x\le1$ one has $\varphi(x)=1+O(x)$ and $\varphi(x)\le C$; for $x\ge1$ one has the elementary bound $1-e^{-x}\ge x/(1+x)$, so $\varphi(x)\le(1+x)^\alpha\le Cx^\alpha$. If $t(n+1)=x\le1$, then $(n+1)^{-\alpha}=n^{-\alpha}(1+O(1/n))$, $\varphi(x)=1+O(t(n+1))$, and $1+\rho=1+O(1/n+t)$; multiplying gives (2.1). If $x\ge1$, then
\[
   R_{n,t}(\alpha)\le (n+1)^{-\alpha}C x^\alpha(1+|\rho|)
      \le C' t^\alpha(1+|\rho|)\le C''t^\alpha,
\]
because $x=t(n+1)\ge1$ implies $(n+1)^{-\alpha}\le t^\alpha$ and $|\rho|\le C(1/n+t)\le C$. Finally $n^{- \alpha}\le C t^\alpha$ in the same region, proving the last assertion. $\square$

### Lemma 2.2 (pure power sums)

Let
\[
   S_\alpha(t):=\sum_{n=1}^{\infty}n^{-\alpha}e^{-tn^{2}}\qquad(t>0).
\]
1. If $0<\alpha<1$, then
   \[
     S_\alpha(t)=\frac{\Gamma\!\big(\frac{1-\alpha}{2}\big)}{2}\,
       t^{-(1-\alpha)/2}+O_\alpha(1).
   \tag{2.3}
   \]
2. If $\alpha=1$, then
   \[
     S_1(t)=-\frac12\log t+\frac{\gamma}{2}+O(\sqrt t).
   \tag{2.4}
   \]
3. More generally, for every $\beta>-1$ and $t\downarrow0$,
   \[
     \sum_{n=1}^{\infty}n^{\beta}e^{-tn^{2}}=O_\beta\big(t^{-(\beta+1)/2}\big),
   \tag{2.5}
   \]
   and for every $\alpha>1$, $S_\alpha(t)\to\zeta(\alpha)$.

**Proof.** (1) Let $f(x)=x^{-\alpha}e^{-tx^{2}}$. Since $\alpha>0$, $f$ is strictly decreasing on $(0,\infty)$. Hence
\[
  \int_1^\infty f(x)\,dx\le \sum_{n=1}^{\infty}f(n)\le f(1)+\int_1^\infty f(x)\,dx.
\]
Also $\int_0^1x^{-\alpha}e^{-tx^{2}}\,dx=\frac{1}{1-\alpha}+O(t)$ and $0<f(1)\le1$. Therefore
\[
  S_\alpha(t)=\int_0^\infty x^{-\alpha}e^{-tx^{2}}\,dx+O_\alpha(1).
\]
The substitution $y=tx^{2}$ gives $\int_0^\infty x^{-\alpha}e^{-tx^{2}}dx=\frac12\Gamma((1-\alpha)/2)t^{-(1-\alpha)/2}$, proving (2.3). The same comparison gives (2.5) for $\beta\in(-1,1)$; for general $\beta>-1$ split at $n\le t^{-1/2}$ and $n>t^{-1/2}$. For $\alpha>1$, $e^{-tn^{2}}\uparrow1$ and $n^{-\alpha}$ is summable, so dominated convergence gives $S_\alpha(t)\to\zeta(\alpha)$.

(2) Let $N=\lfloor t^{-1/2}\rfloor$ and $h=\sqrt t$. Then $Nh\to1$ and
\[
  H_N:=\sum_{n=1}^N\frac1n=\log N+\gamma+O(1/N)
      =-\frac12\log t+\gamma+O(h).
\]
On the other hand,
\[
  S_1(t)-H_N
   =\sum_{n=1}^N\frac{e^{-tn^2}-1}{n}
     +\sum_{n=N+1}^{\infty}\frac{e^{-tn^2}}{n}
   =h\Big[\sum_{n=1}^N F(nh)+\sum_{n=N+1}^{\infty}G(nh)\Big],
\]
where
\[
  F(y)=\frac{e^{-y^2}-1}{y}\quad(F(0):=0),\qquad
  G(y)=\frac{e^{-y^2}}{y}.
\]
The function $F$ is $C^1$ on $[0,1]$ (indeed $F(y)=-y+O(y^3)$, $F'(0)=-1$), so the right Riemann sum satisfies
$h\sum_{n=1}^NF(nh)=\int_0^{Nh}F(y)\,dy+O(h)=\int_0^1F(y)\,dy+O(h)$.
The function $G$ is decreasing on $[1,\infty)$ and integrable there, so
\[
  \int_{(N+1)h}^{\infty}G(y)\,dy\le h\sum_{n=N+1}^{\infty}G(nh)
   \le\int_{Nh}^{\infty}G(y)\,dy,
\]
and both bounds tend to $\int_1^\infty G$ because $Nh\to1$. Consequently
\[
  S_1(t)-H_N\longrightarrow
   \int_0^1\frac{e^{-y^2}-1}{y}\,dy+\int_1^\infty\frac{e^{-y^2}}{y}\,dy.
\]
Substituting $u=y^2$ gives
\[
  \int_0^1\frac{e^{-y^2}-1}{y}\,dy+\int_1^\infty\frac{e^{-y^2}}{y}\,dy
   =\frac12\left[\int_0^1\frac{e^{-u}-1}{u}\,du
      +\int_1^\infty\frac{e^{-u}}{u}\,du\right]
   =-\frac{\gamma}{2}
\]
by (1.5). Hence $S_1(t)=-\frac12\log t+\frac{\gamma}{2}+O(h)$, which is (2.4). $\square$

---

## 3. Proof of Theorem A

By (1.3),
\[
   F_\alpha(e^{-t})=\sum_{n=0}^{\infty}e^{-tn^{2}}R_{n,t}(\alpha).
\tag{3.1}
\]

### 3.1 The regime $0<\alpha<1$

The term $n=0$ is $R_{0,t}(\alpha)=O_\alpha(1)$ by Lemma~2.1(1). For $n\ge1$, split the sum into
$A_t=\{n\ge1:t(n+1)\le1\}$ and $B_t=\{n\ge1:t(n+1)>1\}$.

On $A_t$, (2.1) gives
\[
   \sum_{n\in A_t}e^{-tn^2}\big|R_{n,t}(\alpha)-n^{-\alpha}\big|
   \le C_\alpha\Big[
     \sum_{n\ge1}n^{-\alpha-1}
     +t\sum_{n\ge1}n^{1-\alpha}e^{-tn^2}
     +t\sum_{n\ge1}n^{-\alpha}e^{-tn^2}\Big].
\]
The first sum converges because $\alpha>0$. By (2.5), the second sum is
$O(t\cdot t^{-(2-\alpha)/2})=O(t^{\alpha/2})$, and the third is
$O(t\cdot t^{-(1-\alpha)/2})=O(t^{(1+\alpha)/2})$. Hence the total contribution of $A_t$ to the difference is $O_\alpha(1)+o(1)$.

On $B_t$, Lemma~2.1(3) gives $|R_{n,t}(\alpha)-n^{-\alpha}|\le C_\alpha t^\alpha$.
Moreover, for $n\in B_t$ we have $n\ge1/(2t)$ for $t$ small and therefore $tn^{2}\ge n/2$, so
\[
   \sum_{n\in B_t}e^{-tn^2}\big|R_{n,t}(\alpha)-n^{-\alpha}\big|
   \le C_\alpha t^\alpha\sum_{n\ge1/(2t)}e^{-n/2}
   =O_\alpha\big(t^\alpha e^{-1/(4t)}\big)=o(1).
\]
Combining these bounds with (3.1) and Lemma~2.2(1),
\[
   F_\alpha(e^{-t})
    =R_{0,t}(\alpha)+S_\alpha(t)+O_\alpha(1)+o(1)
    =\frac{\Gamma\!\big(\frac{1-\alpha}{2}\big)}{2}
        t^{-(1-\alpha)/2}+O_\alpha(1),
\]
which proves (0.2).

### 3.2 The logarithmic case $\alpha=1$

For $\alpha=1$ the $q$-Gamma recursion gives exactly
\[
   R_{n,t}(1)
     =\frac{\Gamma_{e^{-t}}(n+1)}{\Gamma_{e^{-t}}(n+2)}
     =\frac{1}{[n+1]_{e^{-t}}}
     =\frac{1-e^{-t}}{1-e^{-t(n+1)}}.
\tag{3.2}
\]
The $n=0$ term is $1$. For $n\ge1$ put
\[
   r_{n,t}:=\frac{1-e^{-t}}{1-e^{-t(n+1)}}-\frac1{n+1}.
\]
We claim $|r_{n,t}|\le C t$ uniformly for all $n\ge1$ and $0<t\le1$. Put $x=t(n+1)$.
If $x\ge1$, then
\[
  0<\frac{1-e^{-t}}{1-e^{-t(n+1)}}\le\frac{t}{1-e^{-1}},
  \qquad \frac1{n+1}=\frac{t}{x}\le t,
\]
so $|r_{n,t}|\le Ct$. If $0<x\le1$, write
\[
  (n+1)(1-e^{-t})-(1-e^{-x})
   =\int_0^x\big(e^{-v/(n+1)}-e^{-v}\big)\,dv
   \le \int_0^x v\,dv=\frac{x^2}{2},
\]
where we used $e^{-a v}-e^{-v}\le v$ for $0\le v\le1$ and $a=1/(n+1)\in(0,1]$. Also $1-e^{-x}\ge x e^{-x}$, hence
\[
  |r_{n,t}|
   =\frac{|(n+1)(1-e^{-t})-(1-e^{-x})|}
          {(n+1)(1-e^{-x})}
   \le\frac{x^{2}/2}{(n+1)x e^{-x}}
   =\frac{t e^{x}}2\le\frac e2\,t .
\]
Thus $|r_{n,t}|\le Ct$ in both cases. Since $\sum_{n\ge1}e^{-tn^2}=O(t^{-1/2})$, it follows that
\[
   \sum_{n\ge1}e^{-tn^2}\Big|
      \frac{1-e^{-t}}{1-e^{-t(n+1)}}-\frac1{n+1}\Big|=O(\sqrt t).
\]
Using (3.2), (3.1) and $\sum_{n\ge1}\frac1{(n+1)n}=1$ (with dominated convergence for the exponentially damped sum),
\[
\begin{aligned}
  F_1(e^{-t})
   &=1+\sum_{n\ge1}e^{-tn^2}\frac1{n+1}+O(\sqrt t)\\
   &=1+\sum_{n\ge1}\frac{e^{-tn^2}}{n}
      -\sum_{n\ge1}\frac{e^{-tn^2}}{n(n+1)}+O(\sqrt t)\\
   &=1+S_1(t)-1+O(\sqrt t)
    =-\frac12\log t+\frac{\gamma}{2}+O(\sqrt t),
\end{aligned}
\]
where Lemma~2.2(2) was used in the last step. This proves (0.3).

### 3.3 The regime $\alpha>1$

The $n=0$ term tends to $a_0(\alpha)=1/\Gamma(1+\alpha)$. For $n\ge1$ let again $A_t=\{n:t(n+1)\le1\}$, $B_t=\{n:t(n+1)>1\}$.
On $A_t$, Lemma~2.1(2) gives $R_{n,t}(\alpha)\le C_\alpha n^{-\alpha}$ for all large $n$ and all small $t$; since $\alpha>1$, the sequence $(n^{-\alpha})_{n\ge1}$ is summable. Moreover, for each fixed $n$ we have $R_{n,t}(\alpha)\to a_n(\alpha)$ (classical $\Gamma_{e^{-t}}\to\Gamma$). Since $e^{-tn^2}\to1$, dominated convergence on $A_t$ gives
\[
   \sum_{n\in A_t}e^{-tn^2}R_{n,t}(\alpha)\longrightarrow
     \sum_{n=1}^{\infty}a_n(\alpha)
   =\frac1{\Gamma(\alpha)}\int_0^1\frac{(1-x)^{\alpha-1}}{1-x}\,dx
   =\frac{1}{(\alpha-1)\Gamma(\alpha)}
   =\frac1{\Gamma(\alpha-1)} .
\]
On $B_t$, Lemma~2.1(3) gives $R_{n,t}(\alpha)\le C_\alpha t^\alpha$; as above $n\in B_t$ implies $tn^2\ge n/2$, hence
\[
  0\le\sum_{n\in B_t}e^{-tn^2}R_{n,t}(\alpha)
    \le C_\alpha t^\alpha\sum_{n\ge1/(2t)}e^{-n/2}=o(1).
\]
Adding the $n=0$ term gives (0.4). $\square$

---

## 4. Proof of Theorem B: absence of a product/eta evaluation

We first record the radial asymptotic of one generalized $q$-Pochhammer factor.

### Lemma 4.1 (cusp asymptotic of $(q^a;q^b)_\infty$)

Let $a,b>0$ and $q=e^{-t}$, $t\to0^{+}$. Then, with $T=bt$ and $c=a/b$,
\[
   (q^a;q^b)_\infty
     =\frac{\sqrt{2\pi}}{\Gamma(c)}\,
        T^{\frac12-c}e^{-\pi^2/(6T)}\big(1+O(T)\big)
     \qquad(t\to0^+).
\tag{4.1}
\]
In particular, if $a,b\in\mathbb Q_{>0}$, then
\[
   (q^a;q^b)_\infty
     =C(a,b)\,t^{\frac12-\frac ab}e^{-\pi^2/(6bt)}\big(1+O(t)\big)
\]
with $C(a,b)=(2\pi)^{1/2}b^{\frac12-\frac ab}/\Gamma(a/b)$.

**Proof.** Put $Q=e^{-T}=q^b$, so $q^a=Q^c$ with $c=a/b>0$. Set $\tau=iT/(2\pi)$, so $Q=e^{2\pi i\tau}$. The modular transformation $\eta(-1/\tau)=\sqrt{-i\tau}\,\eta(\tau)$ and the product $\eta(\tau)=e^{\pi i\tau/12}(Q;Q)_\infty$ give
\[
   (Q;Q)_\infty
    =e^{T/24}\eta\!\left(\frac{iT}{2\pi}\right)
    =\sqrt{\frac{2\pi}{T}}\,e^{-\pi^2/(6T)}
      \big(1+O(T)\big)
      \big(1+O(e^{-4\pi^2/T})\big).
\]
From the $q$-Gamma definition,
\[
   (Q^c;Q)_\infty=(1-Q)^{1-c}\,\frac{(Q;Q)_\infty}{\Gamma_Q(c)}.
\]
By the classical limit with rate $\Gamma_Q(c)=\Gamma(c)(1+O(T))$ as $T\to0^+$ ($c>0$; standard Euler--Maclaurin expansion of the $q$-Gamma product), and since $(1-Q)^{1-c}=T^{1-c}(1+O(T))$, we obtain (4.1). $\square$

For completeness we record the eta quotient case explicitly: for $\delta\ge1$,
\[
   \eta(\delta\tau)
     =\sqrt{\frac{2\pi}{\delta t}}\,
       e^{-\pi^2/(6\delta t)}\big(1+o(1)\big)
     \qquad(\tau=it/(2\pi),\ t\to0^+),
\tag{4.2}
\]
which is the special case $a=b=\delta$ of (4.1) (up to the harmless factor $e^{-\delta t/24}=1+o(1)$).

### Lemma 4.2 (no logarithmic cusp terms in the class $\mathcal G$)

Let $G$ be any finite $\mathbb C$-linear combination of functions of the form (0.5). If $G\not\equiv0$, then there exist $A\in\pi^2\mathbb Q$, $\beta\in\mathbb Q$ and $c\ne0$ such that
\[
   G(e^{-t})=c\,t^\beta e^{-A/t}\big(1+o(1)\big)
   \qquad(t\to0^+).
\tag{4.3}
\]
In particular, no nonzero $G$ of the form (0.5) satisfies $G(e^{-t})=-\frac12\log t+O(1)$.

**Proof.** A rational function $R$ evaluated at $q^{1/M}=e^{-t/M}\to1$ has a finite Laurent expansion at $1$, so
\[
   R(e^{-t/M})=c_R\,t^{\nu_R}\big(1+O(t^{1/M})\big)
\]
for some $\nu_R\in\mathbb Z$ and $c_R\in\mathbb C$ (or $R\equiv0$). Multiplying (4.1) over the finitely many factors in (0.5) gives an asymptotic
\[
   R(q^{1/M})\prod_{\nu=1}^{r}(q^{a_\nu};q^{b_\nu})_\infty^{m_\nu}
     =C\,t^{\beta}e^{-A/t}\big(1+O(t^{\theta})\big),
\tag{4.4}
\]
where
\[
   A=\frac{\pi^{2}}6\sum_{\nu=1}^{r}\frac{m_\nu}{b_\nu}\in\pi^{2}\mathbb Q,
   \qquad
   \beta=\nu_R+\sum_{\nu=1}^{r}m_\nu\Big(\frac12-\frac{a_\nu}{b_\nu}\Big)\in\mathbb Q.
\]
Eta quotients are included because $\eta(\delta\tau)=e^{-\delta t/24}(q^\delta;q^\delta)_\infty$, whose asymptotic is (4.2), again of the form (4.4).

Now take a finite sum $\sum_{j=1}^{L}C_jt^{\beta_j}e^{-A_j/t}(1+O(t^{\theta_j}))$ of nonzero terms of the form (4.4), where $\theta_j>0$ (the only noninteger power in $R(e^{-t/M})$ is $t^{1/M}$). Group the terms according to their distinct values of $A_j$. Let $A_*$ be the smallest value for which the corresponding group is not identically zero. For every other value $A>A_*$, the ratio between the two exponential factors is
\[
   e^{-(A-A_*)/t}\longrightarrow0
   \qquad(t\to0^+),
\]
so those groups are negligible relative to the $A_*$-group. Each group has a finite asymptotic expansion in powers of $t^{1/L}$ for some common integer $L$ (coming from the rational exponents $\beta_j$, the $O(t^{1/M})$ rational-function terms and the $O(t)$ product terms), with no logarithmic terms. After collecting equal exponents and cancelling the coefficients that vanish, a nonzero finite combination has a first nonzero term $C_*t^{\beta_*}e^{-A_*/t}$ with $C_*\ne0$; subsequent terms are smaller powers of $t^{1/L}$. This yields (4.3). A function of this form is super-polynomially large or small if $A_*\ne0$, and behaves like a power of $t$ if $A_*=0$; none of these is $-\frac12\log t+O(1)$. $\square$

### Completion of the proof of Theorem B

By Theorem A(2), $F_1(e^{-t})=-\frac12\log t+\frac{\gamma}{2}+O(\sqrt t)$. If $F_1$ coincided near $q=1$ with an element $G\in\mathcal G$, then Lemma~4.2 would force $G(e^{-t})$ to have the form (4.3), contradicting the logarithmic term $-\frac12\log t$. Therefore $F_1\notin\mathcal G$. $\square$

---

## 5. Scope, limitations, and relation to the archives

* **What is new.** Theorem A gives the complete radial cusp asymptotics of $I_q^\alpha\vartheta(1)$ for every $\alpha>0$ (three regimes, with explicit leading constants and the exact logarithmic term $-\frac12\log t+\frac{\gamma}{2}$ at $\alpha=1$). Theorem B converts the logarithmic singularity into a rigorous negative answer to the product/eta evaluation question for $F_1$ in the precise class $\mathcal G$ of finite rational combinations of generalized $q$-Pochhammer products and eta quotients.
* **What is imported.** The exact transforms (0.1)/(1.3) and the diagonal action (1.2) are archived volume~I `m3` results. The uniform $q$-Gamma ratio estimate (1.4) is archived volume~III `m3`, Lemma~4. The remaining arguments (Lemmas 2.1, 2.2, 4.1, 4.2 and Theorems A, B) are proved here from elementary analysis and the classical facts in `sources.md`.
* **What is not claimed.** (i) No complex-$q$ sectorial asymptotic is asserted; we treat the radial limit $q=e^{-t}$, $t\to0^+$. (ii) The negative product/eta statement is proved for the class $\mathcal G$ of finite generalized-product/rational expressions; arbitrary infinite $q$-series identities or mock-modular expressions are not classified. (iii) The Ramanujan $q$-Airy transform $I_q^\alpha\mathcal A_q$ is not treated here; its product/eta evaluation remains open. (iv) For $0<\alpha<1$ and $\alpha>1$ the leading cusp term is a power/constant and by itself does not exclude every eta quotient with the same power; we state the definitive exclusion only at the logarithmic point $\alpha=1$. No literature-priority claim is made.
* **Relation to archived open questions.** Volume~I `m3` proved the transforms (5.2)–(5.6) and explicitly stated that no product or eta evaluation was claimed; volume~II `m3` later sharpened the $q\to1^-$ operator theory. The present report resolves the $\alpha=1$, $x=1$ partial-theta product/eta question negatively and supplies the exact cusp invariant responsible.

---

## 6. Numerical verification

`verify.py` uses fixed loops and `mpmath` at fixed precision; no randomness is used. It checks:

1. the archived transform formula (0.1) at $\alpha=1$ against direct Jackson $q$-integration;
2. the logarithmic asymptotic (0.3) for $t=10^{-2},10^{-3},10^{-4},10^{-5},10^{-6}$, including the explicit bound $\big|F_1(e^{-t})+\frac12\log t-\frac{\gamma}{2}\big|\le3\sqrt t$;
3. the power-law asymptotic (0.2) at $\alpha=\frac12$ and the finite limit (0.4) at $\alpha=2$ using an independent product-tail evaluation of the $q$-Gamma ratio;
4. the asymptotic formula (4.1) for a non-eta generalized $q$-Pochhammer factor $(q^{1/3};q^{1/2})_\infty$ and for $\eta(\tau)$;
5. the $q$-Gamma ratio algorithm against `mpmath.qgamma` at a moderate $q=0.5$.

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.
