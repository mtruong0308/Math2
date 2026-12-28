# Individual asymptotics and a full asymptotic expansion for the fractional partition numbers $p_\alpha(n)$, $0<\alpha<1$

**Answer to the open question.** The individual asymptotic is **true** for every fixed $\alpha>0$, and in particular for every $0<\alpha<1$. The restriction $\alpha\ge 1$ in the previous volume was an artifact of the monotone Tauberian route, not a real obstruction. We prove the sharper statement that $p_\alpha(n)$ has a complete asymptotic expansion in powers of
\[
  X^{-1},\qquad X=\pi\sqrt{\frac{\alpha n}{6}},
\]
with explicit coefficients, and with a rigorous remainder $O_{\alpha,R}(X^{-R})$ for every fixed $R$. The proof is a direct circle-method/saddle-point proof: the modular transformation of $\eta$ gives the local model at the principal cusp, while an elementary product estimate controls all minor arcs. No Tauberian theorem and no monotonicity assumption are used.

---

## 1. Setting and main theorem

For $\alpha>0$ and $|q|<1$, put
\[
  P_\alpha(q):=(q;q)_\infty^{-\alpha}=\exp\!\bigl(\alpha B(q)\bigr),
  \qquad
  B(q)=-\sum_{m=1}^\infty \operatorname{Log}(1-q^m)
      =\sum_{m=1}^\infty \frac{\sigma_1(m)}{m}q^m,
\]
where $\sigma_1(m)=\sum_{d\mid m}d$. Write
\[
  P_\alpha(q)=\sum_{n=0}^\infty p_\alpha(n)q^n .
\]
For integer $\alpha=m\ge1$, $p_m(n)$ counts $m$-coloured partitions; for $\alpha=1$, $p_1(n)=p(n)$ is the ordinary partition function; for real $\alpha>0$, $p_\alpha(n)>0$ (proved in the previous volume, Theorem 4.1, and also immediate from the positive-coefficient logarithm).

Put
\[
  c:=\frac{\alpha\pi^2}{6},
  \qquad
  X:=\sqrt{cn}=\pi\sqrt{\frac{\alpha n}{6}},
  \qquad
  C_\alpha:=\frac{\alpha^{(\alpha+1)/4}}{2^{\alpha/2+1}6^{(\alpha+1)/4}}.
\tag{1.1}
\]

### Theorem 1.1 (complete asymptotic expansion)

Fix $\alpha>0$. There is a sequence of real polynomials $b_j(\alpha)$ in $\alpha$ and $\pi^2$, with $b_0(\alpha)=1$, explicitly defined by (1.4) below, such that for every integer $R\ge1$,
\[
  p_\alpha(n)
   = C_\alpha\, n^{-(\alpha+3)/4} e^{\pi\sqrt{2\alpha n/3}}
     \left(\sum_{j=0}^{R-1} b_j(\alpha)X^{-j}
       +O_{\alpha,R}(X^{-R})\right),
  \qquad X=\pi\sqrt{\frac{\alpha n}{6}},
\tag{1.2}
\]
as $n\to\infty$. In particular,
\[
  p_\alpha(n)\sim
    \frac{\alpha^{(\alpha+1)/4}}{2^{\alpha/2+1}6^{(\alpha+1)/4}}\,
    n^{-(\alpha+3)/4}
    \exp\!\left(\pi\sqrt{\frac{2\alpha n}{3}}\right).
\tag{1.3}
\]
For $0<\alpha<1$, (1.3) is the individual asymptotic left open in the
previous volume (where only the cumulative asymptotic was unconditional
there); in particular it confirms, rather than disproves, the expected
formula.

The coefficients are obtained from the formal Gaussian expansion as follows. With $c=\alpha\pi^2/6$, define
\[
  q_m(y):=i^{m+2}y^{m+2}-\frac{\alpha\,i^m}{2m}y^m
          +\mathbf 1_{\{m=3\}}\frac{i\alpha c}{24}\,y,
  \qquad m\ge1,
\tag{1.4}
\]
and let $R_n(y)$ be the polynomials defined by the formal identity
\[
  \exp\!\left(\sum_{m\ge1}q_m(y)\varepsilon^m-\frac{\alpha c}{24}\varepsilon^2\right)
   =\sum_{n\ge0}R_n(y)\varepsilon^n .
\tag{1.5}
\]
Then
\[
  b_j(\alpha)=\frac{1}{\sqrt{\pi}}\int_{-\infty}^{\infty}e^{-y^2}R_{2j}(y)\,dy
  =\mathbb E\!\left[R_{2j}(Y)\right],
\tag{1.6}
\]
where $Y$ is Gaussian with density $\pi^{-1/2}e^{-y^2}$ (so $\mathbb E[Y^{2k}]=(2k-1)!!/2^k$). The odd $R_{2j+1}$ are odd polynomials and integrate to zero. The first coefficients are
\[
  b_0(\alpha)=1,
\]
\[
  b_1(\alpha)
   =-\frac{(\alpha+1)(\alpha+3)}{16}-\frac{\alpha^2\pi^2}{144},
\tag{1.7}
\]
\[
  b_2(\alpha)=
  \frac{
    \alpha^4\pi^4+18\alpha^4\pi^2+81\alpha^4
    +144\alpha^3\pi^2+648\alpha^3
    +270\alpha^2\pi^2+1134\alpha^2-648\alpha-1215
  }{41472},
\tag{1.8}
\]
and $b_3(\alpha)$ is recorded in Appendix A (in the compact variable $c=\alpha\pi^2/6$). Equivalently, (1.7) gives the sharp second-order statement
\[
  \frac{p_\alpha(n)}{C_\alpha n^{-(\alpha+3)/4}e^{2X}}
   =1
    -\left(\frac{(\alpha+1)(\alpha+3)}{16}
            +\frac{\alpha^2\pi^2}{144}\right)\frac{1}{X}
    +O_\alpha(X^{-2}),
\tag{1.9}
\]
where $2X=\pi\sqrt{2\alpha n/3}$. In particular the leading term is approached from below for large $n$, and the rate is $X^{-1}=O(n^{-1/2})$.

### Corollary 1.2 (eventual strict monotonicity)

For every fixed $\alpha>0$ (in particular every $0<\alpha<1$), there exists $n_0(\alpha)$ such that
\[
  p_\alpha(n+1)>p_\alpha(n)\qquad\text{for all }n\ge n_0(\alpha).
\tag{1.10}
\]
Thus the failure of weak monotonicity at small $n$ (e.g. $p_{1/10}(3)<p_{1/10}(2)$) is only a finite-range phenomenon.

#### Proof of Corollary 1.2
Use (1.2) with $R=2$, so that $p_\alpha(n)=M_n(1+E_n)$ with
$M_n=C_\alpha n^{-(\alpha+3)/4}e^{2X_n}$ and $E_n=O_\alpha(X_n^{-2})=O_\alpha(n^{-1})$.
Then
\[
  \log\frac{p_\alpha(n+1)}{p_\alpha(n)}
   =\log\frac{M_{n+1}}{M_n}+O_\alpha(n^{-1}).
\]
Now
\[
  \log\frac{M_{n+1}}{M_n}
   =\pi\sqrt{\frac{2\alpha}{3}}\bigl(\sqrt{n+1}-\sqrt n\bigr)
     -\frac{\alpha+3}{4}\log\!\left(1+\frac1n\right)
   =\frac{\pi\sqrt{2\alpha/3}}{2\sqrt n}+O_\alpha(n^{-1})>0
\]
for all sufficiently large $n$. Hence the logarithm of the ratio is eventually positive, proving (1.10). $\square$

---

## 2. Proof of Theorem 1.1

The proof has four steps: (i) coefficient extraction and the exact modular representation near $q=1$; (ii) a lower bound for the modulus of $P_\alpha$ on all minor arcs; (iii) a Laplace/Gaussian expansion on the major arc; (iv) assembly.

### 2.1 Coefficient integral and modular representation near $q=1$

Let $0<t<1$, $r=e^{-t}$, and put $z=t-i\theta$ for $-\pi\le\theta\le\pi$. Since $q=re^{i\theta}=e^{-z}$, Cauchy's formula gives
\[
  p_\alpha(n)
   =\frac{1}{2\pi}\int_{-\pi}^{\pi}
      P_\alpha(e^{-z})\,e^{nz}\,d\theta,
  \qquad z=t-i\theta.
\tag{2.1}
\]
(Indeed $\frac1{2\pi i}\oint P_\alpha(q)q^{-n-1}\,dq
 =\frac1{2\pi}\int_{-\pi}^{\pi}P_\alpha(re^{i\theta})r^{-n}e^{-in\theta}\,d\theta$.)

**Lemma 2.1 (modular representation in the right half-plane).**
For $\operatorname{Re}z>0$,
\[
  P_\alpha(e^{-z})
   =\left(\frac{z}{2\pi}\right)^{\alpha/2}
    \exp\!\left(\frac{c}{z}-\frac{\alpha z}{24}\right)
    F_\alpha(z),
\tag{2.2}
\]
where the power is the principal branch and
\[
  F_\alpha(z):=\prod_{m=1}^{\infty}\left(1-e^{-4\pi^2 m/z}\right)^{-\alpha}.
\tag{2.3}
\]
Moreover, if $z=t-i\theta$ with $t>0$ and $|\theta|\le t/4$, then
\[
  F_\alpha(z)=1+O_\alpha\!\left(e^{-64\pi^2/(17t)}\right),
\tag{2.4}
\]
and
\[
  P_\alpha(e^{-t})=\left(\frac{t}{2\pi}\right)^{\alpha/2}
    \exp\!\left(\frac{c}{t}-\frac{\alpha t}{24}\right)\bigl(1+O_\alpha(e^{-4\pi^2/t})\bigr).
\tag{2.5}
\]

#### Proof
Let $q=e^{-z}=e^{2\pi i\tau}$ with $\tau=iz/(2\pi)\in\mathbb H$. The Dedekind eta function satisfies $\eta(\tau)=e^{\pi i\tau/12}\prod_{m\ge1}(1-e^{2\pi im\tau})$ and the modular transformation
\[
  \eta(\tau)=(-i\tau)^{-1/2}\eta(-1/\tau),
\]
with the principal square root; here $-i\tau=z/(2\pi)$ and $\operatorname{Re}z>0$ makes the principal branch unambiguous. Since $(q;q)_\infty=e^{z/24}\eta(\tau)$ and $-1/\tau=2\pi i/z$, we get
\[
  P_\alpha(e^{-z})
   =e^{-\alpha z/24}\eta(\tau)^{-\alpha}
   =e^{-\alpha z/24}\left(\frac{z}{2\pi}\right)^{\alpha/2}\eta(-1/\tau)^{-\alpha},
\]
while
\[
  \eta(-1/\tau)^{-\alpha}
   =\exp\!\left(\frac{\alpha\pi^2}{6z}\right)
     \prod_{m\ge1}\left(1-e^{-4\pi^2 m/z}\right)^{-\alpha}.
\]
This gives (2.2). If $z=t-i\theta$ and $|\theta|\le t/4$, then
$\operatorname{Re}(1/z)=t/(t^2+\theta^2)\ge16/(17t)$, hence
$|e^{-4\pi^2/z}|\le e^{-64\pi^2/(17t)}<1/2$ for $t$ small. The standard
inequality $|1-w|\ge 1-|w|$ applied to the convergent product gives
(2.4). Formula (2.5) is the special case $\theta=0$. $\square$

### 2.2 Minor arcs: an elementary product lower bound

We use the product definition directly; no modular transformation is needed away from $\theta=0$.

**Lemma 2.2 (product ratio bound).**
Let $0<t\le 1/8$, $r=e^{-t}$, and $N:=\lfloor 1/(2t)\rfloor$. For every
$\theta\in[-\pi,\pi]$,
\[
  \log\frac{P_\alpha(r)}{|P_\alpha(re^{i\theta})|}
   \ge \frac{\alpha}{4}\sum_{m=1}^{N}\sin^2\!\left(\frac{m\theta}{2}\right).
\tag{2.6}
\]

#### Proof
For each $m\ge1$,
\[
  |1-r^me^{im\theta}|^2=(1-r^m)^2+4r^m\sin^2\!\left(\frac{m\theta}{2}\right)
   =(1-r^m)^2(1+x_m),
\]
where $x_m:=4r^m\sin^2(m\theta/2)/(1-r^m)^2>0$. Hence
\[
  \log\frac{P_\alpha(r)}{|P_\alpha(re^{i\theta})|}
   =\frac{\alpha}{2}\sum_{m=1}^{\infty}\log(1+x_m).
\tag{2.7}
\]
For $1\le m\le N$ we have $0<mt\le1/2$, so $r^m\ge e^{-1/2}>1/2$,
$1-r^m=1-e^{-mt}\le mt$, and
\[
  1-r^m=1-e^{-mt}\ge \frac{mt}{2}
\]
(the elementary bound $1-e^{-u}\ge u/2$ for $0\le u\le1/2$). Hence
\[
  x_m=\frac{4r^m\sin^2(m\theta/2)}{(1-r^m)^2}
  \ge \frac{2\sin^2(m\theta/2)}{m^2t^2}=:y_m.
\]
Since $\log(1+x)\ge\frac12\min(x,1)$ for $x\ge0$, and since
$m^2t^2\le1/4$ implies $\min(y_m,1)\ge\sin^2(m\theta/2)$ (indeed if
$y_m\le1$ then $y_m\ge 8\sin^2(m\theta/2)$, while if $y_m\ge1$ then
$1\ge\sin^2(m\theta/2)$), we obtain
$\log(1+x_m)\ge\frac12\sin^2(m\theta/2)$. Summing over $m\le N$ in (2.7) gives (2.6). $\square$

**Lemma 2.3 (sine-sum lower bound).**
There is an absolute constant $c_0>0$ (for instance $c_0=1/(768\pi^2)$
works) such that for every $N\ge1$ and every $0<\theta\le\pi$,
\[
  S_N(\theta):=\sum_{m=1}^{N}\sin^2\!\left(\frac{m\theta}{2}\right)
   \ge c_0\,N\min\bigl(1,(N\theta)^2\bigr).
\tag{2.8}
\]

#### Proof
We use $\sin x\ge 2x/\pi$ for $0\le x\le\pi/2$.

- If $N\theta\le 1/2$, then $m\theta/2\le1/4$ for $m\le N$, and
  \[
    S_N(\theta)\ge\sum_{m=1}^N\frac{m^2\theta^2}{\pi^2}
     \ge\frac{\theta^2N^3}{3\pi^2}
     =\frac{N(N\theta)^2}{3\pi^2}.
  \]
- If $1/2\le N\theta\le\pi$, the same estimate is valid for all $m\le N$; hence
  $S_N(\theta)\ge N(N\theta)^2/(3\pi^2)\ge N/(12\pi^2)$.
- If $\pi\le N\theta\le2\pi$, put $M=\lfloor\pi/\theta\rfloor$. Since
  $\pi/\theta\ge N/2$ (for $N\ge2$; the case $N=1$ is $S_1(\pi)=1$), we have
  $M\ge N/4$. For $m\le M$, $m\theta/2\le\pi/2$, so
  \[
    S_N(\theta)\ge\frac{\theta^2M^3}{3\pi^2}
     \ge\frac{\theta^2N^3}{192\pi^2}
     \ge\frac{N}{192},
  \]
  because $N\theta\ge\pi$.
- If $N\theta\ge2\pi$, use the exact identity
  \[
    \sum_{m=1}^N\cos(m\theta)=\frac12\left(\frac{\sin((N+\frac12)\theta)}{\sin(\theta/2)}-1\right).
  \]
  Since $|\sin((N+\frac12)\theta)/\sin(\theta/2)|\le 1/\sin(\theta/2)\le\pi/\theta$
  for $0<\theta\le\pi$, we get
  \[
    S_N(\theta)
      =\frac N2-\frac12\sum_{m=1}^N\cos(m\theta)
      =\frac{2N+1}{4}-\frac{\sin((N+\frac12)\theta)}{4\sin(\theta/2)}
      \ge\frac{2N+1}{4}-\frac{\pi}{4\theta}
      \ge\frac{3N}{8}
  \]
  because $\pi/\theta\le N/2$.

Choosing $c_0\le\min\{1/(12\pi^2),1/192,3/8\}$ gives (2.8). $\square$

**Corollary 2.4 (minor-arc saving).**
Let $0<t\le1/8$, let $A\ge1$ satisfy $A\sqrt t\le1/4$, and put
$\theta_0:=A t^{3/2}$ (so $0<\theta_0\le t/4$). Then for every
$\theta\in[-\pi,\pi]$ with $|\theta|\ge\theta_0$,
\[
  \log\frac{P_\alpha(e^{-t})}{|P_\alpha(e^{-t+i\theta})|}
   \ge c_*\,\alpha A^2,
  \qquad c_*:=\frac{c_0}{256}>0.
\tag{2.9}
\]

#### Proof
Combine (2.6) and (2.8) with $N=\lfloor1/(2t)\rfloor$, so
$1/(4t)\le N\le1/(2t)$.
If $|\theta|\le t$, then $N|\theta|\le1/2$ and $N|\theta|\ge|\theta|/(4t)$, hence
\[
  S_N(\theta)\ge c_0 N\left(\frac{\theta}{4t}\right)^2
   \ge \frac{c_0\theta^2}{64t^3}
   \ge \frac{c_0 A^2}{64}.
\]
If $|\theta|\ge t$, then $N|\theta|\ge1/4$, hence
$\min(1,(N|\theta|)^2)\ge1/16$ and
\[
  S_N(\theta)\ge \frac{c_0N}{16}\ge\frac{c_0}{64t}\ge\frac{c_0A^2}{64},
\]
because $A^2t\le1/16$. Multiplying by $\alpha/4$ from (2.6) gives (2.9). $\square$

**Remark 2.5.** Corollary 2.4 is the key minor-arc estimate. It shows that every
$\theta$ with $|\theta|\ge\theta_0$ loses a factor
$\exp(-c_*\alpha A^2)$; choosing $A$ of size $\sqrt{\log X}$ gives a saving
$X^{-c_*K}$ larger than any fixed power of $X$ at the endpoint
$\theta_0=A t^{3/2}=o(t)$.

### 2.3 Major arc: Laplace expansion

Let $c=\alpha\pi^2/6$, $X=\sqrt{cn}$, $t=c/X$, $\varepsilon=X^{-1/2}$, and
\[
  \theta_0=A t^{3/2},\qquad A=A(X)\to\infty,\quad A\sqrt t\to0.
\tag{2.10}
\]
Define the model major-arc integral
\[
  J(t,\theta_0)
   :=\frac1{2\pi}\int_{-\theta_0}^{\theta_0}
      \left(\frac{z}{2\pi}\right)^{\alpha/2}
      \exp\!\left(\frac{c}{z}-\frac{\alpha z}{24}\right)e^{nz}\,d\theta,
  \qquad z=t-i\theta.
\tag{2.11}
\]

**Lemma 2.6 (Laplace expansion).**
Fix $\alpha>0$ and $R\ge1$. Suppose (2.10) holds,
$A^2=O(\log X)$, and
\[
  e^{-cA^2}=O(X^{-(R+2)}).
\tag{2.12}
\]
Then, with $b_j(\alpha)$ defined by (1.4)–(1.6),
\[
  J(t,\theta_0)
   =\frac{c^{\alpha/2+1}\sqrt{\pi}}{(2\pi)^{\alpha/2+1}}\,
      X^{-(\alpha+3)/2}e^{2X}
      \left(\sum_{j=0}^{R-1}b_j(\alpha)X^{-j}
        +O_{\alpha,R}(X^{-R})\right).
\tag{2.13}
\]

#### Proof
Put $s=\theta/t=\varepsilon y$, $z=t(1-is)$, and
$y_0:=\theta_0/(t\varepsilon)=A\sqrt c$. Then
$d\theta=t\,ds=t\varepsilon\,dy$, and the elementary identities
\[
  \frac{c}{z}+\frac{X^2}{c}z
   =X\left(\frac{1}{1-is}+1-is\right),
  \qquad n=X^2/c,
\]
give, after factoring $e^{2X}$ and $e^{-Xs^2}$,
\[
  J(t,\theta_0)
   =\left(\frac{t}{2\pi}\right)^{\alpha/2+1}e^{2X}\varepsilon
     \int_{-y_0}^{y_0}e^{-y^2}
       \exp\!\left(\sum_{m\ge1}q_m(y)\varepsilon^m
         -\frac{\alpha c}{24}\varepsilon^2\right)dy,
\tag{2.14}
\]
where the $q_m$ are exactly those of (1.4). Indeed, expanding
\[
  X\left(\frac1{1-is}+1-is-2+s^2\right)
   =X\sum_{m\ge3}(is)^m,
  \qquad
  \frac{\alpha}{2}\log(1-is)
   =-\frac{\alpha}{2}\sum_{m\ge1}\frac{(is)^m}{m},
\]
and
\[
  -\frac{\alpha t}{24}+\frac{i\alpha ts}{24}
   =-\frac{\alpha c}{24}\varepsilon^2
     +\frac{i\alpha c}{24}\varepsilon^3 y
\]
with $s=\varepsilon y$, $t=c\varepsilon^2$, gives (1.4).

Let $R_n(y)$ be as in (1.5). Since $q_m$ has parity $m$ (and is purely
imaginary for real $y$), $R_n$ has parity $n$ and is real for even $n$.
On $|y|\le y_0$ we have
\[
  \rho:=\varepsilon y_0=A\sqrt c\,\varepsilon\to0,
  \qquad
  |Q(\varepsilon y)|\ll \rho(1+y_0^2),
\]
where $Q$ denotes the exponent in (2.14) without $e^{-y^2}$. Choose an
integer $L>2R+6$ and truncate the Taylor series of $Q$ in $s$ at degree
$L$. On $|s|\le\rho$ the truncation error is
$O(X|s|^{L+1}+|s|^{L+1})$, hence after $s=\varepsilon y$ it is
\[
  O\!\left(\varepsilon^{L-1}y_0^{L+1}\right)
   =O_{R}\!\left(X^{-R-1}\right)
\]
because $y_0^2=cA^2=O(\log X)$ under the hypothesis $A^2=O(\log X)$
(in the application below $A^2=(K/\alpha)\log X$). Expanding the exponential
then gives
\[
  \exp\!\left(\sum_{m\ge1}q_m(y)\varepsilon^m-\frac{\alpha c}{24}\varepsilon^2\right)
   =\sum_{n=0}^{L}R_n(y)\varepsilon^n
      +O_{R}\!\left(\varepsilon^{L}\,(1+y_0)^{L+2}\right)
\]
uniformly for $|y|\le y_0$. The Gaussian tail satisfies, for every fixed $M$,
$\int_{|y|>y_0}e^{-y^2}(1+|y|)^M\,dy\le C_M(1+y_0)^M e^{-y_0^2}$; by
(2.12), $y_0^2=cA^2$, and $y_0=O(\sqrt{\log X})$, this is
$O_R(X^{-R-1})$. Replacing the truncated integral
over $[-y_0,y_0]$ by the full Gaussian integral therefore changes it by
$O_R(X^{-R-1})$. On the full line, odd polynomials integrate to zero,
while
\[
  \frac{1}{\sqrt\pi}\int_{-\infty}^{\infty}e^{-y^2}R_{2j}(y)\,dy
   =b_j(\alpha).
\]
Retaining the even terms with $2j<2R$ gives
\[
  \int_{-y_0}^{y_0}e^{-y^2}e^{Q(\varepsilon y)}\,dy
   =\sqrt{\pi}\left(\sum_{j=0}^{R-1}b_j(\alpha)\varepsilon^{2j}
       +O_{\alpha,R}(\varepsilon^{2R})\right).
\tag{2.15}
\]
Substituting (2.15) into (2.14) and using
$\varepsilon^{2R}=X^{-R}$ and
\[
  \left(\frac{t}{2\pi}\right)^{\alpha/2+1}\varepsilon
   =\left(\frac{c}{2\pi X}\right)^{\alpha/2+1}X^{-1/2}
   =c^{\alpha/2+1}(2\pi)^{-\alpha/2-1}X^{-(\alpha+3)/2}
\]
gives (2.13). $\square$

### 2.4 Assembly: proof of Theorem 1.1

Fix $\alpha>0$ and $R\ge1$. Put
\[
  t=t_n:=\sqrt{\frac{c}{n}},\qquad X=\sqrt{cn},\qquad t=\frac{c}{X},
\]
and choose
\[
  A^2:=\frac{K}{\alpha}\log X,
\tag{2.16}
\]
where $K=K(\alpha,R)>0$ is a large constant to be specified. Then
$cA^2=K\pi^2\log X/6$ and $A\sqrt t\to0$; in particular, for all
sufficiently large $n$ we have $t\le1/8$, $A\ge1$ and $A\sqrt t\le1/4$.
Set $\theta_0=A t^{3/2}$.

Split the integral (2.1):
\[
  p_\alpha(n)
   =\underbrace{\frac1{2\pi}\int_{|\theta|\le\theta_0}P_\alpha(e^{-z})e^{nz}\,d\theta}_{=:I_{\rm maj}}
    +\underbrace{\frac1{2\pi}\int_{\theta_0\le|\theta|\le\pi}P_\alpha(e^{-z})e^{nz}\,d\theta}_{=:I_{\rm min}}.
\tag{2.17}
\]

**Major arc.** On $|\theta|\le\theta_0\le t/4$, Lemma 2.1 gives
$P_\alpha(e^{-z})=M(z)(1+O_\alpha(e^{-64\pi^2/(17t)}))$ with
$M(z)=(z/(2\pi))^{\alpha/2}e^{c/z-\alpha z/24}$. Hence
\[
  I_{\rm maj}
   =J(t,\theta_0)+O_\alpha\!\left(
      e^{-64\pi^2/(17t)}\,t^{\alpha/2}e^{2X}\right),
\tag{2.18}
\]
where we used $|z|\ll t$ and $|e^{nz}|=e^{nt}=e^X$ on the arc. Since
$t=c/X$ and $e^{-64\pi^2X/(17c)}$ is smaller than any power of $X$, the
error in (2.18) is $O_{\alpha,R}(X^{-R-2})$ times the main prefactor
$e^{2X}t^{\alpha/2+1}X^{-1/2}$. Also (2.12) holds once $K\pi^2/6\ge R+2$.

**Minor arc.** By Corollary 2.4, on
$\theta_0\le|\theta|\le\pi$ we have
$|P_\alpha(e^{-t+i\theta})|\le P_\alpha(e^{-t})e^{-c_*\alpha A^2}$. Since
$|e^{nz}|=e^X$ and, by (2.5),
$P_\alpha(e^{-t})\le C_\alpha' t^{\alpha/2}e^X$ for $t\le1/8$, we get
\[
  |I_{\rm min}|
   \le C_\alpha'\,t^{\alpha/2}e^{2X}e^{-c_*\alpha A^2}.
\tag{2.19}
\]
By (2.16),
\[
  e^{-c_*\alpha A^2}=e^{-c_*K\log X}=X^{-c_*K}.
\]
Comparing with the main size $e^{2X}t^{\alpha/2+1}X^{-1/2}$ (equivalently
$e^{2X}t^{(\alpha+3)/2}/\sqrt c$, from (2.13)) and using $t=c/X$, we have
\[
  \frac{|I_{\rm min}|}{\text{main size}}
   \ll t^{-1}X^{1/2}X^{-c_*K}
   \ll X^{3/2-c_*K}.
\]
Choosing $K$ so that $c_*K\ge R+2$ gives
$|I_{\rm min}|=O_{\alpha,R}(X^{-R})$ times the main prefactor.

**Conclusion.** Using Lemma 2.6 in (2.17)–(2.19),
\[
  p_\alpha(n)
   =\frac{c^{\alpha/2+1}\sqrt{\pi}}{(2\pi)^{\alpha/2+1}}\,
      X^{-(\alpha+3)/2}e^{2X}
      \left(\sum_{j=0}^{R-1}b_j(\alpha)X^{-j}
       +O_{\alpha,R}(X^{-R})\right).
\]
Since $X^{-(\alpha+3)/2}=(cn)^{-(\alpha+3)/4}$ and
\[
  \frac{c^{\alpha/2+1}\sqrt{\pi}}{(2\pi)^{\alpha/2+1}}\,
   c^{-(\alpha+3)/4}
  =\frac{c^{(\alpha+1)/4}}{2\sqrt{\pi}(2\pi)^{\alpha/2}}
  =\frac{\alpha^{(\alpha+1)/4}}{2^{\alpha/2+1}6^{(\alpha+1)/4}}
  =C_\alpha,
\]
this is exactly (1.2). Theorem 1.1 and Corollary 1.2 are proved. $\square$

---

## 3. Numerical verification

`verify.py` performs deterministic checks using exact rational arithmetic,
SymPy, and mpmath at 60 decimal digits. It checks:

1. the formal Gaussian expansion (1.4)–(1.6) and the explicit polynomials
   $b_0,b_1,b_2,b_3$;
2. positivity and exact rational coefficients of $p_{1/2}(n)$ through $n=24$,
   and the small-$n$ non-monotonicity $p_{1/10}(3)<p_{1/10}(2)$;
3. the leading asymptotic (1.3) for
   $\alpha\in\{1/10,1/3,1/2,2/3,9/10\}$ through $n=320$, together with
   the first- and second-order corrections (1.7)–(1.9);
4. the modular identity (2.2) at a genuinely complex point
   $z=0.05-0.01i$;
5. the minor-arc inequality (2.6) at sample values of $t,\theta$.

Representative values of the ratio $p_\alpha(n)/L_\alpha(n)$ where
$L_\alpha(n)=C_\alpha n^{-(\alpha+3)/4}e^{2X}$ are:
\[
\begin{array}{c|c|c|c}
  \alpha & n=100 & n=200 & n=300\\ \hline
  1/3 & 0.9614017 & 0.9725475 & 0.9776063 \\
  1/2 & 0.9618875 & 0.9730277 & 0.9779851 \\
  2/3 & 0.9607732 & 0.9722248 & 0.9773117
\end{array}
\]
(The same `coeffs_mp`/`lead` functions are used in `verify.py`, where the
residual scalings $(R_n-1)X\to b_1$ and
$(R_n-1-b_1/X)X^2\to b_2$ are checked with fixed tolerances.) The saved
output `verify_output.txt` ends with `ALL CHECKS PASSED`.

---

## 4. Proof status, scope, and imported facts

**Proved here.**
- Theorem 1.1: complete asymptotic expansion for $p_\alpha(n)$ for all
  fixed $\alpha>0$ and every order $R$; in particular the individual
  asymptotic (1.3) for every $0<\alpha<1$, answering the open question
  affirmatively.
- Corollary 1.2: eventual strict monotonicity for every fixed $\alpha>0$.
- Explicit first corrections $b_1,b_2$ (and $b_3$ in Appendix A).

**Imported classical facts (only these).**
- Euler product for $\eta(\tau)=e^{\pi i\tau/12}\prod_{n\ge1}(1-e^{2\pi in\tau})$
  and the modular transformation
  $\eta(-1/\tau)=\sqrt{-i\tau}\,\eta(\tau)$ with the principal branch
  (Apostol, Rademacher; also used in the previous volume, Theorem 2.1).
  See `sources.md`.
- Standard convergence of $\prod_{n\ge1}(1-q^n)$ and its logarithm for
  $|q|<1$; elementary inequalities and Gaussian moments
  $\mathbb E[Y^{2k}]=(2k-1)!!/2^k$.
- The recurrence $p_\alpha(n)=\frac{\alpha}{n}\sum_{k=1}^n\sigma_1(k)p_\alpha(n-k)$
  (proved in the previous volume, Theorem 4.1) is used only to generate
  numerical coefficients in `verify.py`, not in the proof.

**Not claimed here / remains open in other directions.**
- The arithmetic of $p_\alpha(n)$ for rational nonintegral $\alpha$
  (integrality, congruences, $p$-adic properties) is not addressed.
- Zeros of the polynomials $p_\alpha(n)$ in $\alpha$ are not addressed.
- Extension of (1.2) to varying $\alpha=\alpha(n)$ or to complex
  $\alpha$ outside $\operatorname{Re}\alpha>0$ is not claimed here.
- The leading-term result is classical (Wright 1934 / Meinardus 1954
  in the weighted-partition framework); the new content here is the
  direct self-contained circle-method proof and the full expansion
  with explicit coefficients and rigorous remainder bounds.

---

## Appendix A: $b_3(\alpha)$

With $c=\alpha\pi^2/6$,
\[
\begin{aligned}
b_3(\alpha)=-\frac{1}{663552}\Big(&
 27\alpha^6+54\alpha^5c+324\alpha^5+36\alpha^4c^2+864\alpha^4c+675\alpha^4\\
 &+8\alpha^3c^3+432\alpha^3c^2+4644\alpha^3c-3240\alpha^3\\
 &+1260\alpha^2c^2+9504\alpha^2c-9207\alpha^2
  +5670\alpha c+2916\alpha+8505\Big).
\end{aligned}
\]
