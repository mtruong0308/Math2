# Exact Besov regularity of the boundary-singular spectral half-Laplacian solution on $(-1,1)$

**Member:** `m8` (swarm `smy56pqbi`, direction `d7`).
**Files of this directory:** `report.md` (this file, complete proof), `sources.md`, `verify.py`, `verify_output.txt`.

**Scope and status.** This report continues the accepted report
`results/fractional_pde_findings_v/swarm_smy550zgn_m8/report.md`
(swarm `smy550zgn`, member `m8`, direction `d9`).  That report solved
$A_Su_\beta=f_\beta$ on $(-1,1)$ for
$$
A_S:=(-\Delta_D)^{1/2},\qquad
f_\beta(x):=(1-x^2)^{-\beta},\qquad 0<\beta<1,
$$
with zero exterior data, and proved the exact boundary asymptotic, the
exact derivative asymptotic and the sharp zero-extension Sobolev
threshold
$$
U_\beta\in H^\sigma(\mathbb R)\iff \sigma<\frac32-\beta,
\qquad U_\beta:=\mathbf 1_{(-1,1)}\,u_\beta .
$$
Its final section explicitly leaves open the **Besov-space
characterization** (the negative space $H^{-1/2}$ and weighted Besov
spaces are also named in Part I, Open Point 5 of
`results/fractional_pde_findings.tex`).  The present report settles
that open caveat for the same explicit family $f_\beta$:
for every $1\le p,q\le\infty$ and every $\sigma>0$ we prove
$$
U_\beta\in B^\sigma_{p,q}(\mathbb R)
\quad\Longleftrightarrow\quad
\Bigl[\sigma<1-\beta+\frac1p\Bigr]
\ \ \text{or}\ \ 
\Bigl[\sigma=1-\beta+\frac1p\ \text{and}\ q=\infty\Bigr].
\tag{0.1}
$$
Thus the Sobolev threshold $\sigma<\frac32-\beta$ of the archived report
is the $p=q=2$ slice of a complete Besov diagram, and at the endpoint
we additionally obtain the sharp $B^{3/2-\beta}_{2,\infty}$ membership
while $H^{3/2-\beta}=B^{3/2-\beta}_{2,2}$ fails.

**New ingredients.**  Besides the elementary one-sided power-cusp
Besov lemma (Lemma 2.1), the proof needs better control of the
boundary remainder than the $O_\beta(1)$ remainder of the archived
Theorem 2.  We prove a refined second-order derivative asymptotic
(Lemma 3.1),
$$
u_\beta'(1-\delta)
=-c_\beta\delta^{-\beta}+B_\beta+C_\beta\delta^{1-\beta}
 +O_\beta(\delta),
\qquad
C_\beta=\beta 2^{-\beta-1}\tan\frac{\pi\beta}{2},
$$
and its differentiated form
$$
u_\beta''(1-\delta)
=-\beta c_\beta\delta^{-\beta-1}+O_\beta(\delta^{-\beta}),
\qquad c_\beta=2^{-\beta}\cot\frac{\pi\beta}{2}.
$$
In particular the remainder $r_\beta(\delta):=u_\beta(1-\delta)-A(\beta)\delta^{1-\beta}$
satisfies $r_\beta''(\delta)=O_\beta(\delta^{-\beta})$, which yields
the required second-difference bounds for $\sigma\ge1$.

**What is not claimed.**  We do not characterize
$A_S^{-1}(H^{-1/2}(-1,1))$ as a space, nor treat general
$f\in H^{-1/2}$ with oscillating or multiple boundary singularities,
nor higher dimensions.  We only treat the explicit family
$f_\beta=(1-x^2)^{-\beta}$, $0<\beta<1$.  No literature-priority claim
is made.  All constants are explicit in $\beta,p,q,\sigma$.

---

## 0. Notation and imported facts

### 0.1 Besov spaces

Let $1\le p,q\le\infty$ and $\sigma>0$.  Choose an integer $m>\sigma$.
For $h\in\mathbb R$ put
$$
\Delta_h^m f(x):=\sum_{j=0}^m(-1)^{m-j}\binom mj f(x+jh),
\qquad
\omega_m(f,h)_p:=\sup_{|t|\le h}\|\Delta_t^m f\|_{L^p(\mathbb R)} .
$$
The Besov space $B^\sigma_{p,q}(\mathbb R)$ consists of all
$f\in L^p(\mathbb R)$ with
$$
\|f\|_{B^\sigma_{p,q}(\mathbb R)}
:=\|f\|_{L^p(\mathbb R)}
 +\left\|h^{-\sigma}\omega_m(f,h)_p\right\|_{L^q((0,\infty),\,dh/h)}
<\infty ,
\tag{0.2}
$$
with the usual supremum when $q=\infty$.  The space does not depend on
the admissible $m$; this is the standard difference characterization
(Triebel).  We use $m=1$ for $0<\sigma<1$, $m=2$ for
$1\le\sigma<2$, and the embedding
$$
B^\sigma_{p,q}(\mathbb R)\subset B^{\sigma'}_{p,q}(\mathbb R)
\qquad(\sigma>\sigma'>0)
\tag{0.3}
$$
in the nonmembership argument for $\sigma\ge2$.  Recall also
$H^\sigma(\mathbb R)=B^\sigma_{2,2}(\mathbb R)$ for every $\sigma>0$.

### 0.2 Archived results imported without proof

From `results/fractional_pde_findings_iv/swarm_smy53rnyl_m3/report.md`
and `results/fractional_pde_findings_ii/swarm_smy4zvbn2_m5/report.md`
we import the definition of $A_S$, its eigenbasis
$\varphi_n(x)=\sin\frac{n\pi(x+1)}2$ with eigenvalue $\frac{n\pi}2$,
and the exact Green kernel
$$
G_S(x,y)=\frac1\pi
 \log\frac{\cos\frac{\pi(x+y)}4}{\sin\frac{\pi|x-y|}4},
\qquad x,y\in(-1,1),\ x\ne y .
\tag{0.4}
$$
From `results/fractional_pde_findings_v/swarm_smy550zgn_m8/report.md` we
import, without re-proving:

* **(m8-T1)** For $0<\beta<1$, with
  $$
  A(\beta):=\frac{2^{-\beta}\cot(\pi\beta/2)}{1-\beta},
  $$
  one has, as $\delta\downarrow0$,
  $$
  u_\beta(1-\delta)=A(\beta)\delta^{1-\beta}+O_\beta(\delta).
  \tag{0.5}
  $$
* **(m8-T2)** With
  $$
  c_\beta:=2^{-\beta}\cot\frac{\pi\beta}2=A(\beta)(1-\beta)>0,
  $$
  one has
  $$
  u_\beta'(1-\delta)=-c_\beta\delta^{-\beta}+O_\beta(1),
  \tag{0.6}
  $$
  and the principal-value representation
  $$
  u_\beta'(1-\delta)=-\frac14\operatorname{pv}\!\int_0^2
   \bigl[\cot A-\operatorname{sgn}(\delta-\eta)\cot B\bigr]
   \eta^{-\beta}(2-\eta)^{-\beta}\,d\eta ,
  \tag{0.7}
  $$
  where $A=\pi(\delta+\eta)/4$, $B=\pi|\delta-\eta|/4$.
* **(m8-sym)** $u_\beta(-x)=u_\beta(x)$ for $|x|<1$, and $u_\beta$ is
  $C^\infty$ on $(-1,1)$.

Define
$$
\alpha:=1-\beta\in(0,1),\qquad
r_\beta(\delta):=u_\beta(1-\delta)-A(\beta)\delta^\alpha ,
\tag{0.8}
$$
so that (0.5) says $r_\beta(\delta)=O_\beta(\delta)$ and (0.6) says
$r_\beta'(\delta)=O_\beta(1)$ on $(0,1/4]$.

### 0.3 The zero extension

Let $U_\beta(x)=u_\beta(x)$ for $|x|<1$ and $U_\beta(x)=0$ for
$|x|\ge1$.  By (0.5), $U_\beta$ is continuous on $\mathbb R$ and
vanishes at $\pm1$.

---

## 1. Main theorem

> **Theorem 1.1 (exact Besov regularity).**  Let $0<\beta<1$,
> $1\le p,q\le\infty$ and $\sigma>0$.  Then, with
> $U_\beta$ as above,
> $$
> \boxed{\quad
> U_\beta\in B^\sigma_{p,q}(\mathbb R)
> \iff
> \Bigl[\sigma<1-\beta+\frac1p\Bigr]
> \ \text{or}\ 
> \Bigl[\sigma=1-\beta+\frac1p,\ q=\infty\Bigr].
> \quad}
> $$
> Equivalently:
> 1. $U_\beta\in B^\sigma_{p,q}(\mathbb R)$ for every
>    $\sigma<1-\beta+\frac1p$ and every $q$;
> 2. at the critical exponent $\sigma_*=1-\beta+\frac1p$,
>    $U_\beta\in B^{\sigma_*}_{p,\infty}(\mathbb R)$ while
>    $U_\beta\notin B^{\sigma_*}_{p,q}(\mathbb R)$ for every $q<\infty$;
> 3. $U_\beta\notin B^\sigma_{p,q}(\mathbb R)$ for every
>    $\sigma>1-\beta+\frac1p$ and every $q$.

The critical exponent always satisfies
$$
0<1-\beta+\frac1p\le 2-\beta<2.
\tag{1.1}
$$

**Corollary 1.2 (Sobolev slice).**  Taking $p=q=2$ gives
$$
U_\beta\in B^\sigma_{2,2}(\mathbb R)=H^\sigma(\mathbb R)
\iff \sigma<\frac32-\beta ,
$$
which is (m8-T3).  Taking $p=q=2$, $\sigma=\frac32-\beta$ gives the
new endpoint statement
$$
U_\beta\in B^{3/2-\beta}_{2,\infty}(\mathbb R),
\qquad
U_\beta\notin H^{3/2-\beta}(\mathbb R).
$$

**Corollary 1.3 (Hölder scale).**  Taking $p=q=\infty$:
$U_\beta\in B^\sigma_{\infty,\infty}$ iff $\sigma<1-\beta$ or
$(\sigma=1-\beta,\ q=\infty$), i.e. $U_\beta\in C^{0,1-\beta}$ but
$U_\beta\notin C^{0,\gamma}$ for $\gamma>1-\beta$.

The proof occupies Sections 2–4.

---

## 2. The one-sided power cusp

Let $\alpha\in(0,1)$ and $\chi\in C_c^\infty(\mathbb R)$ satisfy
$\chi=1$ on $[-\varepsilon,\varepsilon]$.  Put
$$
g(t):=\chi(t)\,t_+^\alpha,\qquad t_+^\alpha:=\max(t,0)^\alpha .
\tag{2.1}
$$
Define
$$
\Psi(s):=(s+1)_+^\alpha-s_+^\alpha,
\qquad
\Phi(s):=(s+2)_+^\alpha-2(s+1)_+^\alpha+s_+^\alpha .
\tag{2.2}
$$

> **Lemma 2.1 (one-sided power cusp).**  For every
> $1\le p,q\le\infty$ and every $\sigma>0$,
> $$
> g\in B^\sigma_{p,q}(\mathbb R)
> \iff
> \Bigl[\sigma<\alpha+\frac1p\Bigr]
> \ \text{or}\ 
> \Bigl[\sigma=\alpha+\frac1p,\ q=\infty\Bigr].
> \tag{2.3}
> $$
> More quantitatively, with $\varphi(t)=t_+^\alpha$ and
> $$
> \theta:=\alpha+\frac1p ,
> $$
> the following bounds hold for all sufficiently small $h>0$
> (constants depend only on $\alpha,\chi,p$):
> 1. if $p(1-\alpha)>1$ (i.e. $p\beta>1$), then
>    $$
>    c\,h^{\theta}\le \|\Delta_h g\|_{L^p(\mathbb R)}
>     \le C\,h^{\theta};
>    \tag{2.4}
>    $$
> 2. if $p(1-\alpha)=1$ (i.e. $p\beta=1$), then
>    $$
>    \|\Delta_h g\|_{L^p(\mathbb R)}
>     \le C\,h\,(1+\log\tfrac1h)^{1/p};
>    \tag{2.5}
>    $$
> 3. if $p(1-\alpha)<1$ (i.e. $p\beta<1$), then
>    $$
>    \|\Delta_h g\|_{L^p(\mathbb R)}\le C\,h ;
>    \tag{2.6}
>    $$
> 4. for every $1\le p\le\infty$,
>    $$
>    c\,h^{\theta}\le \|\Delta_h^2 g\|_{L^p(\mathbb R)}
>     \le C\,h^{\theta}.
>    \tag{2.7}
>    $$

For $p=\infty$ the interpretation is the $L^\infty$ norm and
$\theta=\alpha$.

*Proof.*  We first treat the pure power $\varphi(t)=t_+^\alpha$.

**(a) First differences.**  Homogeneity gives
$\Delta_h\varphi(t)=h^\alpha\Psi(t/h)$, so for $1\le p<\infty$
$$
\|\Delta_h\varphi\|_{L^p(\mathbb R)}^p
 =h^{\alpha p+1}\int_{-1}^{\infty}|\Psi(s)|^p\,ds .
\tag{2.8}
$$
As $s\to\infty$, $\Psi(s)=\alpha s^{\alpha-1}+O(s^{\alpha-2})$, so the
integral converges at $+\infty$ iff $p(1-\alpha)>1$; it is finite on
$(-1,\infty)$ because $\Psi$ is bounded there.  When $p(1-\alpha)>1$,
(2.8) gives $\|\Delta_h\varphi\|_p=J_p^{1/p}h^{\theta}$ for all $h>0$
with $J_p=\int_{-1}^{\infty}|\Psi|^p\in(0,\infty)$.  When
$p(1-\alpha)\le1$, restrict the integral in (2.8) to a bounded
interval $(-1,C/h)$: for $s\ge2$,
$$
|\Psi(s)|^p\le C s^{-p(1-\alpha)}=C s^{-1-(p(1-\alpha)-1)} .
$$
If $p(1-\alpha)<1$ this gives
$\int_{-1}^{C/h}|\Psi|^p=O(h^{-(1-p(1-\alpha))})$, and insertion in
(2.8) yields $h^{\alpha p+1}h^{-1+p(1-\alpha)}=h^p$, i.e.
$\|\Delta_h\varphi\|_p=O(h)$.  If $p(1-\alpha)=1$, the same integral is
$O(\log(1/h))$, giving
$\|\Delta_h\varphi\|_p=O(h(\log(1/h))^{1/p})$.

**(b) Second differences.**  Homogeneity gives
$\Delta_h^2\varphi(t)=h^\alpha\Phi(t/h)$, and
$$
\|\Delta_h^2\varphi\|_{L^p(\mathbb R)}^p
 =h^{\alpha p+1}\int_{-2}^{\infty}|\Phi(s)|^p\,ds .
\tag{2.9}
$$
Here $\Phi(s)=\alpha(\alpha-1)s^{\alpha-2}+O(s^{\alpha-3})$ as
$s\to\infty$, and for all $p\ge1$
$$
p(2-\alpha)=p(1+\beta)>1 .
\tag{2.10}
$$
Hence the integral in (2.9) is finite and positive; indeed $\Phi$ is
continuous and bounded on $[-2,\infty)$, $\Phi(0+)=2^\alpha-2\ne0$,
and the tail is integrable by (2.10).  Thus
$\|\Delta_h^2\varphi\|_p=J^{(2)}_p{}^{1/p}h^\theta$ for all $h>0$,
where $J^{(2)}_p=\int_{-2}^{\infty}|\Phi|^p\in(0,\infty)$.
For $p=\infty$, $\|\Delta_h\varphi\|_\infty=h^\alpha\|\Psi\|_\infty
\asymp h^\alpha$ and
$\|\Delta_h^2\varphi\|_\infty=h^\alpha\|\Phi\|_\infty
\asymp h^\alpha$, with both sup norms finite and positive.

**(c) Passing to the cutoff.**  We use the elementary finite-difference
Leibniz rule
$$
\Delta_h^m(\chi\varphi)(x)
 =\sum_{j=0}^m\binom mj\Delta_h^j\chi(x)\,
   \Delta_h^{m-j}\varphi(x+jh).
\tag{2.11}
$$
Since $\chi=1$ on $[-\varepsilon,\varepsilon]$, the difference
$\Delta_h^j\chi(x)$ vanishes for $x$ and all shifts in
$[-\varepsilon,\varepsilon]$, i.e. on a neighborhood of $0$; on its
support $\varphi$ is $C^\infty$ with bounded derivatives of all orders,
and $|\Delta_h^j\chi(x)|\le C_jh^j$ for $j\ge1$.  Thus:
* for $m=1$, the terms with $j=1$ are $O(h)$ in $L^p$ (and $O(h)$ in
  $L^\infty$), while the $j=0$ term is $\mathbf1_{\operatorname{supp}\chi}\Delta_h\varphi$, whose $L^p$
  norm obeys the bounds above;
* for $m=2$, the terms with $j\ge1$ are $O(h^2)$ in $L^p$ (and in
  $L^\infty$), while the $j=0$ term is again supported in
  $\operatorname{supp}\chi$.

Since $h^\theta\ge h^2$ for small $h$ (as $\theta<2$), and $h\ge h^2$,
all cutoff terms are absorbed into the stated upper bounds.  For the
lower bounds (2.4) and (2.7), restrict the integrals to
$t\in(0,\varepsilon/2)$ (respectively $t\in(0,\varepsilon/4)$) where
$\chi=1$ and all shifts stay in the region $\chi=1$; then
$\Delta_h^m g=\Delta_h^m\varphi$ there, and the scaled integrals
converge to the positive constants $J_p$ and $J_p^{(2)}$ because
$\varepsilon/h\to\infty$.  This proves all assertions. $\square$

---

## 3. Refined boundary asymptotics and the remainder

The remainder $r_\beta$ of (0.8) satisfies, by (0.5)–(0.6),
$$
|r_\beta(\delta)|\le C_\beta\delta,\qquad
|r_\beta'(\delta)|\le C_\beta,\qquad 0<\delta\le\tfrac14 .
\tag{3.1}
$$
We now strengthen this to a second-order expansion.

> **Lemma 3.1 (refined derivative asymptotic).**  Let $0<\beta<1$.
> There are constants $B_\beta\in\mathbb R$ and
> $$
> C_\beta:=\beta 2^{-\beta-1}\tan\frac{\pi\beta}{2}
> \tag{3.2}
> $$
> such that, as $\delta\downarrow0$,
> $$
> u_\beta'(1-\delta)
>  =-c_\beta\delta^{-\beta}+B_\beta+C_\beta\delta^{1-\beta}
>   +O_\beta(\delta),
> \tag{3.3}
> $$
> and
> $$
> u_\beta''(1-\delta)
>  =-\beta c_\beta\delta^{-\beta-1}+O_\beta(\delta^{-\beta}).
> \tag{3.4}
> $$
> Consequently the function $r_\beta$ of (0.8) satisfies
> $$
> r_\beta(\delta)=-B_\beta\delta+O_\beta(\delta^{2-\beta}),
> \qquad
> r_\beta''(\delta)=O_\beta(\delta^{-\beta})
> \quad(0<\delta\le\tfrac14).
> \tag{3.5}
> $$

*Proof.*  We start from (0.7).  Put
$F(x):=\cot x-\frac1x$ for $x>0$ and $F(0):=0$; $F$ is $C^\infty$
near $0$ (Taylor expansion of $\cot x$), odd, and satisfies
$|F(x)|\le x$ for $0<x\le\pi/2$ (Lemma 2.2 of the archived report).

For $\eta\in(0,\tfrac12)$ and $0\le\delta\le\tfrac14$, put
$A=\pi(\delta+\eta)/4$, $B=\pi|\delta-\eta|/4$.  Using
$\operatorname{sgn}(\delta-\eta)/B=1/(\delta-\eta)$ and the oddness of
$F$, we have
$$
\cot A-\operatorname{sgn}(\delta-\eta)\cot B
 =\frac4\pi\left(\frac1{\delta+\eta}-\frac1{\delta-\eta}\right)
  +R_1(\delta,\eta),
$$
where
$$
R_1(\delta,\eta)
 =F\!\left(\frac{\pi(\delta+\eta)}4\right)
 -F\!\left(\frac{\pi(\delta-\eta)}4\right).
\tag{3.6}
$$
This identity uses
$\operatorname{sgn}(\delta-\eta)F(\frac{\pi|\delta-\eta|}4)
 =F(\frac{\pi(\delta-\eta)}4)$.
On $(0,\frac12)\times(0,\frac14]$ the arguments lie in
$[-\frac{\pi}{8},\frac{3\pi}{16}]$, where $F$ is smooth with bounded
derivatives; hence $R_1$ is smooth and
$|\partial_\delta^jR_1|\le C$ for $j=0,1$.

On $\eta\in[\frac12,2]$ and $0\le\delta\le\frac14$, the bracket
$\cot A-\operatorname{sgn}(\delta-\eta)\cot B=\cot A+\cot B$ is smooth
in $(\delta,\eta)$ with bounded $\delta$-derivatives.  Therefore,
with
$$
P(\delta):=\frac2\pi\operatorname{pv}\int_0^{1/2}
 \frac{\eta^{1-\beta}}{(\delta^2-\eta^2)(2-\eta)^\beta}\,d\eta ,
\tag{3.7}
$$
decomposition of (0.7) gives
$$
u_\beta'(1-\delta)=P(\delta)+E(\delta),
\tag{3.8}
$$
where $E\in C^1([0,\frac14])$ and $\sup_{[0,1/4]}|E'|\le C_\beta$.
(Indeed, the coefficient of the model bracket is
$-\frac14\cdot\frac4\pi=-\frac1\pi$ and
$\frac1{\delta+\eta}-\frac1{\delta-\eta}
 =\frac{-2\eta}{\delta^2-\eta^2}$, giving (3.7).)

Now expand
$$
(2-\eta)^{-\beta}=\sum_{k=0}^\infty a_k\eta^k,
\qquad
a_k:=\frac{2^{-\beta-k}(\beta)_k}{k!},
\tag{3.9}
$$
uniformly for $|\eta|\le\frac12$.  Set, for $\delta\in(0,\frac14)$,
$$
M_k(\delta):=\frac2\pi\operatorname{pv}\int_0^{1/2}
 \frac{\eta^{k+1-\beta}}{\delta^2-\eta^2}\,d\eta ,
\qquad
P(\delta)=\sum_{k=0}^\infty a_kM_k(\delta).
\tag{3.10}
$$
The interchange is justified after the standard principal-value
subtraction at $\eta=\delta$: writing the numerator as its value at
$\eta=\delta$ plus a Lipschitz remainder makes the integral absolutely
convergent, and the series (3.9) converges uniformly together with all
its $\eta$-derivatives on $[0,\frac12]$.  The resulting series for
$P(\delta)$ converges absolutely for each fixed $\delta>0$, since
$|a_k|=O(2^{-k}k^{\beta-1})$ and $M_k(\delta)=O(1)$ for $k\ge2$
(see (3.13)–(3.14) below).

Put $r_k:=k+1-\beta$ and $T:=T(\delta):=1/(2\delta)$.  Scaling
$\eta=\delta t$ in (3.10) gives
$$
M_k(\delta)=\frac2\pi\,\delta^{r_k-1}I_{r_k}(T),
\qquad
I_r(T):=\operatorname{pv}\int_0^T\frac{t^r}{1-t^2}\,dt .
\tag{3.11}
$$
The elementary identity
$\frac{t^r}{1-t^2}=\frac{t^{r-2}}{1-t^2}-t^{r-2}$ yields, for $r>1$,
$$
I_r(T)=I_{r-2}(T)-\frac{T^{r-1}}{r-1}.
\tag{3.12}
$$
For the two base exponents we have, as $T\to\infty$,
$$
I_{1-\beta}(T)
 =-\frac\pi2\cot\frac{\pi\beta}{2}
  +\frac{T^{-\beta}}{\beta}+O(T^{-2-\beta}),
\tag{3.13}
$$
$$
I_{2-\beta}(T)
 =-\frac{T^{1-\beta}}{1-\beta}
  +\frac\pi2\tan\frac{\pi\beta}{2}+O(T^{-1-\beta}).
\tag{3.14}
$$
Indeed, (3.13) follows by expanding
$t^{1-\beta}/(1-t^2)=-t^{-1-\beta}(1+t^{-2}+\cdots)$ on $[1,\infty)$;
the constant is the classical principal value
$\operatorname{pv}\int_0^\infty t^{1-\beta}/(1-t^2)\,dt
=-\frac\pi2\cot(\pi\beta/2)$ (equivalently the Fourier-series
evaluation $I(\beta)$ in Lemma 2.1 of the archived report).  For
(3.14), the derivative of
$T\mapsto I_{2-\beta}(T)+T^{1-\beta}/(1-\beta)$ is
$T^{-\beta}/(1-T^2)$ (checking signs from
$I'_{2-\beta}(T)=T^{2-\beta}/(1-T^2)$), which is $O(T^{-2-\beta})$ at
infinity, so the finite limit exists; its value
$\frac\pi2\tan(\pi\beta/2)$ follows from the classical formula
$\operatorname{pv}\int_0^\infty t^a/(1-t^2)\,dt
=\frac\pi2\cot\frac{\pi(a+1)}2$ by analytic continuation in $a$ from
$0<a<1$ to $a=2-\beta$.

Using (3.12) iteratively, we obtain for every $m\ge0$:

* if $k=2m$,
  $$
  M_{2m}(\delta)
   =\frac2\pi\,\delta^{2m-\beta}I_{1-\beta}(T)
    -\frac2\pi\sum_{j=0}^{m-1}\frac{\delta^{2j}}{2m-2j-\beta};
  \tag{3.15}
  $$
* if $k=2m+1$,
  $$
  M_{2m+1}(\delta)
   =\frac2\pi\,\delta^{2m+1-\beta}I_{2-\beta}(T)
    -\frac2\pi\sum_{j=0}^{m-1}\frac{\delta^{2j}}{2m+1-2j-\beta}.
  \tag{3.16}
  $$

In particular, from (3.13)–(3.14):  for $k=0$,
$$
M_0(\delta)
 =-\cot\frac{\pi\beta}{2}\,\delta^{-\beta}
  +\frac{2^{\beta+1}}{\pi\beta}+O(\delta^2),
\tag{3.17}
$$
for $k=1$,
$$
M_1(\delta)
 =\tan\frac{\pi\beta}{2}\,\delta^{1-\beta}
  -\frac{2^\beta}{\pi(1-\beta)}+O(\delta^2),
\tag{3.18}
$$
(note $(2/\pi)\cdot 2^{\beta-1}=(2^\beta/\pi)$), and for $k\ge2$,
using $2m-\beta\ge2-\beta$, $2j\ge2$ for $j\ge1$,
$2m+1-\beta\ge3-\beta$ and $2m\ge2$,
$$
M_k(\delta)=\lambda_k+O\bigl(\delta^{2-\beta}\bigr),
\qquad
|\lambda_k|\le \frac{C}{k-\beta},
\tag{3.19}
$$
uniformly for $0<\delta<\frac14$.  Consequently, summing (3.10)
with the absolutely convergent coefficient series
$\sum_{k\ge0}|a_k|\,(1+|\lambda_k|)<\infty$, gives
$$
P(\delta)
 =-c_\beta\delta^{-\beta}+B_0
  +a_1\tan\frac{\pi\beta}{2}\,\delta^{1-\beta}
  +O(\delta^{2-\beta})
\tag{3.20}
$$
for a constant $B_0\in\mathbb R$.  Since
$a_1=\beta 2^{-\beta-1}=C_\beta/\tan(\pi\beta/2)$, the coefficient
of $\delta^{1-\beta}$ is $C_\beta$.  Adding
$E(\delta)=E(0)+O(\delta)$ and using
$O(\delta^{2-\beta})\subset O(\delta)$ (as $2-\beta>1$) proves (3.3)
with $B_\beta=B_0+E(0)$.

To prove (3.4), differentiate (3.11) using
$I_r'(T)=T^r/(1-T^2)$ and $T'(\delta)=-1/(2\delta^2)$; one obtains
for every $k\ge0$
$$
M_k'(\delta)=\frac2\pi\left[
 (r_k-1)\delta^{r_k-2}I_{r_k}(T)
 -\frac12\delta^{r_k-3}\frac{T^{r_k}}{1-T^2}\right].
\tag{3.21}
$$
From (3.13)–(3.14) and (3.15)–(3.16) this gives
$$
M_0'(\delta)=\beta\cot\frac{\pi\beta}{2}\,\delta^{-\beta-1}
 +O(\delta^{-1}),
\tag{3.22}
$$
$$
M_1'(\delta)=(1-\beta)\tan\frac{\pi\beta}{2}\,\delta^{-\beta}
 +O(\delta^{-1}),
\tag{3.23}
$$
and, for $k\ge2$, because the terms containing $I_{r_k}(T)$ are
controlled by the recurrence (3.12)–(3.14),
$$
|M_k'(\delta)|\le Ck\,\delta^{-1}.
\tag{3.24}
$$
The series $\sum_{k\ge2}|a_k|\,|M_k'(\delta)|$ converges uniformly on
compact subsets of $(0,\frac14)$ by (3.24) and
$\sum k|a_k|<\infty$; hence termwise differentiation is valid and
$P$ is $C^1$ there.  Multiplying $a_0=2^{-\beta}$ and
$a_1=\beta 2^{-\beta-1}$ and using $a_0\beta\cot(\pi\beta/2)=\beta c_\beta$
gives
$$
P'(\delta)
 =\beta c_\beta\delta^{-\beta-1}+O(\delta^{-\beta})
\qquad(\delta\downarrow0),
\tag{3.25}
$$
because $\delta^{-1}=O(\delta^{-\beta})$ and the $\delta^{-\beta}$ term
from $a_1M_1'$ is absorbed into the remainder.  Since
$u_\beta'(1-\delta)=P(\delta)+E(\delta)$ and
$-\frac{d}{d\delta}u_\beta'(1-\delta)=u_\beta''(1-\delta)$, we get
$$
u_\beta''(1-\delta)
 =-P'(\delta)-E'(\delta)
 =-\beta c_\beta\delta^{-\beta-1}+O(\delta^{-\beta}),
$$
which is (3.4).

Finally, $r_\beta(\delta)=u_\beta(1-\delta)-A(\beta)\delta^\alpha$
satisfies, using (3.3),
$$
r_\beta'(\delta)
 =-u_\beta'(1-\delta)-A(\beta)\alpha\delta^{\alpha-1}
 =-B_\beta+O(\delta^{1-\beta}),
\tag{3.26}
$$
because $A(\beta)\alpha=c_\beta$.  Integrating from $0$ (where
$r_\beta(0+)=0$ by (0.5)) gives
$r_\beta(\delta)=-B_\beta\delta+O(\delta^{2-\beta})$.  Differentiating
again and using (3.4),
$$
r_\beta''(\delta)
 =u_\beta''(1-\delta)+c_\beta\beta\delta^{-\beta-1}
 =O(\delta^{-\beta}),
$$
which proves (3.5). $\square$

---

## 4. Proof of Theorem 1.1

### 4.1 Localization at the two endpoints

Choose $\varepsilon>0$ small and $\chi\in C_c^\infty(\mathbb R)$ with
$0\le\chi\le1$, $\chi=1$ on $[-\varepsilon,\varepsilon]$ and
$\operatorname{supp}\chi\subset(-1/2,1/2)$.  Put
$$
g_\pm(x):=\chi(1\mp x)\,(1\mp x)_+^\alpha ,
\tag{4.1}
$$
and extend $r_\beta$ from $(0,\frac14)$ by $0$ for $t\le0$ and cutoff:
$$
R_+(x):=\chi(1-x)\,r_\beta(1-x)\ \ (x<1),\qquad R_+(x):=0\ \ (x\ge1),
\tag{4.2}
$$
and similarly $R_-(x):=\chi(1+x)r_\beta(1+x)$ for $x>-1$, $R_-(x)=0$
for $x\le-1$.  By evenness of $u_\beta$ and (0.5), (0.8),
$$
U_\beta
 =A(\beta)\bigl(g_+ + g_-\bigr)+R_+ + R_- + S ,
\tag{4.3}
$$
where $S:=(1-\chi(1-x)-\chi(1+x))U_\beta$ is $C_c^\infty(\mathbb R)$
because $u_\beta\in C^\infty(-1,1)$ and $\operatorname{supp}S$ is
contained in $|x|\le 1-\varepsilon$ with a smooth compactly supported
cutoff.  Also $R_\pm$ are compactly supported.

We use the following remainder regularity.

> **Lemma 4.1 (remainder bounds).**  Let $1\le p\le\infty$.
> 1. $\|R_\pm\|_{B^\sigma_{p,q}}<\infty$ for every $0<\sigma<1$
>    and every $q\in[1,\infty]$.
> 2. Put
>    $$
>    \kappa_p:=\min\Bigl\{2,\ 2-\beta+\frac1p\Bigr\}.
>    \tag{4.4}
>    $$
>    For all sufficiently small $h>0$,
>    $$
>    \|\Delta_h^2R_\pm\|_{L^p(\mathbb R)}
>      \le C_\beta h^{\kappa_p}\bigl(1+\log\tfrac1h\bigr)^{1/p}
>      \quad(1\le p<\infty),
>    \qquad
>    \|\Delta_h^2R_\pm\|_{L^\infty(\mathbb R)}
>      \le C_\beta h^{2-\beta}.
>    $$
>    Consequently $R_\pm\in B^\sigma_{p,q}(\mathbb R)$ for every
>    $\sigma<\kappa_p$ and every $q$.

*Proof.*  By (3.1), $r_\beta$ is Lipschitz on $(0,\frac14)$ with
$r_\beta(0+)=0$; hence $R_\pm$ is Lipschitz and compactly supported
on $\mathbb R$.  This gives item 1:
$\|\Delta_h R_\pm\|_{L^p}\le h\,\|R_\pm'\|_{L^p}\le C h$.

For item 2, write by (3.5)
$$
r_\beta(t)=-B_\beta t+\rho(t),\qquad
|\rho(t)|\le C t^{2-\beta},\qquad
|\rho''(t)|\le C t^{-\beta}\quad(0<t\le\tfrac14).
\tag{4.5}
$$
The linear term $-B_\beta\chi(t)t$ is $C_c^\infty$ and is harmless.
For the localized $\rho$, split $t>0$ according to $t\le 3h$ and
$t>3h$.  Since $\rho(0+)=0$, on $0<t\le3h$ and $h$ small,
$$
|\Delta_h^2(\chi\rho)(t)|\le C h^{2-\beta}
\tag{4.6}
$$
by the bound $|\rho(s)|\le C s^{2-\beta}$ (cutoff contributions are
smooth and $O(h^2)$).  For $t>3h$, Taylor's formula and
$|\rho''|\le Ct^{-\beta}$ give
$$
|\Delta_h^2(\chi\rho)(t)|\le C h^2 t^{-\beta}
+C h^2\,\mathbf 1_{\operatorname{supp}\chi'}\ .
\tag{4.7}
$$
Integrating (4.6)–(4.7):
* from $t\in(0,3h)$ one gets
  $\bigl(h^{p(2-\beta)}\cdot 3h\bigr)^{1/p}
   =C h^{2-\beta+1/p}\le C h^{\kappa_p}$ because
  $\kappa_p\le 2-\beta+\frac1p$;
* from $t\in(3h,\varepsilon)$ one gets
  $$
  h^2\left(\int_{3h}^{\varepsilon}t^{-\beta p}\,dt\right)^{1/p}
  \le
  \begin{cases}
   C h^{2}, & p\beta<1,\\
   C h^{2}(1+\log(1/h))^{1/p},& p\beta=1,\\
   C h^{2+1/p-\beta},& p\beta>1,
  \end{cases}
  $$
  which equals $C h^{\kappa_p}(1+\log(1/h))^{1/p}$: indeed for
  $p\beta<1$ we have $2-\beta+\frac1p>2$ so $\kappa_p=2$; for
  $p\beta>1$ we have $2-\beta+\frac1p<2$ so
  $\kappa_p=2-\beta+\frac1p$; and for $p\beta=1$ both sides are $2$;
* the cutoff term and the region $t\ge\varepsilon$ contribute $O(h^2)$,
  and $h^2\le h^{\kappa_p}$ since $\kappa_p\le2$.
This proves (4.4) for $1\le p<\infty$.  For $p=\infty$ the same
splitting with $|\Delta_h^2\rho(t)|\le Ch^{2-\beta}$ on $t\le3h$ and
$\le Ch^2t^{-\beta}\le Ch^{2-\beta}$ on $t>3h$ gives
$\|\Delta_h^2R_\pm\|_\infty\le Ch^{2-\beta}$.  Item 2 now follows:
for $\sigma<\kappa_p$ the function
$h\mapsto h^{-\sigma}\|\Delta_h^2R_\pm\|_p$ is of order
$h^{\kappa_p-\sigma}(1+\log(1/h))^{1/p}$, whose $L^q(dh/h)$ norm on
$(0,1)$ is finite for every $q\le\infty$. $\square$

### 4.2 Membership for $\sigma<\sigma_*$

Write
$$
\sigma_*:=\alpha+\frac1p=1-\beta+\frac1p .
\tag{4.8}
$$

**Case $0<\sigma<1$.**

* If $p\beta>1$, then $\sigma_*<1$.  If $\sigma<\sigma_*$, Lemma 2.1(1)
  gives $\|\Delta_h g_\pm\|_p\le C h^{\sigma_*}$, and
  $\|\Delta_h R_\pm\|_p\le C h$, $\|\Delta_h S\|_p\le Ch$.  Since
  $\sigma<\sigma_*<1$, both $h^{\sigma_*}$ and $h$ are $O(h^\sigma)$
  ((h^{\sigma_*-\sigma}) and $h^{1-\sigma}$ integrable at $h=0$).
  Hence $U_\beta\in B^\sigma_{p,q}$ for every $q$.
* If $p\beta\le1$, then $\sigma_*\ge1$ and every $\sigma<1$ satisfies
  $\sigma<\sigma_*$.  By Lemma 2.1(2)–(3) and item 1 of Lemma 4.1,
  $\|\Delta_h U_\beta\|_p\le C h(1+\log(1/h))^{1/p}$
  (with the log absent if $p\beta<1$), which is $O(h^{\sigma'})$
  for every $\sigma'<1$; hence $U_\beta\in B^\sigma_{p,q}$ for
  every $q$ and every $\sigma<1$.

**Case $1\le\sigma<\sigma_*$ (hence $p\beta<1$).**  Here
$p\beta<1$, $\kappa_p=2$, and Lemma 2.1(4) gives
$\|\Delta_h^2g_\pm\|_p\le C h^{\sigma_*}$, while (4.4) gives
$\|\Delta_h^2R_\pm\|_p\le C h^{2}(1+\log)^{1/p}$, and
$\|\Delta_h^2S\|_p\le C h^2$.  Since $\sigma<\sigma_*<2$, the
exponent $2$ exceeds $\sigma$ and $h^{2}(1+\log)^{1/p}=O(h^\sigma)$;
furthermore $\int_0 (h^{\sigma_*-\sigma})^q\,dh/h$ converges for every
$q$ (and the supremum is finite for $q=\infty$).  Hence
$U_\beta\in B^\sigma_{p,q}$ for every $q$.

This proves assertion 1 and also the inclusion part of assertion 2 at
$\sigma=\sigma_*$, $q=\infty$: the same bounds with $\sigma=\sigma_*$
give $\sup_{h>0}h^{-\sigma_*}\omega_2(U_\beta,h)_p<\infty$ when
$\sigma_*\ge1$ (for $p\beta<1$ use $2>\sigma_*$, and for $p\beta=1$
use $\kappa_p=2>1=\sigma_*$), and
$\sup_{h>0}h^{-\sigma_*}\omega_1(U_\beta,h)_p<\infty$ when
$\sigma_*<1$ (there $p\beta>1$, and $h=O(h^{\sigma_*})$ as
$\sigma_*<1$); when $\sigma_*=1$ (i.e. $p\beta=1$), the estimate
$\|\Delta_h^2U_\beta\|_p\le C h$ from Lemma 2.1(4) and (4.4) gives
$U_\beta\in B^1_{p,\infty}$.

### 4.3 Nonmembership at and above $\sigma_*$

We use the lower bounds of Lemma 2.1 localized where $\chi=1$, and
observe that the remainder terms are strictly smaller.

**Case $p\beta>1$ (so $\sigma_*<1$).**  On a fixed one-sided
neighborhood of $x=1$ where $\chi(1-x)=1$, the summands
$g_- ,R_\pm,S$ have bounded first differences of order $O(h)$ in
$L^p$ (the first because it is smooth there, the remains by (3.1) or
smoothness), while by (2.4)
$\|\Delta_hg_+\|_{L^p}\ge c h^{\sigma_*}$ on that region.  Since
$\sigma_*<1$, $h^{\sigma_*}\gg h$, so
$$
\|\Delta_hU_\beta\|_{L^p}\ge c_1 h^{\sigma_*}
\qquad(0<h<h_0).
\tag{4.9}
$$
If $\sigma>\sigma_*$ and $\sigma<1$, then
$h^{-\sigma}\|\Delta_hU_\beta\|_p\ge c_1h^{\sigma_*-\sigma}\to\infty$;
hence $U_\beta\notin B^\sigma_{p,q}$ for every $q$.  If
$\sigma\ge1>\sigma_*$, choose $\sigma_0\in(\sigma_*,1)$; then
$U_\beta\notin B^{\sigma_0}_{p,q}$, and (0.3) forces
$U_\beta\notin B^\sigma_{p,q}$.  At $\sigma=\sigma_*$, (4.9) gives
$\int_0^{h_0}(h^{-\sigma_*}\|\Delta_hU_\beta\|_p)^q\,dh/h\ge
\int_0^{h_0}c_1^q\,dh/h=\infty$ for $q<\infty$, so
$U_\beta\notin B^{\sigma_*}_{p,q}$ for $q<\infty$.

**Case $p\beta\le1$ (so $\sigma_*\ge1$).**  Here $p$ is finite
(for $p=\infty$, $p\beta=\infty>1$ always since $\beta>0$; the case
$p=\infty$ is entirely handled above with $\sigma_*=\alpha$).  For
$1\le\sigma<2$ and $h$ small, restrict to $x$ in a small neighborhood
of $1$ where all the shifts stay in the region $\chi=1$.  There
$g_-$ and $S$ are smooth, so their second differences are $O(h^2)$,
and the remainder terms $R_\pm$ satisfy the $o(h^{\sigma_*})$ estimate
from (4.4) because $\kappa_p>\sigma_*$.  By the lower bound (2.7) for
$g_+$,
$$
\|\Delta_h^2U_\beta\|_{L^p}\ge c h^{\sigma_*}
\qquad(0<h<h_0)
\tag{4.10}
$$
for small $h$.  If
$\sigma_*<\sigma<2$, then
$h^{-\sigma}\|\Delta_h^2U_\beta\|_p\ge c h^{\sigma_*-\sigma}\to\infty$,
so $U_\beta\notin B^\sigma_{p,q}$ for every $q$.  At
$\sigma=\sigma_*$, (4.10) gives divergence of
$\int_0^{h_0}(h^{-\sigma_*}\|\Delta_h^2U_\beta\|_p)^q\,dh/h$ for
every $q<\infty$; hence
$U_\beta\notin B^{\sigma_*}_{p,q}$ for $q<\infty$.  If $\sigma\ge2$,
choose $\sigma_0\in(\sigma_*,2)$ and use (0.3) as before.

This completes the proof of all three assertions of Theorem 1.1.
$\square$

---

## 5. Consistency, special cases, and limitations

1. **Sobolev slice.**  $p=q=2$ gives
   $\sigma_*=\frac32-\beta$, exactly (m8-T3), and the endpoint
   $B^{3/2-\beta}_{2,\infty}\ni U_\beta\notin H^{3/2-\beta}$.
   For $\beta=\frac12$, $\sigma_*=1$:
   $U_{1/2}\in B^1_{2,\infty}$ although $U_{1/2}\notin H^1$.
2. **Hölder endpoint.**  $p=q=\infty$ gives the sharp Hölder exponent
   $\sigma_*=1-\beta$; $U_\beta$ behaves at each endpoint like
   $A(\beta)|1\mp x|^{1-\beta}$ with $A(\beta)\ne0$, and the
   cutoff remainder is smoother.
3. **$p$-dependence.**  For fixed $\beta$, the threshold
   $1-\beta+\frac1p$ decreases from $2-\beta$ at $p=1$ to
   $1-\beta$ at $p=\infty$.  For $p<1/\beta$ the threshold exceeds
   $1$ and second differences are needed; for $p>1/\beta$ it is
   below $1$ and first differences suffice; $p=1/\beta$ is the
   borderline $\sigma_*=1$.
4. **What is used and what is new.**  We import (m8-T1), (m8-T2),
   symmetry, smoothness and the Green kernel; the second-order
   derivative expansion (Lemma 3.1), the power-cusp Besov lemma
   (Lemma 2.1), the remainder estimates (Lemma 4.1) and Theorem 1.1
   are new.  The refined derivative expansion (3.3)–(3.4) sharpens the
   $O_\beta(1)$ remainder of (m8-T2) and supplies the positive
   regularity of the remainder that is needed beyond the $L^2$
   endpoint argument.
5. **Not claimed.**  No characterization of
   $A_S^{-1}(H^{-1/2}(-1,1))$ as a function space, no general
   $f\in H^{-1/2}$ with oscillating/multiple boundary singularities,
   no higher-dimensional analogue, no full second-order
   boundary expansion of $u_\beta$ itself beyond the derivative
   coefficient $C_\beta$ (the constant $B_\beta$ is asserted to exist
   only; an explicit convergent series could be extracted from
   (3.17)–(3.19) but is not needed), and no literature-priority claim.
6. **Deterministic corroboration.**  `verify.py` checks with fixed
   mpmath precision (no randomness): the algebraic identities
   $A(\beta)(1-\beta)=c_\beta$ and the value of $C_\beta$; the exact
   scaling of the first and second differences of the model cusp for
   $p\in\{1,2,4,\infty\}$, including finiteness of the profile
   integrals and the explicit tail decay; the critical diagonal and the
   $q=\infty$/finite-$q$ endpoint behaviour; the refined derivative
   expansion (3.3) on a grid of $\beta$ and $\delta$ (convergence
   rate of successive differences); and the threshold identities
   $\sigma_*(2)=3/2-\beta$.  Its output ends with
   `ALL CHECKS PASSED`.
