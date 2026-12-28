# The exact spectral Green kernel at critical order and the pointwise ordering $u_S\le u_I$ on $(-1,1)$

**Member `m5`, swarm `smy4zvbn2`, target N1.**
Files: `report.md` (this file), `verify.py`, `verify_output.txt`, `sources.md`.

---

## 0. Results in one box

Let $\Omega=(-1,1)$. $A_I$ is the integral (restricted) fractional Laplacian of
order $s=\frac12$, $A_S=(-\Delta_D)^{1/2}$ the spectral Dirichlet fractional
Laplacian, and $u_I=A_I^{-1}\mathbf 1$, $u_S=A_S^{-1}\mathbf 1$
(all conventions in §1; every imported classical fact is listed in `sources.md`).

| | new statement | status |
|---|---|---|
| **Thm A** | $G_S(x,y)=\dfrac1\pi\log\dfrac{\cos\frac{\pi(x+y)}4}{\sin\frac{\pi|x-y|}4}$ is the exact integral kernel of $A_S^{-1}$ | proved |
| **Thm B** | $u_S(x)=\dfrac4{\pi^2}\Big[\mathrm{Cl}_2\dfrac{\pi(1-x)}2+\mathrm{Cl}_2\dfrac{\pi(1+x)}2\Big]=\dfrac4{\pi^2}\int_0^{\frac{\pi(1-x)}{2}}\!\log\cot\dfrac t2\,dt$, and $u_S'(x)=\dfrac2\pi\log\cot\dfrac{\pi(x+1)}4$ | proved |
| **Lemma C** | $\cos\dfrac{\pi x}2\ge(1-x^2)^{3/2}$ on $[0,1]$, equality only at $0,1$ | proved |
| **Thm D** | $u_S(x)<u_I(x)=\sqrt{1-x^2}$ for every $|x|<1$; $h:=u_I-u_S$ is even, strictly decreasing on $[0,1]$, $h(0)=1-\frac{8G}{\pi^2}$ | proved |
| **Thm E** | $G_S(x,y)<G_I(x,y)$ for all $x,y\in(-1,1)$, $x\ne y$; hence $u_S<u_I$ pointwise for **every** $f\ge0$, $f\not\equiv0$ | proved |
| **Lemma F** | $A_I\big[x\sqrt{1-x^2}\,\big]=2x$ on $\Omega$ | proved |

Theorems A and D settle the two explicit open points 1 and 4 of the archived
Part I (`.ultramath/smy3j7b6h/m8/report.md`, §6). Everything is verified
deterministically by `verify.py` (mpmath, `mp.dps = 40`, 201 checks, ends with
`ALL CHECKS PASSED`).

---

## 1. Setting, notation, imported facts

$\Omega=(-1,1)$; functions on $\Omega$ are identified with their zero extension
to $\mathbb R$.

$$
A_Iu(x)=\frac1\pi\,\mathrm{p.v.}\int_{\mathbb R}\frac{u(x)-u(y)}{(x-y)^2}\,dy
\quad (x\in\Omega),\qquad u\equiv0 \text{ on } \mathbb R\setminus\Omega,
$$
is the integral (restricted) fractional Laplacian at $s=\frac12$, and
$$
A_S=(-\Delta_D)^{1/2},\qquad
\varphi_n(x)=\sin\frac{n\pi(x+1)}2,\qquad
A_S\varphi_n=\frac{n\pi}2\,\varphi_n\quad(n\ge1),
$$
is the spectral one. $\{\varphi_n\}$ is an orthonormal basis of $L^2(\Omega)$
(imported fact **F1**).

**Imported facts** (full statements and sources in `sources.md`):
**F1** Dirichlet eigenbasis; **F2** $\sum_{n\ge1}\cos(n\theta)/n=-\log(2\sin(\theta/2))$
for $0<\theta<2\pi$; **F3** Clausen/dilogarithm identities, in particular
$\frac{d}{d\theta}\mathrm{Cl}_2(\theta)=-\log|2\sin(\theta/2)|$ and
$F(\phi):=\int_0^\phi\log\sin u\,du=-\phi\log2-\frac12\mathrm{Cl}_2(2\phi)$,
$F(\pi-\phi)=-\pi\log2-F(\phi)$; **F4** $A_Iu=\mathrm{Im}\,F'(x)$ when
$u=\mathrm{Re}\,F$ on $\mathbb R$, $F$ holomorphic in the upper half-plane and
$F=O(1)$ (used for Lemma F only); **F5** Riesz's Green function $G_I$ of the
interval for the half-Laplacian; **F6** the archived results of Part I;
**F7** elementary calculus; **F8** $G$ (Catalan), $\zeta(3)$.

From **F6** (archived, not re-proved):
$$
u_I(x)=\sqrt{1-x^2},\qquad
u_S(x)=\frac8{\pi^2}\sum_{m\ge0}\frac{\sin\frac{(2m+1)\pi(x+1)}2}{(2m+1)^2},
\tag{1.1}
$$
$\langle u_S,\varphi_n\rangle=\dfrac8{\pi^2n^2}$ for odd $n$ and $0$ for even $n$, and
$$
u_S(0)=\frac{8G}{\pi^2},\qquad \int_\Omega u_S=\frac{28\zeta(3)}{\pi^3},\qquad
\|u_S\|_{L^2}^2=\frac23 .
\tag{1.2}
$$

---

## 2. Theorem A — the exact spectral Green kernel at $s=\frac12$

> **Theorem A.** For $x,y\in(-1,1)$, $x\ne y$, define
> $$
> \boxed{\;G_S(x,y):=\frac1\pi\log\frac{\cos\frac{\pi(x+y)}4}{\sin\frac{\pi|x-y|}4}\;}
> \tag{A.1}
> $$
> Then:
> 1. *(Eigenfunction expansion.)* For $x\ne y$,
>    $$G_S(x,y)=\sum_{n=1}^\infty\frac{\varphi_n(x)\varphi_n(y)}{n\pi/2},
>    \tag{A.2}$$
>    the series converging (not absolutely). Consequently $G_S$ is the integral
>    kernel of $A_S^{-1}$: for every $f\in L^2(\Omega)$,
>    $$\big(A_S^{-1}f\big)(x)=\int_{-1}^1G_S(x,y)f(y)\,dy\qquad\text{for all }x\in\Omega .
>    \tag{A.3}$$
> 2. *(Positivity.)* $G_S(x,y)=G_S(y,x)>0$ for all $x,y\in(-1,1)$, and
>    $G_S(x,y)=0$ if $\max(|x|,|y|)=1$.
> 3. *(Boundary vanishing.)* For each $y\in(-1,1)$, $G_S(x,y)\to0$ as $x\to\pm1$.
> 4. *(Logarithmic singularity.)* As $x\to y$ with $x,y\in(-1,1)$,
>    $$G_S(x,y)=-\frac1\pi\log\frac{\pi|x-y|}4+\frac1\pi\log\cos\frac{\pi(x+y)}4+O\big(|x-y|^2\big),
>    \tag{A.4}$$
>    so in particular $G_S(x,\cdot)\in L^1(\Omega)\cap L^2(\Omega)$ for every $x\in\Omega$.

### Proof

**(A.2).** Put $a=\frac{\pi(x+1)}2$, $b=\frac{\pi(y+1)}2$; both lie in $(0,\pi)$ and
$|a-b|=\frac{\pi|x-y|}2\in(0,\pi)$. By **F1**, the right-hand side of (A.2) is
$$
\sum_{n\ge1}\frac{2}{n\pi}\,\sin(na)\sin(nb)
=\frac1\pi\sum_{n\ge1}\frac{\cos n(a-b)-\cos n(a+b)}{n} .
$$
Since $a+b\in(0,2\pi)$ and $|a-b|\in(0,\pi)\subset(0,2\pi)$, **F2** applies to
both cosines and gives
$$
\sum_{n\ge1}\frac{\sin(na)\sin(nb)}{n}
=\frac12\log\frac{\sin\frac{a+b}2}{\sin\frac{|a-b|}2},
\qquad\text{i.e.}\qquad
\sum_{n\ge1}\frac{2}{n\pi}\sin(na)\sin(nb)
=\frac1\pi\log\frac{\sin\frac{a+b}2}{\sin\frac{|a-b|}2}.
\tag{2.1}
$$
Now $\frac{a+b}2=\frac{\pi(x+y+2)}4=\frac\pi2+\frac{\pi(x+y)}4$, so
$\sin\frac{a+b}2=\cos\frac{\pi(x+y)}4>0$ (because $\frac{\pi(x+y)}4\in(-\frac\pi2,\frac\pi2)$),
and $\frac{|a-b|}2=\frac{\pi|x-y|}4\in(0,\frac\pi2)$ so $\sin\frac{|a-b|}2=\sin\frac{\pi|x-y|}4>0$.
This is (A.1), and proves (A.2).

**(A.3).** Let $c_n=\langle f,\varphi_n\rangle$. Since
$\sum_n|c_n|/(n\pi/2)\le\|f\|_{L^2}\big(\sum_n(2/(n\pi))^2\big)^{1/2}<\infty$,
the series $\sum_n\frac{c_n}{n\pi/2}\varphi_n(x)$ converges absolutely for every
$x\in\Omega$ and represents the $L^2$-function $A_S^{-1}f$, whose Fourier
coefficients are $c_n/(n\pi/2)$. On the other hand, by (A.4) the map
$y\mapsto G_S(x,y)$ belongs to $L^2(\Omega)$ and its sine coefficients are
$\int_{-1}^1G_S(x,y)\varphi_n(y)\,dy=\varphi_n(x)/(n\pi/2)$ (because
$G_S(x,\cdot)=\sum_m\frac{\varphi_m(x)}{m\pi/2}\varphi_m$ in $L^2(\Omega)$, the
coefficients $\varphi_m(x)/(m\pi/2)$ being square-summable). By Parseval,
$$
\int_{-1}^1G_S(x,y)f(y)\,dy=\sum_n\frac{\varphi_n(x)}{n\pi/2}\,c_n
=\big(A_S^{-1}f\big)(x)\qquad(x\in\Omega). \ \square
$$

**(2) Positivity.** For $x,y\in(-1,1)$ we have $\big|\frac{\pi(x+y)}4\big|<\frac\pi2$,
so $\cos\frac{\pi(x+y)}4=\cos\frac{\pi|x+y|}4$ is positive. Using
$\sin\frac{\pi|x-y|}4=\cos\big(\frac\pi2-\frac{\pi|x-y|}4\big)$ and the strict
decrease of $\cos$ on $[0,\pi]$,
$$
\cos\frac{\pi(x+y)}4\ge\sin\frac{\pi|x-y|}4
\iff \frac{\pi|x+y|}4\le\frac\pi2-\frac{\pi|x-y|}4
\iff |x+y|+|x-y|\le2 .
$$
But $|x+y|+|x-y|=2\max(|x|,|y|)$ (**F7**), which is $<2$ for $x,y\in(-1,1)$ and
$=2$ exactly when $\max(|x|,|y|)=1$. Hence $G_S(x,y)>0$ on the open square and
$G_S(x,y)=0$ iff $\max(|x|,|y|)=1$. Symmetry is obvious from (A.1).

**(3) Boundary vanishing.** If $|x|=1$ then $\cos\frac{\pi(x+y)}4=\cos(\pm\frac{\pi(1+y)}4)$
and $\sin\frac{\pi|x-y|}4=\sin\frac{\pi(1\mp y)}4=\cos\frac{\pi(1\pm y)}4$ (one
checks both signs), so the quotient in (A.1) is $1$ and $G_S(x,y)=0$.

**(4)** From (A.1), $\log\frac{\cos}{\sin}=-\log\frac{\pi|x-y|}4+\log\cos+O(|x-y|^2)$
by $\sin t=t(1+O(t^2))$. $\blacksquare$

> **Remark (why $s=\frac12$ is special).** At $s=\frac12$ the eigenvalue is
> $n\pi/2$, i.e. the series (A.2) is a plain harmonic-cosine series, so **F2**
> sums it in closed form with elementary functions. For general $s\in(0,1)$ the
> weights $(n\pi/2)^{-2s}$ do not sum elementarily (in the $x$-variable they
> produce associated Legendre/Meijer-$G$ functions, which at $s=\frac12$
> degenerate to the logarithm of **F5**). No elliptic integrals occur at $s=\frac12$.

---

## 3. Theorem B — the spectral torsion function in closed form

> **Theorem B.** For $x\in(-1,1)$,
> $$
> u_S(x)=\int_{-1}^1G_S(x,y)\,dy
> =\frac4{\pi^2}\Big[\mathrm{Cl}_2\frac{\pi(1-x)}2+\mathrm{Cl}_2\frac{\pi(1+x)}2\Big]
> =\frac4{\pi^2}\Big[\mathrm{Cl}_2\frac{\pi(x+1)}2-\mathrm{Cl}_2\frac{\pi(x+3)}2\Big],
> \tag{B.1}
> $$
> $$
> =\frac4{\pi^2}\int_0^{\frac{\pi(1-x)}2}\log\cot\frac t2\,dt,
> \qquad
> u_S'(x)=\frac2\pi\log\cot\frac{\pi(x+1)}4=:-\frac2\pi\log\tan\frac{\pi(x+1)}4 .
> \tag{B.2}
> $$
> Moreover $u_S$ is even, $u_S(0)=\frac{8G}{\pi^2}$, $u_S(\pm1)=0$, and $u_S$ is
> strictly decreasing on $[0,1)$.

### Proof

Integrate (A.1) in $y$. With $\theta=\frac{\pi(x+1)}2$ and $b=\frac{\pi(y+1)}2$
(so $dy=\frac2\pi db$, $b:0\to\pi$) we have, as in the proof of Theorem A,
$\cos\frac{\pi(x+y)}4=\sin\frac{\theta+b}2$ and
$\sin\frac{\pi|x-y|}4=\sin\frac{|\theta-b|}{2}$; hence
$$
u_S(x)=\frac2{\pi^2}\,J(\theta),\qquad
J(\theta)=\int_0^\pi\log\frac{\sin\frac{\theta+b}2}{\sin\frac{|\theta-b|}2}\,db .
$$
Substituting $u=(\theta+b)/2$ and $u=|\theta-b|/2$ on the two pieces gives
$$
J(\theta)=2F\Big(\frac{\theta+\pi}2\Big)-4F\Big(\frac\theta2\Big)-2F\Big(\frac{\pi-\theta}2\Big),
\qquad F(\phi)=\int_0^\phi\log\sin u\,du .
$$
By **F3**, $F(\pi-\phi)=-\pi\log2-F(\phi)$; with $\phi=\frac{\theta+\pi}2$ we have
$\pi-\phi=\frac{\pi-\theta}2$, so
$J(\theta)=4F\big(\frac{\theta+\pi}2\big)-4F\big(\frac\theta2\big)+2\pi\log2$.
Using **F3** again, $F(\phi)=-\phi\log2-\frac12\mathrm{Cl}_2(2\phi)$, the
$\log2$ terms cancel and
$$
u_S(x)=\frac{2}{\pi^2}\Big\{-2\big[\mathrm{Cl}_2(\theta+\pi)-\mathrm{Cl}_2(\theta)\big]\Big\}
=\frac4{\pi^2}\big[\mathrm{Cl}_2(\theta)-\mathrm{Cl}_2(\theta+\pi)\big].
\tag{3.1}
$$
Since $\mathrm{Cl}_2(2\pi-\varphi)=-\mathrm{Cl}_2(\varphi)$ and
$\theta+\pi=2\pi-(\pi-\theta)$, this equals
$\frac4{\pi^2}[\mathrm{Cl}_2(\theta)+\mathrm{Cl}_2(\pi-\theta)]
=\frac4{\pi^2}[\mathrm{Cl}_2\frac{\pi(x+1)}2+\mathrm{Cl}_2\frac{\pi(1-x)}2]$,
which is the symmetric form in (B.1); the second form in (B.1) is (3.1)
verbatim. Since $\frac{d}{dt}\big[\mathrm{Cl}_2(\pi-t)+\mathrm{Cl}_2(t)\big]
=\log\cot\frac t2$ (**F3**), (B.1) also gives
$\frac4{\pi^2}\int_0^{\pi(1-x)/2}\log\cot\frac t2\,dt$ (both sides vanish at
$x=1$ and have the same derivative, computed next). Directly from (3.1),
$$
u_S'(x)=\frac4{\pi^2}\Big[-\log\Big|2\sin\frac\theta2\Big|+\log\Big|2\sin\frac{\pi-\theta}2\Big|\Big]\frac{\pi}2
=\frac2\pi\log\frac{\cos\frac\theta2}{\sin\frac\theta2}
=\frac2\pi\log\cot\frac\theta2,
$$
and $\frac\theta2=\frac{\pi(x+1)}4$. Evenness follows from
$\mathrm{Cl}_2(\pi-\varphi)=-\mathrm{Cl}_2(\pi+\varphi)$ applied to
$u_S(-x)=u_S(x)$, or directly from (A.1). $u_S(\pm1)=0$ from
$\mathrm{Cl}_2(0)=\mathrm{Cl}_2(\pi)=0$; $u_S(0)=\frac4{\pi^2}\cdot2\,\mathrm{Cl}_2(\frac\pi2)=\frac{8G}{\pi^2}$.
Finally, for $x\in(0,1)$ we have $\frac{\pi(x+1)}4\in(\frac\pi4,\frac\pi2)$, so
$0<\cot\frac{\pi(x+1)}4<1$ and $u_S'(x)<0$. $\blacksquare$

> **Remark.** (B.2) is the global form of the archived boundary-layer series
> (m8, (2.20)–(2.21)); the closed form (B.1) and the global derivative identity
> are new. The numerics re-derive the archived invariants (1.2) from (B.1)
> (checks C8) and the archived sine coefficients (check C9).

---

## 4. Lemma C — the elementary inequality

> **Lemma C.** For $x\in[0,1]$,
> $$\cos\frac{\pi x}2\ge(1-x^2)^{3/2},$$
> with equality if and only if $x\in\{0,1\}$.

### Proof

Let $g(x)=\cos\frac{\pi x}2-(1-x^2)^{3/2}$ on $[0,1]$; $g(0)=g(1)=0$ and
$$
g'(x)=3x\sqrt{1-x^2}-\frac\pi2\sin\frac{\pi x}2
=\sin\frac{\pi x}2\,\big(r(x)-\tfrac\pi2\big),
\qquad
r(x):=\frac{3x\sqrt{1-x^2}}{\sin\frac{\pi x}2}>0 .
$$
**Step 1: $r$ is strictly decreasing on $(0,1)$.** For $x\in(0,1)$,
$$
(\log r)'(x)=\frac1x-\frac{x}{1-x^2}-\frac\pi2\cot\frac{\pi x}2
=\frac{1-2x^2}{x(1-x^2)}-\frac\pi2\cot\frac{\pi x}2=:A(x).
$$
If $x\in[1/\sqrt2,1)$ then $1-2x^2\le0$ while $\cot\frac{\pi x}2>0$, so $A(x)<0$.
If $x\in(0,1/\sqrt2)$ then $1-2x^2>0$ and $\sin\frac{\pi x}2,\cos\frac{\pi x}2>0$, so
$$
A(x)<0\iff \frac\pi2\frac{\cos\frac{\pi x}2}{\sin\frac{\pi x}2}>
\frac{1-2x^2}{x(1-x^2)}
\iff B(x)>0,\qquad
B(x):=\frac\pi2 x(1-x^2)\cos\frac{\pi x}2-(1-2x^2)\sin\frac{\pi x}2 .
$$
Now $B(0)=0$ and
$$
B'(x)=\frac\pi2(1-3x^2)\cos\frac{\pi x}2-\frac{\pi^2}4x(1-x^2)\sin\frac{\pi x}2
+4x\sin\frac{\pi x}2-\frac\pi2(1-2x^2)\cos\frac{\pi x}2
$$
$$
=x\cos\frac{\pi x}2\left\{\Big[4-\frac{\pi^2}4(1-x^2)\Big]\tan\frac{\pi x}2-\frac{\pi x}2\right\}.
\tag{4.1}
$$
By **F7**, $\tan y>y$ for $y\in(0,\frac\pi2)$, hence
$\big[4-\frac{\pi^2}4(1-x^2)\big]\tan\frac{\pi x}2\ge\big(4-\frac{\pi^2}4\big)\frac{\pi x}2>\frac{\pi x}2$
because $4-\frac{\pi^2}4>1$. Therefore $B'>0$ on $(0,1/\sqrt2)$ and
$B(x)>B(0)=0$, so $A(x)<0$. This proves Step 1.

**Step 2: sign of $g$.** By Step 1, $r$ is strictly decreasing on $(0,1)$ with
$\lim_{x\to0^+}r(x)=\dfrac{3}{\pi/2}=\dfrac6\pi>\dfrac\pi2$ and
$\lim_{x\to1^-}r(x)=0$. Hence there is a unique $x_*\in(0,1)$ with
$r(x_*)=\frac\pi2$, and $g'>0$ on $(0,x_*)$, $g'<0$ on $(x_*,1)$. Since
$g(0)=g(1)=0$, $g$ increases on $[0,x_*]$ and decreases on $[x_*,1]$, whence
$g>0$ on $(0,1)$. $\blacksquare$

---

## 5. Theorem D — the pointwise ordering $u_S<u_I$

> **Theorem D (target N1).** For the constant forcing $f\equiv1$, at the critical
> order $s=\frac12$ on $(-1,1)$,
> $$
> u_S(x)<u_I(x)=\sqrt{1-x^2}\qquad\text{for every }x\in(-1,1),\qquad
> u_S(\pm1)=u_I(\pm1)=0 .
> \tag{5.1}
> $$
> Moreover $h:=u_I-u_S$ is even, strictly decreasing on $[0,1]$,
> $h(0)=1-\dfrac{8G}{\pi^2}=0.257546254578\ldots$, and near the endpoints
> $$
> h(1-\delta)=\sqrt{2\delta}\left[1-\frac{\sqrt2}\pi\sqrt\delta\Big(\log\frac4{\pi\delta}+1\Big)-\frac\delta4+O(\delta^2)\right],
> \qquad \delta\downarrow0 .
> \tag{5.2}
> $$

### Proof

By Theorem B, $u_S$ is even and $C^\infty$ on $\Omega$, with
$u_S'(x)=\frac2\pi\log\cot\frac{\pi(x+1)}4$. Put
$$
\varphi(x):=\frac\pi2\frac{x}{\sqrt{1-x^2}}-\log\tan\frac{\pi(x+1)}4,\qquad x\in[0,1).
$$
For $x\in(0,1)$,
$$
h'(x)=-\frac{x}{\sqrt{1-x^2}}-u_S'(x)
=-\frac{x}{\sqrt{1-x^2}}-\frac2\pi\log\cot\frac{\pi(x+1)}4
=-\frac2\pi\,\varphi(x),
\tag{5.3}
$$
and $\varphi$ is $C^\infty$ on $[0,1)$ with $\varphi(0)=0$ and
$$
\varphi'(x)=\frac\pi2\frac1{(1-x^2)^{3/2}}-\frac{\frac\pi4\sec^2\frac{\pi(x+1)}4}{\tan\frac{\pi(x+1)}4}
=\frac\pi2\left[\frac1{(1-x^2)^{3/2}}-\frac1{\cos\frac{\pi x}2}\right],
\tag{5.4}
$$
using $\sin\frac{\pi(x+1)}2=\cos\frac{\pi x}2$. By Lemma C,
$\cos\frac{\pi x}2\ge(1-x^2)^{3/2}>0$ with strict inequality on $(0,1)$, so
$\varphi'>0$ on $(0,1)$ and therefore $\varphi(x)>\varphi(0)=0$ for $x\in(0,1)$.
By (5.3), $h'<0$ on $(0,1)$; so $h$ is strictly decreasing on $[0,1]$ and, since
$h(1)=u_I(1)-u_S(1)=0-0=0$ (Theorem B and (1.1)), $h(x)>h(1)=0$ for
$x\in[0,1)$. Evenness gives the same on $(-1,0]$. Finally
$h(0)=1-u_S(0)=1-\frac{8G}{\pi^2}$ by (1.2), and (5.2) is the combination of the
archived expansions $u_I(1-\delta)=\sqrt{2\delta}(1-\frac\delta4-\frac{\delta^2}{32}+\cdots)$
and $u_S(1-\delta)=\frac{2\delta}\pi\big(\log\frac4{\pi\delta}+1\big)+O(\delta^3)$
(**F6**). $\blacksquare$

> **Remark (two independent proofs).** Theorem D is also an immediate consequence
> of Theorem E below (which is strictly stronger: it gives the ordering for
> every nonnegative forcing, not only $f\equiv1$). The proof above uses only the
> archived exact solution $u_I=\sqrt{1-x^2}$ and Theorem B, i.e. it does *not*
> invoke the integral Green kernel $G_I$ at all.

---

## 6. Theorem E — strict domination of the Green kernels

Recall (**F5**) Riesz's Green function of the integral fractional Laplacian at
$s=\frac12$ on $(-1,1)$:
$$
G_I(x,y)=\frac1\pi\log\frac{1-xy+\sqrt{(1-x^2)(1-y^2)}}{|x-y|}
=\frac1\pi\log\frac{\sin\frac{\alpha+\beta}2}{\sin\frac{|\alpha-\beta|}2},
\qquad x=\cos\alpha,\ y=\cos\beta,\ \alpha,\beta\in(0,\pi).
\tag{6.1}
$$

> **Theorem E.** For all $x,y\in(-1,1)$ with $x\ne y$,
> $$
> \boxed{\;G_S(x,y)<G_I(x,y)\;}
> \tag{6.2}
> $$
> with $G_S$ from (A.1). Consequently, for every $f\in L^2(\Omega)$ with
> $f\ge0$ and $f\not\equiv0$,
> $$
> \big(A_S^{-1}f\big)(x)<\big(A_I^{-1}f\big)(x)\qquad\text{for every }x\in(-1,1).
> \tag{6.3}
> $$

### Proof

Since $G_I$ is the integral kernel of $A_I^{-1}$ (**F5**) and $G_S$ of
$A_S^{-1}$ (Theorem A), (6.3) follows from (6.2) because
$\int_{-1}^1(G_I-G_S)(x,y)f(y)\,dy>0$ whenever $f\ge0$, $f\not\equiv0$
(the integrand is continuous in $y$ on $\Omega\setminus\{x\}$, positive there,
and integrable). So it remains to prove (6.2).

**Step 1: reduction to a two-variable inequality.** Fix $x=\cos\alpha$,
$y=\cos\beta$ in $(-1,1)$ with $\alpha,\beta\in(0,\pi)$, $\alpha\ne\beta$, and set
$$
p=\frac{\alpha+\beta}2\in(0,\pi),\qquad q=\frac{\alpha-\beta}2\ne0 .
$$
Then $0<|q|<\min(p,\pi-p)$ (because $|\alpha-\beta|<\alpha+\beta$ and
$|\alpha-\beta|<2\pi-\alpha-\beta$), hence $|q|<\frac\pi2$. Using
$$
1-xy+\sqrt{(1-x^2)(1-y^2)}=1-\cos(\alpha+\beta)=2\sin^2p,\qquad
|x-y|=2\sin p\,|\sin q|,
$$
$$
x+y=\cos\alpha+\cos\beta=2\cos p\cos q ,
$$
and (6.1), (A.1),
$$
\pi\big(G_I-G_S\big)=\log\frac{2\sin^2p}{2\sin p|\sin q|}
-\log\frac{\cos\frac{\pi(x+y)}4}{\sin\frac{\pi|x-y|}4}
=\log\frac{\sin p\,\sin\!\big(\frac\pi2\sin p\,|\sin q|\big)}
{|\sin q|\,\cos\!\big(\frac\pi2\cos p\cos q\big)} .
\tag{6.4}
$$
Put
$$
\sigma=\sin p\in(0,1],\qquad c=\cos p=\pm\sqrt{1-\sigma^2},\qquad
r=|\sin q|\in(0,1) .
$$
Because $\cos q=\sqrt{1-r^2}>0$ and $\cos$ is even,
$\cos\big(\frac\pi2 c\cos q\big)=\cos\big(\frac\pi2\sqrt{1-\sigma^2}\sqrt{1-r^2}\big)$.
Moreover $|q|<\min(p,\pi-p)\le\frac\pi2$ gives
$r=\sin|q|<\sin\min(p,\pi-p)=\sin p=\sigma$. Writing $r=\sigma t$ with
$t\in(0,1)$ and $a=\sigma^2\in(0,1]$, the inequality $G_S<G_I$ becomes, by (6.4),
$$
\boxed{\ H(t):=\sin\frac{\pi at}2-t\cos B(t)>0,\qquad
B(t):=\frac\pi2\sqrt{(1-a)(1-at^2)}\ } .
\tag{6.5}
$$

**Step 2: $H(t)>0$ on $(0,1)$.**

*Case $a\in(0,1)$.* Then $B$ is continuous and strictly decreasing on $[0,1]$
with $B(0)=\frac\pi2\sqrt{1-a}\le\frac\pi2$ and
$B(1)=\frac\pi2(1-a)\in(0,\frac\pi2)$. Since $\cos$ is strictly decreasing on
$[0,\pi]$, $t\mapsto\cos B(t)$ is strictly increasing on $[0,1]$, so
$$
\cos B(t)<\cos B(1)=\cos\Big(\frac\pi2(1-a)\Big)=\sin\frac{\pi a}2 .
\tag{6.6}
$$
On the other hand $\frac{\pi at}2\in(0,\frac{\pi a}2)\subset(0,\frac\pi2)$, and
$u\mapsto\frac{\sin u}u$ is strictly decreasing on $(0,\pi)$ (**F7**), so
$$
\frac{\sin\frac{\pi at}2}{t}=\frac{\pi a}2\cdot\frac{\sin\frac{\pi at}2}{\frac{\pi at}2}
>\frac{\pi a}2\cdot\frac{\sin\frac{\pi a}2}{\frac{\pi a}2}=\sin\frac{\pi a}2 .
\tag{6.7}
$$
Combining (6.6) and (6.7),
$$
\frac{H(t)}t=\frac{\sin\frac{\pi at}2}{t}-\cos B(t)>\sin\frac{\pi a}2-\sin\frac{\pi a}2=0 .
$$

*Case $a=1$.* Then $B\equiv0$ and $H(t)/t=\frac{\sin(\pi t/2)}t-1>0$ for $t\in(0,1)$
by the same monotonicity of $u\mapsto\sin u/u$ at $u=\pi t/2<\pi/2$.

Thus $H(t)>0$ for all $t\in(0,1)$ and (6.5) gives $\pi(G_I-G_S)>0$. $\blacksquare$

**Corollary E1 (pre-factor / diagonal inequality).** For all $x,y\in[-1,1]$,
$$
4\cos\frac{\pi(x+y)}4\le\pi\Big(1-xy+\sqrt{(1-x^2)(1-y^2)}\Big).
\tag{6.8}
$$
Indeed, (6.8) is the limit $t\to0^+$ of (6.5) (equivalently of (6.2) as
$y\to x$ with $x+y$ fixed), i.e. the integrated form of Lemma C; at $(x,y)=(0,0)$
it reads $4\le2\pi$.

**Corollary E2 (no uniform gap).** $G_I-G_S>0$ on the open off-diagonal square,
but $\inf(G_I-G_S)=0$ because both kernels vanish on
$\{\max(|x|,|y|)=1\}$; the domination is strict pointwise, not uniform.

---

## 7. Lemma F and the certification of the imported $G_I$

The three theorems only need $G_I$ in Theorem E. Since $G_I$ is imported (Riesz,
**F5**), we certify it numerically in three independent ways; one of them uses a
second exact closed-form solution of the integral problem, which we record here.

> **Lemma F.** With $q(z)=\sqrt{1-z^2}$ the branch holomorphic on
> $\mathbb C\setminus\big((-\infty,-1]\cup[1,\infty)\big)$ with $q(0)=1$, the function
> $F(z)=iz^2+zq(z)$ is bounded in the upper half-plane, satisfies
> $\mathrm{Re}\,F|_{(-1,1)}=x\sqrt{1-x^2}$ and $\mathrm{Re}\,F\equiv0$ on
> $|x|>1$. Consequently
> $$
> A_I\big[x\sqrt{1-x^2}\,\big]=2x\qquad(x\in\Omega).
> \tag{7.1}
> $$

### Proof

Let $z=x+it$, $t>0$. On $(-1,1)$ we have $q=\sqrt{1-x^2}>0$ real, so
$\mathrm{Re}F(x)=x\sqrt{1-x^2}$. For $x>1$ and $t\downarrow0$,
$1-z^2=1-x^2+t^2-2ixt$ approaches the negative real axis from below, so
$q\to-i\sqrt{x^2-1}$ and $F(x+i0)=ix^2-ix\sqrt{x^2-1}$ is purely imaginary;
for $x<-1$, $1-z^2$ approaches from above, $q\to+i\sqrt{x^2-1}$ and again
$F(x+i0)$ is purely imaginary. So $\mathrm{Re}F$ has boundary values
$x\sqrt{1-x^2}$ on $(-1,1)$ and $0$ on $\{|x|>1\}$. At infinity in the upper
half-plane $q(z)=-iz+O(1/z)$, so $F(z)=iz^2+z(-iz+O(1/z))=O(1)$. By **F4**,
$A_I\,\mathrm{Re}F=\mathrm{Im}\,F'$ on $\Omega$. Now
$$
F'(z)=2iz+q+zq'=2iz+q-\frac{z^2}q=2iz+\frac{1-2z^2}{q},
$$
so on $x\in(-1,1)$ (where $q=\sqrt{1-x^2}$ is real)
$\mathrm{Im}\,F'(x)=2x$. $\blacksquare$

**Numerical certification of $G_I$** (`verify.py`, checks C10–C12, C13):
$\int_{-1}^1G_I(x,y)\,dy=\sqrt{1-x^2}$ (to $10^{-20}$), i.e. $G_I$ reproduces
the archived exact solution for $f\equiv1$; $\int_{-1}^1G_I(x,y)\,2y\,dy=x\sqrt{1-x^2}$
(to $10^{-20}$), i.e. $G_I$ reproduces the odd exact solution of Lemma F
(non-symmetric forcing $f(y)=2y$); the Riesz integral form equals the logarithmic
form; $G_I(1,y)=G_I(-1,y)=0$; and $G_I>G_S$ on the grid.

---

## 8. Sharpness, discussion, open edges

1. **The ordering is strict but not uniform.** By Theorem E, $G_I-G_S>0$ on
   $\Omega^2\setminus\{\text{diag}\}$, but both kernels vanish on
   $\{|x|=1\}\cup\{|y|=1\}$, so $\inf(G_I-G_S)=0$; correspondingly
   $\inf_\Omega(u_I-u_S)=0$ (the infimum is approached as $|x|\to1$), while
   $h$ is strictly positive on $\Omega$ and has the exact endpoint behaviour
   (5.2). Numerically, $G_I-G_S\ge0.0295$ on the grid $(0.1\mathbb Z)^2$ off the
   diagonal (check C13a), and $u_I-u_S\ge0.1333$ on
   $(0.01\mathbb Z)\cap(-1,1)$ (check C16a).
2. **The kernel domination is a genuine critical-order phenomenon.** For
   $s=\frac12$ both kernels are logarithms with the same leading singularity
   $-\frac1\pi\log|x-y|$; the difference comes from the smooth remainders
   (the pre-factors $\cos\frac{\pi(x+y)}4$ vs.\ $1-xy+\sqrt{(1-x^2)(1-y^2)}$,
   compared in (6.8)). At $s\ne\frac12$ the two Green kernels are no longer
   elementary and the analogue of (6.2) is open.
3. **A sharper ratio bound (numerically observed, NOT proved, not used).**
   Numerically $x\mapsto u_S(x)/u_I(x)$ is strictly decreasing on $[0,1)$ with
   $\sup_\Omega u_S/u_I=u_S(0)=8G/\pi^2=0.7424537454\ldots$ (checks C18a–C18b).
   We do not have a proof; the sufficient condition obtained from Theorem D
   alone fails (it would require
   $\log\tan\frac{\pi(x+1)}4\ge\frac\pi2\frac x{\sqrt{1-x^2}}$, which is the
   reverse of the true inequality proved in Theorem D).
4. **What the ordering is not.** The archived quadratic-form energy identity
   $\langle A_Iu_I,u_I\rangle=\frac\pi2=1.5708\ldots$ versus
   $\langle A_Su_S,u_S\rangle=\frac{28\zeta(3)}{\pi^3}=1.0855\ldots$
   (m8, (3.2)) only says that the two energy norms differ; it gives no pointwise
   comparison of the solutions, and "smaller operator $\Rightarrow$ smaller
   solution" is not available as a pointwise principle at $s=\frac12$ (the two
   operators have different domains and different boundary layers, archived
   Part I). Theorem E supplies the pointwise statement through the explicit
   kernels, and then integrates it.
5. **Open edges.** (i) the analogue of Theorem E for $s\in(0,1)\setminus\{\frac12\}$;
   (ii) the exact supremum of $u_S/u_I$ (item 3). The endpoint behaviour of the
   ratio is determined: combining (5.2) with
   $\sqrt{1-x^2}=\sqrt{2\delta}(1-\frac\delta4-\frac{\delta^2}{32}+\cdots)$ gives,
   for $\delta=1-x\downarrow0$,
   $$
   \frac{u_S(1-\delta)}{u_I(1-\delta)}
   =\frac{\sqrt2}{\pi}\sqrt\delta\Big(\log\frac4{\pi\delta}+1\Big)\Big(1+\frac\delta4\Big)+O(\delta^2)\longrightarrow0,
   \tag{8.1}
   $$
   which is the archived boundary-layer ratio (m8, (4.7)); check C20 verifies
   (8.1) at $\delta=10^{-1},\dots,10^{-6}$. So $u_S/u_I$ increases from $0$ at
   the endpoints to its (numerically observed) maximum $8G/\pi^2$ at $x=0$; a
   proof of the monotonicity of $u_S/u_I$ is the remaining open edge (item 3).

---

## 9. Deterministic verification

`python3 verify.py` (mpmath 1.3.0, `mp.dps = 40`, fixed loops and quadratures)
reproduces `verify_output.txt`, which contains 201 `PASS` lines and ends with
`ALL CHECKS PASSED`. Summary of the checks:

| check | what is verified |
|---|---|
| C1 | $\lvert1-e^{i\theta}\rvert=2\sin(\theta/2)$ (the identity behind **F2**) |
| C2 | (A.2): eigenfunction partial sums ($N=6000$) vs (A.1), 6 points, tol $10^{-4}$ |
| C3 | $\int_{-1}^1G_S(x,y)\varphi_n(y)dy=\varphi_n(x)/(n\pi/2)$, $n=1,2,3,5,8$, $x=0.3,-0.6$, tol $10^{-20}$ |
| C4 | $G_S>0$ on $(0.1\mathbb Z)^2$, $G_S(\pm1,y)=0$, and (A.4) |
| C5 | $\int_{-1}^1G_S(x,y)dy=u_S(x)$ (Theorem A $\Rightarrow$ B), 6 points, tol $10^{-20}$ |
| C6 | the three forms of (B.1)/(B.2) agree, 15 points, tol $10^{-25}$ |
| C7 | (B.2): $u_S'(x)=\frac2\pi\log\cot\frac{\pi(x+1)}4$ via `mp.diff`, tol $10^{-20}$ |
| C8 | archived invariants (1.2) recomputed from (B.1), tol $10^{-20}$ |
| C9 | $\langle u_S,\varphi_n\rangle=\frac8{\pi^2n^2}$ (odd $n$), $0$ (even $n$), tol $10^{-20}$ |
| C10 | $G_I$: $\int_{-1}^1G_I(x,y)dy=\sqrt{1-x^2}$ (archived $f\equiv1$), tol $10^{-20}$ |
| C11 | $G_I$: $\int_{-1}^1G_I(x,y)\,2y\,dy=x\sqrt{1-x^2}$ (Lemma F), tol $10^{-20}$ |
| C12 | Riesz integral form $=$ logarithm in (6.1), tol $10^{-25}$ |
| C13 | (6.2) on $(0.1\mathbb Z)^2$; diagonal limit $\exp(\pi(G_I-G_S))\to\frac{\pi N}{4\cos}$; (6.8) |
| C14 | (6.5): $H(t)/t>0$ on the grid $(a,t)\in(\frac1{16}\mathbb Z)^2\cap(0,1)^2$ |
| C15 | Lemma C proof chain on a $1/200$ grid: $r$ decreasing, $B>0$, $B'>0$, $g>0$, $\varphi>0$ |
| C16 | (5.1) on a $0.01$ grid; $h$ strictly decreasing on $[0,1]$; $h(0),h(1)$ |
| C17 | (5.2) at $\delta=10^{-2},\dots,10^{-8}$; archived $u_S$ boundary expansion |
| C18 | numerical observation only: $\max u_S/u_I=8G/\pi^2$ at $x=0$, decreasing ratio |
| C19 | Lemma F: $\mathrm{Im}\,F'(x)=2x$ for $F(z)=iz^2+z\sqrt{1-z^2}$ |
| C20 | (8.1): the boundary-layer ratio $u_S/u_I$ at $\delta=10^{-1},\dots,10^{-6}$ |
