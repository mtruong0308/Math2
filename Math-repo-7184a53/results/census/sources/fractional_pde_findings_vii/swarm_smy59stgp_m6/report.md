# Two-scale crossover of the Mittag–Leffler mode as $\alpha\uparrow1$

**Member:** `m6` (swarm `smy59stgp`, direction `d6`).
**Target:** Part IV, *Open points*, item 5 of `results/fractional_pde_findings.tex`: the transition as $\alpha\uparrow1$ between the algebraic tail and the exponential heat kernel of the Caputo spectral heat equation.
**Files of this directory:** `report.md` (this file, complete proof), `sources.md`, `verify.py`, `verify_output.txt`.

---

## 0. Scope and main result

Let
\[
  E_\alpha(z)=\sum_{k=0}^{\infty}\frac{z^k}{\Gamma(\alpha k+1)},\qquad 0<\alpha<1,
\]
be the one-parameter Mittag–Leffler function (archive (1.6)), and write
\[
  \varepsilon:=1-\alpha\in(0,1).
\]
The archived Part IV proves that the constant-data Caputo solution on $(0,\pi)$ has boundary derivative
\[
  \partial_xU_\alpha(t,0+)=\frac4\pi\sum_{\substack{n\ge1\\ n\ \mathrm{odd}}}
  E_\alpha(-n^2t^\alpha)
\]
(archive (3.4)) and small-time boundary layer governed by the Mittag–Leffler mode $E_\alpha(-x)$.
Its *Open points*, item 5, states that a uniform two-scale analysis of the transition between the
algebraic tail of $E_\alpha(-x)$ and the exponential heat kernel $e^{-x}$ as $\alpha\uparrow1$ is not
attempted there.

This report settles the $\alpha\uparrow1$ two-scale transition for $E_\alpha(-x)$.

**Theorem 1 (sharp Lambert-$W$ crossover).**
For $0<\varepsilon<1/e$, let $x_*(\varepsilon)>1$ be the large solution of
\[
  x_*e^{-x_*}=\varepsilon,
  \qquad\text{equivalently}\qquad
  x_*(\varepsilon)=-W_{-1}(-\varepsilon),
\]
where $W_{-1}$ is the lower real branch of the Lambert $W$ function. Then for every fixed
$\sigma\in\mathbb R$,
\[
  \lim_{\varepsilon\downarrow0}
  \frac{x_*(\varepsilon)+\sigma}{\varepsilon}\,
  E_{1-\varepsilon}\!\bigl(-(x_*(\varepsilon)+\sigma)\bigr)
  =1+e^{-\sigma}.
  \tag{0.1}
\]
More precisely, with $x=x_*(\varepsilon)+\sigma$,
\[
  \frac{x}{\varepsilon}E_{1-\varepsilon}(-x)
  =1+\frac{x\,e^{-x}}{\varepsilon}+o(1)
  =1+\frac{x}{x_*(\varepsilon)}e^{-\sigma}+o(1)
  \qquad(\varepsilon\downarrow0).
  \tag{0.2}
\]
Since $x/x_*\to1$, (0.2) implies (0.1).

The two summands in (0.1) have a definite meaning: $1$ is the normalized algebraic-tail contribution
(the region $t=O(1)$ in the Stieltjes representation below), and $e^{-\sigma}$ is the normalized
exponential heat contribution (the Cauchy-peak region $t\approx x$). At $\sigma=0$ they are equal, so
$x_*(\varepsilon)$ is the exact crossover where both mechanisms contribute equally.

As a companion we record the fixed-$x$ first-order expansion, which identifies the correction profile
away from the crossover.

**Proposition 2 (first-order profile at fixed $x$).**
For every fixed $x\ge0$,
\[
  E_{1-\varepsilon}(-x)=e^{-x}+\varepsilon F(x)+O_x(\varepsilon^2)
  \qquad(\varepsilon\downarrow0),
  \tag{0.3}
\]
where
\[
  F(x)=\sum_{k=1}^{\infty}\frac{(-x)^k\,\psi(k+1)}{\Gamma(k)}
      =-x\sum_{j=0}^{\infty}\frac{(-x)^j}{j!}\psi(j+2)
      =e^{-x}\Bigl(1+\gamma x+x\int_0^x\frac{e^s-1}{s}\,ds\Bigr)-1,
  \tag{0.4}
\]
$\psi=\Gamma'/\Gamma$ is the digamma function and $\gamma$ is Euler's constant. Moreover, as $x\to+\infty$,
\[
  F(x)=\frac1x+\frac{2}{x^2}+O(x^{-3}).
  \tag{0.5}
\]
Thus for fixed $x>0$ the algebraic correction is of order $\varepsilon F(x)\sim\varepsilon/x$, which
matches the leading large-$x$ tail coefficient $1/\Gamma(1-\alpha)\sim\varepsilon$, while for $x$ of
order $\log(1/\varepsilon)$ both terms $e^{-x}$ and $\varepsilon F(x)$ are comparable. Theorem 1
resolves exactly this comparison at the Lambert-$W$ scale.

**What is not claimed.** This report treats only the $\alpha\uparrow1$ transition of the single mode
$E_\alpha(-x)$. It does not treat $\alpha\downarrow0$, the integrated profile constants
$I_{2,\alpha}$ or $2\int_0^\infty G_\alpha(y)^p\,dy$, or the full boundary-derivative series
$\sum_{n\ \mathrm{odd}}E_\alpha(-n^2t^\alpha)$. No rate of the $o(1)$ in (0.2) is claimed, and no
literature-priority claim is made.

---

## 1. Archived and classical inputs

We use the following facts; they are quoted with exact locations in `sources.md`.

**(A1) Definition.** $E_\alpha(z)=\sum_{k\ge0}z^k/\Gamma(\alpha k+1)$ for $0<\alpha<1$; this is
`results/fractional_pde_findings.tex`, Part IV, eq. (1.6).

**(A2) Stieltjes-type representation.** For $0<\alpha<1$ and $x>0$,
\[
  E_\alpha(-x)=\frac{\sin(\pi\alpha)}{\pi\alpha}
  \int_0^\infty
  \frac{x\,e^{-t^{1/\alpha}}}{t^2+2xt\cos(\pi\alpha)+x^2}\,dt .
  \tag{1.1}
\]
This is `results/fractional_pde_findings.tex`, Part IV, Lemma 2.1(6), eq. (2.5) (line 2715); its
derivation from the Hankel contour is given there in Appendix A.2.

**(C1) Elementary facts.** $E_1(-x)=e^{-x}$; $\cos(\pi(1-\varepsilon))=-\cos(\pi\varepsilon)$,
$\sin(\pi(1-\varepsilon))=\sin(\pi\varepsilon)$; for $1/(1-\varepsilon)>1$ and $t\ge1$ one has
$t^{1/(1-\varepsilon)}\ge t$.

**(C2) Lambert $W$.** For $0<\varepsilon<1/e$ the equation $x e^{-x}=\varepsilon$ has exactly one root
$x_*>1$, namely $x_*=-W_{-1}(-\varepsilon)$. We write $L:=\log(1/\varepsilon)$. For all sufficiently
small $\varepsilon$,
\[
  L<x_*<2L.
  \tag{1.2}
\]
Indeed $f(x)=xe^{-x}$ is strictly decreasing on $(1,\infty)$, $f(L)=L\varepsilon>\varepsilon$ for $L>1$,
and $f(2L)=2L\varepsilon^2<\varepsilon$ as soon as $2L\varepsilon<1$.

**(C3) Elementary integrals and estimates.** For $0<\varepsilon<1/2$ and $c=\cos(\pi\varepsilon)$,
$s=\sin(\pi\varepsilon)$,
\[
  \int_0^\infty\frac{du}{(u-c)^2+s^2}
  =\frac1s\Bigl[\arctan\frac{u-c}{s}\Bigr]_{u=0}^{u=\infty}
  =\frac1s\Bigl(\frac\pi2+\arctan\frac cs\Bigr)
  =\frac{\pi(1-\varepsilon)}{s}.
  \tag{1.3}
\]
We used $\arctan(\cot(\pi\varepsilon))=\pi/2-\pi\varepsilon$ for $0<\pi\varepsilon<\pi/2$. Also
$\sin(\pi\varepsilon)=O(\varepsilon)$ and $1-\cos(\pi\varepsilon)=O(\varepsilon^2)$ as
$\varepsilon\downarrow0$.

---

## 2. Proof of Theorem 1

### 2.1 Reduction to a Cauchy-kernel integral

Fix $0<\alpha<1$ and $x>0$. Put $\varepsilon=1-\alpha$, so $1/\alpha=1/(1-\varepsilon)$,
$\sin(\pi\alpha)=\sin(\pi\varepsilon)$, $\cos(\pi\alpha)=-\cos(\pi\varepsilon)$. Set
\[
  c_\varepsilon:=\cos(\pi\varepsilon),\qquad
  s_\varepsilon:=\sin(\pi\varepsilon),\qquad
  A_\varepsilon:=\frac{\sin(\pi\varepsilon)}{\pi(1-\varepsilon)} .
\]
In (1.1) the denominator is
\[
  t^2+2xt\cos(\pi\alpha)+x^2=t^2-2xtc_\varepsilon+x^2=x^2 Q_\varepsilon(t,x),
  \qquad
  Q_\varepsilon(t,x):=\Bigl(\frac t x-c_\varepsilon\Bigr)^2+s_\varepsilon^2 .
\]
Hence, for all $x>0$ and $0<\varepsilon<1$,
\[
  E_{1-\varepsilon}(-x)=\frac{A_\varepsilon}{x}K_\varepsilon(x),
  \qquad
  K_\varepsilon(x):=\int_0^\infty
  \frac{e^{-t^{1/(1-\varepsilon)}}}{Q_\varepsilon(t,x)}\,dt .
  \tag{2.1}
\]
Note that
\[
  \frac{A_\varepsilon}{\varepsilon}
  =\frac{\sin(\pi\varepsilon)}{\pi\varepsilon(1-\varepsilon)}
  \longrightarrow1
  \qquad(\varepsilon\downarrow0).
  \tag{2.2}
\]

Now fix $\sigma\in\mathbb R$ and put
\[
  x:=x_*(\varepsilon)+\sigma ,
  \qquad
  R:=R_\varepsilon:=\frac{x e^{-x}}{\varepsilon}.
\]
Since $x_*/x\to1$ and $e^{-(x_*+\sigma)}=e^{-x_*}e^{-\sigma}=\varepsilon e^{-\sigma}/x_*$, we have
\[
  R_\varepsilon=\frac{x}{x_*}e^{-\sigma}\longrightarrow e^{-\sigma},
  \qquad
  x\varepsilon\le (x_*+|\sigma|)\varepsilon\longrightarrow0
  \quad(\text{by \eqref{1.2}}).
  \tag{2.3}
\]
We shall prove
\[
  K_\varepsilon(x)=1+R_\varepsilon+o(1)
  \qquad(\varepsilon\downarrow0),
  \tag{2.4}
\]
which together with (2.1)–(2.3) gives
\[
  \frac{x}{\varepsilon}E_{1-\varepsilon}(-x)
  =\frac{A_\varepsilon}{\varepsilon}K_\varepsilon(x)
  =1+R_\varepsilon+o(1)
  =1+\frac{x}{x_*(\varepsilon)}e^{-\sigma}+o(1),
\]
and hence (0.2) and, after $x/x_*\to1$, (0.1). So it remains to prove (2.4).

### 2.2 The splitting

Assume $\varepsilon>0$ is so small that $x=x_*+\sigma$ is large and the elementary inequalities used
below hold. Define
\[
  M:=\sqrt{x}>1,
  \qquad
  \eta:=(x\varepsilon)^{1/4}\in(0,1).
\]
By (2.3), $\eta\to0$ and $M\to\infty$. Also, since $x\varepsilon\to0$,
\[
  \frac{x\varepsilon}{\eta}=(x\varepsilon)^{3/4}\longrightarrow0,
  \qquad
  \eta=o(M),
  \qquad
  M=o(x).
  \tag{2.5}
\]
We split
\[
  K_\varepsilon(x)=K_A+K_B+K_C+K_D,
\]
where
\[
  \begin{aligned}
  K_A&:=\int_0^{M}\frac{e^{-t^{1/(1-\varepsilon)}}}{Q_\varepsilon(t,x)}\,dt, &
  K_B&:=\int_{M}^{x/2}\frac{e^{-t^{1/(1-\varepsilon)}}}{Q_\varepsilon(t,x)}\,dt,\\
  K_C&:=\int_{x/2}^{2x}\frac{e^{-t^{1/(1-\varepsilon)}}}{Q_\varepsilon(t,x)}\,dt, &
  K_D&:=\int_{2x}^{\infty}\frac{e^{-t^{1/(1-\varepsilon)}}}{Q_\varepsilon(t,x)}\,dt.
  \end{aligned}
  \tag{2.6}
\]
For all large $x$ one has $M<x/2$ and $\eta<1<x/2$.

### 2.3 The outer regions $K_A,K_B,K_D$

**Region $A$: $0\le t\le M$.**
Since $Q_\varepsilon(t,x)=1+t^2/x^2-2c_\varepsilon t/x$ and $c_\varepsilon\le1$,
\[
  1-Q_\varepsilon(t,x)=\frac{2c_\varepsilon t}{x}-\frac{t^2}{x^2}
  \le \frac{2}{x^{1/2}}\le\frac12
\]
for $t\le M=\sqrt x$ and $x$ large. Hence $Q_\varepsilon(t,x)\ge1/2$ on $[0,M]$. Define
\[
  f_\varepsilon(t):=\mathbf 1_{[0,M]}(t)\frac{e^{-t^{1/(1-\varepsilon)}}}{Q_\varepsilon(t,x)}.
\]
For $0\le t\le1$ one has $f_\varepsilon(t)\le2$; for $1\le t\le M$, the inequality
$t^{1/(1-\varepsilon)}\ge t$ gives
\[
  0\le f_\varepsilon(t)\le \frac{e^{-t}}{1/2}=2e^{-t}.
\]
Thus $|f_\varepsilon(t)|\le 2\mathbf 1_{[0,1]}(t)+2e^{-t}\mathbf 1_{(1,\infty)}(t)=:g(t)$, where
$g\in L^1(0,\infty)$. For every fixed $t>0$, eventually $t\le M$,
$t^{1/(1-\varepsilon)}\to t$, and $Q_\varepsilon(t,x)\to1$ as $x\to\infty$,
$\varepsilon\to0$; hence $f_\varepsilon(t)\to e^{-t}$. Dominated convergence gives
\[
  K_A\longrightarrow \int_0^\infty e^{-t}\,dt=1.
  \tag{2.7}
\]

**Region $B$: $M\le t\le x/2$.**
For $x$ large, $c_\varepsilon\ge3/4$, while $t/x\le1/2$; hence
$Q_\varepsilon(t,x)\ge(c_\varepsilon-t/x)^2\ge1/16$. Also $t\ge M>1$, so
$e^{-t^{1/(1-\varepsilon)}}\le e^{-t}$. Therefore
\[
  0\le K_B\le16\int_M^{x/2}e^{-t}\,dt\le16e^{-M}\longrightarrow0.
  \tag{2.8}
\]

**Region $D$: $t\ge2x$.**
Here $t/x\ge2$ and $c_\varepsilon\le1$, so $Q_\varepsilon(t,x)\ge(t/x-c_\varepsilon)^2\ge1$; and
$t>1$ gives $e^{-t^{1/(1-\varepsilon)}}\le e^{-t}$. Hence
\[
  0\le K_D\le\int_{2x}^{\infty}e^{-t}\,dt=e^{-2x}\longrightarrow0.
  \tag{2.9}
\]

### 2.4 The central region $K_C$

Write
\[
  C_0:=[x-\eta,x+\eta]\subset[x/2,2x],
  \qquad
  K_{C_0}:=\int_{C_0}\frac{e^{-t^{1/(1-\varepsilon)}}}{Q_\varepsilon(t,x)}\,dt,
  \qquad
  K_{C_1}:=K_C-K_{C_0}.
\]
We show that $K_{C_1}=o(R_\varepsilon)$ and that
$K_{C_0}=R_\varepsilon(1+o(1))$. Since $R_\varepsilon\to e^{-\sigma}\in(0,\infty)$ by (2.3), this
gives $K_C=R_\varepsilon+o(1)$.

#### (a) Bounds on the tails outside $C_0$

First note that, since $1-c_\varepsilon=O(\varepsilon^2)$ and $\eta/x=(x\varepsilon)^{1/4}/x$,
\[
  \frac{1-c_\varepsilon}{\eta/x}
  =O\!\left(\frac{\varepsilon^2 x}{(x\varepsilon)^{1/4}}\right)
  =O\!\left(x^{3/4}\varepsilon^{7/4}\right)\longrightarrow0 ,
  \tag{2.10}
\]
using $x\varepsilon\to0$ (indeed $x^{3/4}\varepsilon^{7/4}=(x\varepsilon)^{3/4}\varepsilon\to0$).
Thus, for large $x$, $1-c_\varepsilon\le\eta/(2x)$.

On $[x/2,x-\eta]$, write $w:=x-t\in[\eta,x/2]$. Then
\[
  c_\varepsilon-\frac tx
  =\frac{w}{x}-(1-c_\varepsilon)\ge\frac{w}{x}-\frac{\eta}{2x}\ge\frac{w}{2x},
\]
so
\[
  Q_\varepsilon(t,x)\ge\frac{w^2}{4x^2}.
\]
Taking $t>1$ and $e^{-t^{1/(1-\varepsilon)}}\le e^{-t}=e^{-x}e^{w}$,
\[
  \int_{x/2}^{x-\eta}\frac{e^{-t^{1/(1-\varepsilon)}}}{Q_\varepsilon(t,x)}\,dt
  \le 4x^2e^{-x}\int_\eta^{x/2}\frac{e^{w}}{w^2}\,dw .
  \tag{2.11}
\]
The function $w\mapsto e^w/w^2$ is increasing for $w\ge2$; splitting at $w=1$ and $w=2$ gives, for
large $x$,
\[
  \int_\eta^{x/2}\frac{e^{w}}{w^2}\,dw
  \le e\int_\eta^{1}\frac{dw}{w^2}+C\int_1^{x/2}\frac{e^{w}}{w^2}\,dw
  \le\frac{e}{\eta}+C'\frac{e^{x/2}}{x}
  \tag{2.12}
\]
with absolute constants $C,C'>0$. (For the last term, use that $w\mapsto e^w/w^2$ is increasing on
$[2,\infty)$: the integral over $[2,x/2]$ is at most $(x/2)\,e^{x/2}/(x/2)^2=2e^{x/2}/x$, and
$\int_1^2e^w/w^2\,dw$ is an absolute constant.)
Inserting (2.12) into (2.11),
\[
  \int_{x/2}^{x-\eta}\cdots\,dt
  =O\!\left(e^{-x}\frac{x^2}{\eta}\right)+O\!\left(xe^{-x/2}\right)+O\!\left(x^2e^{-x}\right).
  \tag{2.13}
\]
Divide by $R_\varepsilon=xe^{-x}/\varepsilon$:
\[
  \frac{O(e^{-x}x^2/\eta)}{R_\varepsilon}=O\!\left(\frac{x\varepsilon}{\eta}\right)\to0,
  \qquad
  \frac{O(xe^{-x/2})}{R_\varepsilon}=O(\varepsilon e^{x/2})\to0,
  \qquad
  \frac{O(x^2e^{-x})}{R_\varepsilon}=O(x\varepsilon)\to0.
  \tag{2.14}
\]
Here $\varepsilon e^{x/2}\to0$ because $x\le x_*+|\sigma|$ and
$e^{x_*/2}=\sqrt{x_*/\varepsilon}$, so
\[
  \varepsilon e^{x/2}\le e^{|\sigma|/2}\sqrt{\varepsilon x_*}\longrightarrow0
  \qquad(\varepsilon x_*\to0\text{ by \eqref{1.2}}).
\]

On $[x+\eta,2x]$, put $w=t-x\in[\eta,x]$. Since $c_\varepsilon\le1$,
\[
  \frac tx-c_\varepsilon=1+\frac wx-c_\varepsilon\ge\frac wx,
  \qquad Q_\varepsilon(t,x)\ge\frac{w^2}{x^2}.
\]
Also $t>1$, so $e^{-t^{1/(1-\varepsilon)}}\le e^{-t}=e^{-x}e^{-w}$. Hence
\[
  \int_{x+\eta}^{2x}\frac{e^{-t^{1/(1-\varepsilon)}}}{Q_\varepsilon(t,x)}\,dt
  \le x^2e^{-x}\int_\eta^{\infty}\frac{e^{-w}}{w^2}\,dw
  \le x^2e^{-x}\int_\eta^\infty\frac{dw}{w^2}
  =\frac{x^2e^{-x}}{\eta},
  \tag{2.15}
\]
whose ratio to $R_\varepsilon$ is again $O(x\varepsilon/\eta)=O((x\varepsilon)^{3/4})\to0$.
Therefore
\[
  K_{C_1}=o(R_\varepsilon).
  \tag{2.16}
\]

#### (b) The central piece

On $C_0=[x-\eta,x+\eta]$ we have $t\in[x/2,2x]$ and $|t-x|\le\eta$, so
\[
  \Bigl|\log t-\log x\Bigr|
  =\Bigl|\log\Bigl(1+\frac{t-x}{x}\Bigr)\Bigr|\le\frac{2\eta}{x}\le1
  \qquad(x\text{ large}).
\]
Let $\delta:=\varepsilon/(1-\varepsilon)\le2\varepsilon$. Since $t^{1/(1-\varepsilon)}=t\,e^{\delta\log t}$
and $0\le\delta\log t\le 2\varepsilon\log(2x)\to0$ (as $x=O(\log(1/\varepsilon))$ by (1.2)), we use
$|e^u-1|\le2u$ for $0\le u\le1$:
\[
  \bigl|t^{1/(1-\varepsilon)}-t\bigr|
  =t\,\bigl|e^{\delta\log t}-1\bigr|
  \le 2t\,\delta\log t
  \le8x\varepsilon\log(2x).
\]
Consequently, using $|t-x|\le\eta$,
\[
  \sup_{t\in C_0}\Bigl|t^{1/(1-\varepsilon)}-x\Bigr|
  \le \eta+8x\varepsilon\log(2x)=:\rho_\varepsilon .
  \tag{2.17}
\]
By (1.2), $\log x\le\log(2L)$, so $x\varepsilon\log(2x)\le 2L\varepsilon\log(2L)\to0$; and $\eta\to0$.
Thus $\rho_\varepsilon\to0$, and
\[
  e^{-\rho_\varepsilon}\le \frac{e^{-t^{1/(1-\varepsilon)}}}{e^{-x}}\le e^{\rho_\varepsilon},
  \qquad t\in C_0,
\]
that is, uniformly on $C_0$,
\[
  e^{-t^{1/(1-\varepsilon)}}=e^{-x}(1+o(1)).
  \tag{2.18}
\]

It remains to evaluate $\int_{C_0}dt/Q_\varepsilon(t,x)$. Since
$Q_\varepsilon(t,x)=(t/x-c_\varepsilon)^2+s_\varepsilon^2$, (1.3) with $u=t/x$ gives
\[
  \int_0^\infty\frac{dt}{Q_\varepsilon(t,x)}
  =x\int_0^\infty\frac{du}{(u-c_\varepsilon)^2+s_\varepsilon^2}
  =\frac{\pi x(1-\varepsilon)}{s_\varepsilon}.
  \tag{2.19}
\]
We claim that the complement of $C_0$ contributes $o$ of this quantity. Indeed:
- on $[0,x/2]$, $u=t/x\le1/2$ and $c_\varepsilon\ge3/4$, so $Q_\varepsilon\ge1/16$ and
  the integral is at most $8x$;
- on $[2x,\infty)$, $u\ge2$ and $c_\varepsilon\le1$, so $Q_\varepsilon\ge(u-c_\varepsilon)^2$ and the
  integral is at most $x\int_2^\infty(u-c_\varepsilon)^{-2}\,du=x/(2-c_\varepsilon)\le x$;
- on $[x/2,x-\eta]$, as above $Q_\varepsilon\ge w^2/(4x^2)$ with $w=x-t$, so the integral is at most
  $\int_\eta^{x/2}4x^2w^{-2}\,dw\le4x^2/\eta$;
- on $[x+\eta,2x]$, $Q_\varepsilon\ge w^2/x^2$ with $w=t-x$, so the integral is at most
  $\int_\eta^x x^2w^{-2}\,dw\le x^2/\eta$.

Each of $8x$ and $x$ is $O(\varepsilon)$ times $\pi x(1-\varepsilon)/s_\varepsilon$ because
$s_\varepsilon\sim\pi\varepsilon$; and
\[
  \frac{4x^2/\eta}{\pi x(1-\varepsilon)/s_\varepsilon}
  =O\!\left(\frac{x\varepsilon}{\eta}\right)\to0,
  \qquad
  \frac{x^2/\eta}{\pi x(1-\varepsilon)/s_\varepsilon}
  =O\!\left(\frac{x\varepsilon}{\eta}\right)\to0 .
\]
Therefore
\[
  \int_{C_0}\frac{dt}{Q_\varepsilon(t,x)}
  =\frac{\pi x(1-\varepsilon)}{s_\varepsilon}\,\bigl(1+o(1)\bigr).
  \tag{2.20}
\]
Combining (2.18) and (2.20),
\[
  K_{C_0}
  =e^{-x}\frac{\pi x(1-\varepsilon)}{s_\varepsilon}\bigl(1+o(1)\bigr)
  =R_\varepsilon\,\frac{\pi\varepsilon(1-\varepsilon)}{s_\varepsilon}\bigl(1+o(1)\bigr)
  =R_\varepsilon\bigl(1+o(1)\bigr),
  \tag{2.21}
\]
because $\pi\varepsilon/s_\varepsilon\to1$. Together with (2.16), this yields
\[
  K_C=R_\varepsilon+o(1).
  \tag{2.22}
\]

### 2.5 Assembly

From (2.7), (2.8), (2.9) and (2.22),
\[
  K_\varepsilon(x)=K_A+K_B+K_C+K_D
  =1+o(1)+R_\varepsilon+o(1)
  =1+R_\varepsilon+o(1),
\]
which is (2.4). As explained in §2.1 this proves (0.2) and (0.1). $\square$

**Endpoint discussion.**
The limit function $1+e^{-\sigma}$ in (0.1) is strictly decreasing in $\sigma$:
- as $\sigma\to+\infty$ it tends to $1$, the pure algebraic-tail normalization;
- as $\sigma\to-\infty$ it is dominated by $e^{-\sigma}$, the pure exponential heat-kernel normalization;
- at $\sigma=0$ it equals $2$, so $x_*(\varepsilon)$ is exactly the point where the two contributions
  are asymptotically equal.

In particular the scale $x=\log(1/\varepsilon)$ alone is not sufficient: by (1.2), $x_*(\varepsilon)$ lies
between $\log(1/\varepsilon)$ and $2\log(1/\varepsilon)$, and the transition is resolved only by the
Lambert-$W$ scale $x_*(\varepsilon)$ (more precisely, by the window $x=x_*(\varepsilon)+O(1)$).

---

## 3. Proof of Proposition 2

Fix $x\ge0$. By (A1),
\[
  E_{1-\varepsilon}(-x)=\sum_{k=0}^{\infty}\frac{(-x)^k}{\Gamma(1+k-\varepsilon k)} .
  \tag{3.1}
\]
For $\varepsilon\in[0,1/2]$ and $k\ge1$, the denominator argument satisfies $1+k-\varepsilon k\ge1+k/2>0$.
Using the elementary Stirling bound $\Gamma(1+y)\ge c\,(y/e)^y$ for $y\ge1$ (with an absolute
$c>0$), the terms are bounded uniformly in $\varepsilon\in[0,1/2]$ by
$|x|^k c^{-1}(2e/k)^{k/2}$; the same bound multiplied by
$k|\psi(1+k-\varepsilon k)|\le Ck\log(k+2)$ is still summable in $k$. Hence (3.1) and the series of its
$\varepsilon$-derivative converge locally uniformly in $\varepsilon\in[0,1/2]$, and termwise
differentiation at $\varepsilon=0$ is legitimate. Since $E_1(-x)=e^{-x}$, we obtain
\[
  E_{1-\varepsilon}(-x)=e^{-x}+\varepsilon F(x)+O_x(\varepsilon^2)
\]
with
\[
  F(x)=\left.\frac{\partial}{\partial\varepsilon}E_{1-\varepsilon}(-x)\right|_{\varepsilon=0}
  =\sum_{k=1}^{\infty}(-x)^k\frac{k\psi(k+1)}{\Gamma(k+1)}
  =\sum_{k=1}^{\infty}\frac{(-x)^k}{\Gamma(k)}\psi(k+1)
  =-x\sum_{j=0}^{\infty}\frac{(-x)^j}{j!}\psi(j+2).
  \tag{3.2}
\]
This proves the first two representations in (0.4). For the closed form, put $H_n:=\sum_{j=1}^n j^{-1}
=\psi(n+1)+\gamma$. For $|z|<1$ (in fact for all $z$ by analytic continuation),
\[
  \sum_{n=1}^{\infty}H_n\frac{z^n}{n!}
  =\int_0^1\frac{1}{1-u}\sum_{n=1}^{\infty}(1-u^n)\frac{z^n}{n!}\,du
  =\int_0^1\frac{e^z-e^{uz}}{1-u}\,du
  =e^z\int_0^1\frac{1-e^{-zv}}{v}\,dv ,
  \tag{3.3}
\]
where in the last step we substituted $v=1-u$. Differentiating with respect to $z$ gives
\[
  \sum_{j=0}^{\infty}\frac{H_{j+1}}{j!}z^j
  =e^z\left(\int_0^1\frac{1-e^{-zv}}{v}\,dv+\frac{1-e^{-z}}{z}\right).
\]
Subtracting $\gamma e^z$ (recall $\psi(j+2)=H_{j+1}-\gamma$) and setting $z=-x$ with $x\ge0$:
\[
  \int_0^1\frac{1-e^{xv}}{v}\,dv
  =-\int_0^x\frac{e^u-1}{u}\,du
  =:-G(x).
\]
Hence
\[
  \sum_{j=0}^{\infty}\frac{\psi(j+2)}{j!}(-x)^j
  =e^{-x}\left(-G(x)+\frac{e^x-1}{x}\right)-\gamma e^{-x}.
\]
Multiplying by $-x$ and simplifying,
\[
  F(x)=x e^{-x}G(x)-e^{-x}(e^x-1)+\gamma xe^{-x}
      =e^{-x}\Bigl(1+\gamma x+x\int_0^x\frac{e^s-1}{s}\,ds\Bigr)-1 ,
\]
which is the third formula in (0.4).

For (0.5), write $x\ge2$. Splitting
\[
  G(x)=\int_0^x\frac{e^s-1}{s}\,ds
      =\int_0^1\frac{e^s-1}{s}\,ds-\log x+\int_1^x\frac{e^s}{s}\,ds .
\]
Repeated integration by parts in the last integral gives
\[
  \int_1^x\frac{e^s}{s}\,ds
  =e^x\left(\frac1x+\frac1{x^2}+\frac2{x^3}\right)+O\!\left(\frac{e^x}{x^4}\right)+O(1),
  \qquad x\to\infty .
\]
(Indeed, $\int_1^x e^s s^{-1}ds=e^x/x-e+\int_1^x e^s s^{-2}ds$, and two further integrations by parts
give the displayed terms plus $6\int_1^x e^s s^{-4}ds=O(e^x/x^4)$.) Multiplying by $x e^{-x}$ yields
\[
  x e^{-x}G(x)=1+\frac1x+\frac2{x^2}+O\!\left(\frac1{x^3}\right)+O\!\left(xe^{-x}\log x\right).
\]
Since the last term is exponentially small, substituting into the closed form (0.4) gives
\[
  F(x)=\left(1+\frac1x+\frac2{x^2}+O(x^{-3})\right)-1+O\!\left((1+x)e^{-x}\right)
      =\frac1x+\frac2{x^2}+O(x^{-3}).
\]
This completes the proof of Proposition 2. $\square$

---

## 4. Relation to the archived Caputo boundary layer

In `results/fractional_pde_findings.tex`, Part IV, the mode $E_\alpha(-n^2t^\alpha)$ is exactly the
$n$-th spectral factor of the constant-data solution $U_\alpha$:
\[
  \partial_xU_\alpha(t,0+)=\frac4\pi\sum_{n\ \mathrm{odd}}E_\alpha(-n^2t^\alpha)
\]
(archive (3.4)), and the boundary-layer profile is its Fourier cosine transform
\[
  G_\alpha(y)=\frac2\pi\int_0^\infty E_\alpha(-u^2)\cos(uy)\,du
\]
(archive (3.8)). The archived $t\downarrow0$ results take $t\downarrow0$ at fixed $\alpha<1$; the
archived fixed-$\alpha$, $x\to\infty$ results use the algebraic tail $E_\alpha(-x)\sim
x^{-1}/\Gamma(1-\alpha)$. As $\alpha\uparrow1$, the tail coefficient behaves as
$1/\Gamma(1-\alpha)\sim\varepsilon\to0$, while $E_\alpha(-x)\to e^{-x}$ for fixed $x$; the two
descriptions are therefore not interchangeable when $x$ grows. Theorem 1 identifies the exact window
$x=x_*(\varepsilon)+O(1)$ in which they exchange dominance, with the universal crossover profile
$1+e^{-\sigma}$. Proposition 2 gives the fixed-$x$ first-order profile $F(x)$, whose large-$x$
behaviour $\varepsilon F(x)\sim\varepsilon/x$ matches the algebraic-tail coefficient.

---

## 5. Numerical corroboration

`verify.py` (deterministic, `mpmath`/`sympy`, no randomness) checks:

1. the Stieltjes representation (1.1) against the power series (A1) for several $(\alpha,x)$;
2. the algebraic identity $(t/x)^2-2(t/x)\cos(\pi\varepsilon)+1
   =(t/x-\cos(\pi\varepsilon))^2+\sin^2(\pi\varepsilon)$ used in (2.1);
3. the fixed-$x$ derivative formula (3.2) and the closed form (0.4) of $F$ against numerical
   differentiation of $E_{1-\varepsilon}(-x)$;
4. the asymptotic $F(x)=1/x+2/x^2+O(x^{-3})$;
5. the crossover formula (0.2): for $\varepsilon=10^{-3},10^{-4},10^{-5}$ and several
   $\sigma\in\{-3,-2,-1,0,1,2,4\}$, the residual
   $\frac{x}{\varepsilon}E_{1-\varepsilon}(-x)-1-\frac{x}{x_*(\varepsilon)}e^{-\sigma}$,
   multiplied by $x$, stays bounded (between about $2.4$ and $3.4$ in the runs), while its maximum
   over $\sigma$ decreases as $\varepsilon\downarrow0$ (from $0.522$ to $0.373$ to $0.259$ for
   $\varepsilon=10^{-3},10^{-4},10^{-5}$), and the ratio tends to $1+e^{-\sigma}$ (with the
   $O(1/x)$ finite-$x$ discrepancy visible at these $\varepsilon$).

The numerical checks are corroborative only and are not used in the proof.

---

## 6. Scope, limitations, and what is not claimed

**Proved.**
- Theorem 1: the sharp two-scale crossover (0.1)–(0.2) for the Mittag–Leffler mode
  \(E_{1-\varepsilon}(-x)\) at the Lambert-\(W\) scale \(x_*(\varepsilon)=-W_{-1}(-\varepsilon)\),
  for every fixed \(\sigma\in\mathbb R\), together with the exact crossover value \(2\) at
  \(x=x_*\).
- Proposition 2: the fixed-\(x\) first-order expansion \(E_{1-\varepsilon}(-x)=e^{-x}+\varepsilon F(x)+O_x(\varepsilon^2)\) with explicit
  \(F\), its closed form, and \(F(x)=1/x+2/x^2+O(x^{-3})\).

**Not proved / not claimed.**
- The \(\alpha\downarrow0\) endpoint transition mentioned in the same open point.
- Uniformity of the crossover for \(\sigma=\sigma(\varepsilon)\) growing with \(\varepsilon\);
  only fixed \(\sigma\) (equivalently, compact \(\sigma\)-windows) is stated.
- Any rate for the \(o(1)\) in (0.2); the numerical tables show an apparent \(O(1/x_*)\) correction
  but no rate is proved.
- Closed forms or transition asymptotics of the integrated constants \(I_{2,\alpha}\) and
  \(2\int_0^\infty G_\alpha(y)^p\,dy\), or of the full boundary-derivative series
  \(\sum_{n\ \mathrm{odd}}E_\alpha(-n^2t^\alpha)\).
- Statements for nonlinear, tempered, variable-coefficient, or higher-dimensional analogues, and
  any literature-priority claim.

The only archived input used in the proof is the Stieltjes representation (1.1); it is not reproved
as new. All other steps are self-contained.
