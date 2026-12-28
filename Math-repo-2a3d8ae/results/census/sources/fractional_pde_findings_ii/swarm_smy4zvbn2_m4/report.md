# Nodal set of the 1D half-wave kernel and the vanishing-mass tail

**Member:** `m4` (swarm `smy4zvbn2`), direction `d8`, target **N5**.
**Archive context:** `results/fractional_pde_findings.tex`, Part V
(*Space-fractional wave and Klein–Gordon equations*, member `m6` of swarm
`smy3j7b6h`).  Part V proves the explicit Fresnel representation of
$K_{1/2}(t,x)$ (Theorem 7 there) and the leading algebraic tail
$K_s(t,x)\sim \frac12 A_{d,s}t^2|x|^{-d-2s}$ (Lemma 3.2, Theorem 4 there),
and lists as **open** (Part V, *Open points*, items 1–3):

* the complete zero set of $K_s(t,x)$ away from $x=0$ (stated there only for
  $d\ge2$ or $s\neq\frac12$, so $d=1,s=\frac12$ is the missing endpoint);
* the sign of $K_s$ on a bounded annulus and the local expansion at $x=0$;
* a sharp tail description for data whose homogeneous moments vanish.

This report settles the first and the third of these at $d=1$, $s=\frac12$.
No claim of literature priority is made.

---

## 0. Results

Throughout $d=1$, $s=\frac12$, $m=0$, so $(-\Delta)^{1/2}$ is the Fourier
multiplier $|\xi|$ and $\omega(\xi)=|\xi|^{1/2}$.  Conventions are those of
archive Part V:

$$\widehat f(\xi)=\int_{\mathbb R}e^{-ix\xi}f(x)\,dx,\qquad
f(x)=\frac1{2\pi}\int_{\mathbb R}e^{ix\xi}\widehat f(\xi)\,d\xi,$$

$$K_{1/2}(t,\cdot)=\mathcal F^{-1}\!\left[\cos\!\bigl(t|\xi|^{1/2}\bigr)\right],
\qquad
L_{1/2}(t,\cdot)=\mathcal F^{-1}\!\left[\frac{\sin(t|\xi|^{1/2})}{|\xi|^{1/2}}\right],$$

so that the solution of $\partial_t^2u+(-\Delta)^{1/2}u=0$ with
$u(0)=f$, $\partial_tu(0)=g$ is $u(t)=K_{1/2}(t)*f+L_{1/2}(t)*g$.

For $b\ge0$ put

$$C_0(b)=\int_0^b\cos(v^2)\,dv,\qquad
S_0(b)=\int_0^b\sin(v^2)\,dv,\qquad
F(b)=\int_0^b\cos(v^2-b^2)\,dv,$$

$$H(b)=\int_0^b e^{i(v^2-b^2)}\,dv=F(b)+iJ(b)=e^{-ib^2}\bigl(C_0(b)+iS_0(b)\bigr),$$

$$\rho(b)=|H(b)|=\sqrt{C_0(b)^2+S_0(b)^2},\qquad
\theta(b)=\arg H(b)=-b^2+\operatorname{atan2}\bigl(S_0(b),C_0(b)\bigr).$$

**Theorem 1 (complete nodal set of $K_{1/2}$).**
Let $t\neq0$.  For $x\neq0$ and $b=|t|/(2\sqrt{|x|})$,
\begin{equation}
K_{1/2}(t,x)=\frac{|t|}{\pi|x|^{3/2}}\,F(b). \tag{1}
\end{equation}
There is a strictly increasing sequence $0<b_1<b_2<\cdots$, $b_k\to\infty$,
namely the zeros of $F$ on $(0,\infty)$, such that
\begin{equation}
\bigl\{\,x\in\mathbb R\setminus\{0\}:\ K_{1/2}(t,x)=0\,\bigr\}
=\bigl\{\pm x_k:\ k\ge1\bigr\},\qquad
x_k=\frac{t^2}{4b_k^2},\qquad x_1>x_2>\cdots\downarrow0. \tag{2}
\end{equation}
The zeros are simple.  Moreover $K_{1/2}(t,x)>0$ for $|x|>x_1$, and
$(-1)^kK_{1/2}(t,x)>0$ for $x_{k+1}<|x|<x_k$.  The zeros accumulate only
at the source $x=0$.  Numerically $b_1=1.5157307062\ldots$ and
$x_1\approx0.1088168\,t^2$.

**Theorem 2 (location of the zeros).**
For every $k\ge1$,
\begin{equation}
\Bigl|\,b_k^2-\pi\Bigl(k-\frac14\Bigr)\Bigr|\le\frac{\sqrt\pi}{b_k^{3}},
\qquad\text{hence}\qquad
b_k=\sqrt{\pi\Bigl(k-\frac14\Bigr)}+O(k^{-2}), \tag{3}
\end{equation}
\begin{equation}
x_k=\frac{t^2}{4\pi(k-\frac14)}+O\!\left(\frac{t^2}{k^{7/2}}\right)
=\frac{t^2}{4\pi\bigl(k-\frac14\bigr)}\Bigl(1+O(k^{-5/2})\Bigr). \tag{4}
\end{equation}

**Theorem 3 (vanishing-mass tail).**
Let $f,g\in\mathcal S(\mathbb R)$ with $\int f=\int g=0$ and put
$m_j=\int x^jf(x)\,dx$, $n_j=\int x^jg(x)\,dx$.  Then for $t\neq0$, as
$|x|\to\infty$,
\begin{equation}
u(t,x)=\frac{t^2m_1+\tfrac13t^3n_1}{\pi x^{3}}
+\frac{\tfrac32t^2m_2+\tfrac12t^3n_2}{\pi x^{4}}
+\frac{2t^2m_3+\tfrac23t^3n_3-\tfrac1{30}t^6m_1-\tfrac1{210}t^7n_1}{\pi x^{5}}
+O(|x|^{-6}). \tag{5}
\end{equation}
In particular (archive open point) the first tail coefficient of Part V,
proportional to $t^2\!\int\! f+t^3\!\int\! g/3$, is replaced by
$(t^2m_1+\frac13t^3n_1)/(\pi x^3)$; the decay improves from $|x|^{-2}$ to
$|x|^{-3}$.

*Remark.* In (5) the powers $x^{-3},x^{-4},x^{-5}$ are signed powers of $x$
($x^{-3}=\operatorname{sgn}(x)|x|^{-3}$).  If $f$ is even then $m_1=m_3=0$
and the $x^{-3}$ and $x^{-5}$ coefficients vanish (only $m_2$-terms remain),
consistent with $K_{1/2}$ being even.

---

## 1. Imported facts

All of the following are classical or are proved in the archive volume; no
other input is used.

* **(I1)** Archive Part V, Theorem 7 (Fresnel representation): for
  $t\ne0$, $x\ne0$,
  $K_{1/2}(t,x)=\dfrac{|t|}{\pi|x|^{3/2}}\displaystyle\int_0^{|t|/(2\sqrt{|x|})}
  \cos\!\bigl(v^2-\frac{t^2}{4|x|}\bigr)\,dv$, which is (1).
* **(I2)** Classical Fresnel values
  $\int_0^\infty\cos(v^2)\,dv=\int_0^\infty\sin(v^2)\,dv=\sqrt{\pi/8}$,
  i.e. $\int_0^\infty e^{iv^2}dv=\sqrt{\pi/8}\,(1+i)$.
* **(I3)** Archive Part V, Lemma 3.1 (inverse Fourier transform of
  homogeneous symbols): for $\alpha>0$, $\alpha\notin2\mathbb N_0$,
  $\mathcal F^{-1}[|\xi|^\alpha](x)=c_{1,\alpha}|x|^{-1-\alpha}$ with
  $c_{1,\alpha}=2^\alpha\pi^{-1/2}\Gamma((1+\alpha)/2)/\Gamma(-\alpha/2)$;
  in particular $c_{1,1}=-1/\pi$ and $c_{1,3}=6/\pi$.
* **(I4)** The elementary rules $\mathcal F^{-1}[\xi h(\xi)](x)
  =-i\,\frac{d}{dx}\mathcal F^{-1}[h](x)$ and
  $\mathcal F^{-1}[\xi^j]=i^{-j}\delta^{(j)}$ for integers $j\ge0$
  (so even powers of $\xi$ invert to derivatives of $\delta_0$, supported
  at $x=0$).
* **(I5)** Classical calculus: Taylor's theorem with integral remainder
  for $\widehat f\in\mathcal S$; integration by parts for oscillatory
  integrals; $|\sin t|\ge\frac2\pi|t|$ for $|t|\le\frac\pi2$, hence
  $|\cos y|\ge\frac2\pi\,\mathrm{dist}(y,\frac\pi2+\pi\mathbb Z)$;
  $\cos t\ge1-t^2/2$ and $\sin t\ge t-t^3/6$ for $t\ge0$.
* **(I6)** Archive Part V, proof of Lemma 3.2: the dyadic-annulus
  argument that turns a symbol remainder
  $|\partial^\beta R(\xi)|\le C_\beta|\xi|^{N+1-|\beta|}$ into the
  pointwise bound $\mathcal F^{-1}[R](x)=O(|x|^{-N-2})$.  It is repeated
  as Lemma 7 below for the reader's convenience and to fix constants.

Two *finite computer-assisted checks* are used, both with explicit margins
and both reproducible by `verify.py` (checks A5a, A7):
(**) $\rho(b)\ge0.66$ on $[\sqrt{\pi/2},4]$, and
$F(\sqrt{3\pi/4})\le-0.048<0$.  All other steps are purely analytic.

---

## 2. Elementary structure of $F$

**Lemma 1.** For $b\in\mathbb R$:
(a) $F(b)=\cos(b^2)C_0(b)+\sin(b^2)S_0(b)$;
(b) $H$ solves $H'(b)+2ib\,H(b)=1$, $H(0)=0$;
(c) on $(0,\infty)$, with $H=\rho e^{i\theta}$ and $\rho>0$,
$$\rho'=\cos\theta,\qquad \theta'=-2b-\frac{\sin\theta}{\rho},\qquad
F=\rho\cos\theta,$$
and at a zero of $F$ one has $F'=-\rho\sin\theta\,\theta'\neq0$ whenever
$\theta'\neq0$;
(d) $F(b)=b\int_0^1\cos\bigl(b^2(1-u^2)\bigr)\,du$.

*Proof.* (a) is the addition formula for $\cos(v^2-b^2)$ integrated over
$v\in(0,b)$.  (b) $H(b)=e^{-ib^2}\int_0^be^{iv^2}dv$, so
$H'(b)=-2ibH(b)+e^{-ib^2}e^{ib^2}=1-2ibH(b)$.  (c) Substitute
$H=\rho e^{i\theta}$ into $H'+2ibH=1$:
$e^{i\theta}(\rho'+i\rho\theta')=e^{-i\theta}-2ib\rho$, whose real and
imaginary parts give the two formulas.  At a zero of $F=\rho\cos\theta$ we
have $\cos\theta=0$, $\sin\theta=\pm1$, hence
$F'=\rho'\cos\theta-\rho\sin\theta\,\theta'=-\rho\sin\theta\,\theta'$.
(d) Put $w=b^2-v^2$, $v=\sqrt{b^2-w}$, $dv=-dw/(2\sqrt{b^2-w})$, then
$w=b^2s$, then $s=1-u^2$. $\square$

**Lemma 2 (positivity of the Fresnel integrals).**
$C_0(b)>0$ and $S_0(b)>0$ for every $b>0$; in particular $\rho(b)>0$.

*Proof.* Write $b_0=\sqrt{\pi/2}$.
For $0<b\le b_0$ we have $\cos v^2\ge0$ and $\sin v^2\ge0$ on $(0,b)$, so
both integrals are $>0$.  For $b\in[b_0,2]$ we have $v^2\in[\pi/2,4]\subset
[\pi/2,3\pi/2]$ on $[b_0,b]$, so $\cos v^2\le0$ and
$0\le-\cos v^2\le1$; hence
$C_0(b)\ge C_0(b_0)-(b-b_0)\ge\int_0^{b_0}(1-v^4/2)\,dv-(2-b_0)
=2b_0-2-\tfrac1{10}b_0^5>0.9442-0.7467=0.1976>0$.
For $b\in[\sqrt\pi,2]$ we have $v^2\in[\pi,4]\subset[\pi,2\pi]$, so
$\sin v^2\le0$ and $S_0(b)\ge S_0(\sqrt\pi)-(2-\sqrt\pi)\ge
\int_0^{\sqrt\pi}(v^2-v^6/6)\,dv-(2-\sqrt\pi)>0.5475-0.2275>0$.
For $b\ge2$ use (I2) and the integration by parts
$$\int_b^\infty e^{iv^2}dv
=\Bigl[\frac{e^{iv^2}}{2iv}\Bigr]_b^\infty+\frac{i}{2}\int_b^\infty\frac{e^{iv^2}}{v^2}\,dv,
\qquad \Bigl|\int_b^\infty e^{iv^2}dv\Bigr|\le\frac1b, \tag{6}$$
which gives $|C_0(b)-\sqrt{\pi/8}|\le1/b$ and
$|S_0(b)-\sqrt{\pi/8}|\le1/b$; for $b\ge2$ we have $1/b\le\tfrac12<\sqrt{\pi/8}$,
so both are positive. $\square$

**Lemma 3.** $F(b)>0$ for $0<b\le b_0=\sqrt{\pi/2}$.

*Proof.* For $0<v<b\le b_0$ we have $0<b^2-v^2<b^2\le\pi/2$, so
$\cos(v^2-b^2)=\cos(b^2-v^2)>0$ (strictly on a set of full measure) and
$F(b)=\int_0^b\cos(b^2-v^2)\,dv>0$. $\square$

**Lemma 4 (two-sided asymptotics of $F$).**
For $b\ge1$,
\begin{equation}
F(b)=\frac{\sqrt\pi}{2}\cos\Bigl(b^2-\frac\pi4\Bigr)+E(b),\qquad |E(b)|\le\frac1{b^3}, \tag{7}
\end{equation}
and for $b\ge1$,
\begin{equation}
S_0(b)-C_0(b)=\frac{\sin b^2+\cos b^2}{2b}+O(b^{-3}),\qquad
\arctan\frac{S_0(b)}{C_0(b)}=\frac\pi4+O(b^{-1}). \tag{8}
\end{equation}

*Proof.* Integrating by parts twice,
$\int_b^\infty\cos(v^2)dv=-\frac{\sin b^2}{2b}
+\int_b^\infty\frac{\sin v^2}{2v^2}dv$ and
$\int_b^\infty\frac{\sin v^2}{2v^2}dv=\frac{\cos b^2}{4b^3}
-\frac34\int_b^\infty\frac{\cos v^2}{v^4}dv$, so
$\int_b^\infty\cos(v^2)dv=-\frac{\sin b^2}{2b}+\frac{\cos b^2}{4b^3}+R_C$
with $|R_C|\le\frac{1}{4b^3}$.  By (I2),
$C_0(b)=\sqrt{\pi/8}+\frac{\sin b^2}{2b}+O(b^{-3})$ with error at most
$\frac{1}{2b^3}$ (combining the two $\frac{1}{4b^3}$ bounds), and
similarly $S_0(b)=\sqrt{\pi/8}-\frac{\cos b^2}{2b}+O(b^{-3})$ with error
at most $\frac{1}{2b^3}$.  Therefore
$$F=\cos(b^2)C_0+\sin(b^2)S_0
=\sqrt{\frac\pi8}(\cos b^2+\sin b^2)+\frac{\cos b^2\sin b^2-\sin b^2\cos b^2}{2b}+E,$$
with $|E|\le\frac1{2b^3}+\frac1{2b^3}=\frac1{b^3}$, and
$\sqrt{\pi/8}(\cos b^2+\sin b^2)=\frac{\sqrt\pi}{2}\cos(b^2-\frac\pi4)$.
This is (7).  Equation (8) is the same expansion, and
$\arctan(1+O(1/b))=\pi/4+O(1/b)$. $\square$

---

## 3. Theta is strictly decreasing past $\sqrt{\pi/2}$

**Lemma 5.** $\theta'(b)<0$ for all $b\ge b_0=\sqrt{\pi/2}$.  Hence
$\theta$ is strictly decreasing on $[b_0,\infty)$ and
$\theta(b)\to-\infty$ as $b\to\infty$.

*Proof.* Since $\sin\theta\ge-1$,
$\theta'=-2b-\sin\theta/\rho\le-2b+1/\rho$.  So it suffices to have
$\rho(b)>1/(2b)$.

* $b\ge4$: by (I2) and (6),
  $\rho(b)=\bigl|\int_0^be^{iv^2}dv\bigr|\ge
  \bigl|\int_0^\infty e^{iv^2}dv\bigr|-1/b=\frac{\sqrt\pi}{2}-\frac1b
  \ge\frac{\sqrt\pi}{2}-\frac14>0.636>\frac18\ge\frac1{2b}$.
* $b_0\le b\le4$: check (**): the grid $b=b_0+(4-b_0)k/276$,
  $0\le k\le276$, gives $\min\rho=0.67749\ldots$; since
  $|\rho'|=|\cos\theta|\le1$ by Lemma 1(c), we get
  $\rho(b)\ge0.67749-0.00996>0.66>0.4>\frac1{2b_0}\ge\frac1{2b}$.

Then $\theta'\le-2b+1/0.3989\le-2b+2.51$, so for $b\ge b_0$
$\theta(b)\le\theta(b_0)-(b^2-b_0^2)+2.51(b-b_0)\to-\infty$. $\square$

**Lemma 6.** $\theta(0^+)=0$ and $\theta(b_0)\in(-\pi/2,0)$.

*Proof.* $C_0(b)=b+O(b^5)$ and $S_0(b)=b^3/3+O(b^7)$ give
$H(b)=e^{-ib^2}(b+i\,b^3/3+O(b^5))=b-i\frac23b^3+O(b^5)$, so
$\theta(b)\to0$ and $\theta<0$ near $0$.  At $b_0$, Lemma 2 gives
$C_0,S_0>0$, i.e. $0<\operatorname{atan2}(S_0,C_0)<\pi/2$, and
$\theta(b_0)=-b_0^2+\operatorname{atan2}(S_0(b_0),C_0(b_0))
\in(-\pi/2,0)$. $\square$

---

## 4. Proof of Theorem 1

By (I1) and $b=|t|/(2\sqrt{|x|})$, so that $t^2/(4|x|)=b^2$, the identity
(1) holds and
$$K_{1/2}(t,x)=0\iff F(b)=0\quad(x\neq0).$$
By Lemma 2 and Lemma 1(c), $F=\rho\cos\theta$ with $\rho>0$, so
$$F(b)=0\iff \cos\theta(b)=0\iff
\theta(b)\in\frac\pi2+\pi\mathbb Z=\Bigl\{\frac\pi2-k\pi:\ k\in\mathbb Z\Bigr\}.$$

On $(0,b_0]$ we have $F>0$ by Lemma 3, so there are no zeros there; this is
consistent with $\theta$ decreasing from $0$ to
$\theta(b_0)\in(-\pi/2,0)$ while the only level in $(-\pi/2,\pi/2)$ is
$\pi/2$, which is not reached.  By Lemma 5, $\theta$ is strictly
decreasing and continuous on $[b_0,\infty)$ with
$\theta(b)\to-\infty$, so it meets each level
$\frac\pi2-k\pi$, $k=1,2,\dots$, exactly once.  Denote the unique solution
of $\theta(b)=\frac\pi2-k\pi$ by $b_k$.  Then $b_0<b_1<b_2<\cdots$,
$b_k\to\infty$, and the set of zeros of $F$ on $(0,\infty)$ is exactly
$\{b_k\}$.  At $b_k$, $\theta'\neq0$ by Lemma 5, so
$F'(b_k)=-\rho(b_k)\sin\theta(b_k)\theta'(b_k)\neq0$: all zeros are
simple.  This proves (2) after solving $b=|t|/(2\sqrt{|x|})$ for $|x|$.

Since $\theta$ decreases from $\theta(b_0)\in(-\pi/2,0)$ to $-\infty$:
for $b\in(b_0,b_1)$ we have $\theta(b)\in(-\pi/2,\theta(b_0))$, so
$\cos\theta>0$ and $F>0$; together with Lemma 3 this gives $F>0$ on
$(0,b_1)$.  On $(b_k,b_{k+1})$,
$\theta\in(\frac\pi2-(k+1)\pi,\frac\pi2-k\pi)$ and $F=\rho\cos\theta$ has
the sign of $\cos(\frac\pi2-(k+\frac12)\pi)=(-1)^k$.  Translating
$b\leftrightarrow|x|=t^2/(4b^2)$ (order reversing) gives
$K_{1/2}(t,x)>0$ for $|x|>x_1$ and $(-1)^kK_{1/2}(t,x)>0$ on
$(x_{k+1},x_k)$. $\square$

---

## 5. Proof of Theorem 2

Let $k\ge1$.  By Theorem 1, $b_k>b_0>1$, so Lemma 4 applies:
at $b=b_k$, $0=F(b_k)$ gives
$\bigl|\cos(b_k^2-\frac\pi4)\bigr|\le 2/(\sqrt\pi\,b_k^3)$.  Using
$|\cos y|\ge\frac2\pi\operatorname{dist}(y,\frac\pi2+\pi\mathbb Z)$ (I5),
$$\operatorname{dist}\Bigl(b_k^2-\frac\pi4,\ \frac\pi2+\pi\mathbb Z\Bigr)
\le\frac\pi2\cdot\frac{2}{\sqrt\pi\,b_k^3}=\frac{\sqrt\pi}{b_k^3}.$$
As $\pi/4+\pi/2+\pi m=3\pi/4+\pi m$, this says
\begin{equation}
\Bigl|b_k^2-\Bigl(\frac{3\pi}{4}+\pi m_k\Bigr)\Bigr|\le\frac{\sqrt\pi}{b_k^3}
\quad\text{for some }m_k\in\mathbb Z. \tag{9}
\end{equation}
Since $b_k^2>\pi/2$, (9) forces $m_k\ge0$.

*The levels $m_k$ are distinct.*  On $[b_0,\infty)$ we have $\rho>0.3989$,
so $2b-2.51\le-\theta'(b)\le2b+2.51$.  Integrating $-\theta'$ over
$[b_k,b_{k+1}]$, where $\theta(b_{k+1})-\theta(b_k)=-\pi$, gives
$$\pi\le(2b_{k+1}+2.51)(b_{k+1}-b_k),\qquad
\pi\ge(2b_k-2.51)(b_{k+1}-b_k),$$
i.e. $\pi/(2b_{k+1}+2.51)\le b_{k+1}-b_k\le\pi/(2b_k-2.51)$.
Suppose $m_{k+1}=m_k$.  Then (9) gives
$|b_{k+1}^2-b_k^2|\le\sqrt\pi(b_k^{-3}+b_{k+1}^{-3})\le2\sqrt\pi\,b_k^{-3}$,
whereas
$$b_{k+1}^2-b_k^2=(b_{k+1}-b_k)(b_{k+1}+b_k)
\ge\frac{2\pi b_k}{2b_{k+1}+2.51}
\ge\frac{2\pi b_k}{2b_k+2.51+2\pi/(2b_k-2.51)}.$$
For $b_k\ge2$ the denominator is at most $2b_k+6.73$, so the right side is
at least $4\pi/(4+6.73)=1.17$, while $2\sqrt\pi\,b_k^{-3}\le0.45$: a
contradiction.  The single remaining case $k=1$ (where $b_1<2$) is a
certified numerical check (`verify.py`, A6c–A6d):
$b_2^2-b_1^2=3.2202\ldots>2\sqrt\pi\,b_1^{-3}=1.0182\ldots$.
Hence $k\mapsto m_k$ is strictly increasing and
$m_k\ge m_1+k-1\ge k-1$.

*Upper bound for $m_k$.*  By (8) and $\theta(b_k)=\frac\pi2-k\pi$,
\[
-b_k^2+\frac\pi4+O(b_k^{-1})=\frac\pi2-k\pi
\ \Longrightarrow\
b_k^2=\pi\Bigl(k-\frac14\Bigr)+O(b_k^{-1}).
\]
Comparing with (9),
$\pi|k-1-m_k|=\bigl|\pi(k-\frac14)-(\frac{3\pi}{4}+\pi m_k)\bigr|
=O(b_k^{-1})+\frac{\sqrt\pi}{b_k^3}\to0$,
so $m_k=k-1$ for all $k\ge k_0$.  For $k<k_0$ monotonicity gives
$k-1\le m_k\le m_{k_0}-(k_0-k)=k-1$.  Hence $m_k=k-1$ for every $k\ge1$,
and (9) becomes (3).  The asymptotics (4) follows from
(3) together with $b_k^2\ge\frac12\pi(k-\frac14)$:
$$\Bigl|x_k-\frac{t^2}{4\pi(k-\frac14)}\Bigr|
=\frac{t^2}{4}\cdot\frac{|b_k^2-\pi(k-\frac14)|}{b_k^2\,\pi(k-\frac14)}
\le\frac{\sqrt\pi\,t^2}{4\,b_k^5\,\pi(k-\frac14)}
=O\!\left(\frac{t^2}{k^{7/2}}\right).\qquad\square$$

*Numerical remark.* `verify.py` confirms
$b_1=1.515730706\ldots$, $b_2=2.348961234\ldots$,
$b_3=2.937469260\ldots$, $b_4=3.433332495\ldots$,
$b_5=3.862349869\ldots$, $b_6=4.250622373\ldots$, all within the bound
(3), with $\theta(b_k)=\frac\pi2-k\pi$ to $10^{-30}$.
Check A7 certifies $F(\sqrt{3\pi/4})=-0.050598\ldots<0$; together with
Lemma 3 this gives $b_1<\sqrt{3\pi/4}$ and hence
$x_1>t^2/(3\pi)=0.106103\ldots t^2$.

---

## 6. Proof of Theorem 3

We use the following standard tail lemma.

**Lemma 7 (dyadic tail lemma).**
Let $R\in C^\infty(\mathbb R\setminus\{0\})$ satisfy
$|\partial^\beta R(\xi)|\le C_\beta|\xi|^{N+1-|\beta|}$ for all
$\beta\ge0$ and some $N\ge0$.  Then
$\mathcal F^{-1}[R](x)=O(|x|^{-N-2})$ as $|x|\to\infty$.

*Proof.* Choose $\psi\in C_c^\infty(\{\frac12\le|\eta|\le2\})$ with
$\sum_{j\in\mathbb Z}\psi(2^{-j}\xi)=1$ on $\mathbb R\setminus\{0\}$ and
set $R_j(\xi)=R(\xi)\psi(2^{-j}\xi)$; near $0$ only $j\to\infty$
contributes, near $\infty$ only $j\to-\infty$.  Writing
$R_j(\xi)=2^{-j(N+1)}\Phi_j(2^{-j}\xi)$ with
$\Phi_j(\eta)=2^{j(N+1)}R(2^{-j}\eta)\psi(\eta)$ supported in the fixed
annulus, the assumed bounds give $\|\Phi_j^{(m)}\|_\infty\le C_m$
uniformly in $j$ for every $m$.  Integration by parts of order $2K$ gives
$|\mathcal F^{-1}[\Phi_j](y)|\le C_K(1+|y|)^{-2K}$, whence
$|\mathcal F^{-1}[R_j](x)|\le C_K2^{-j(N+2)}(1+|x|/2^j)^{-2K}$.
Summing over $j$ with $2^j\le|x|$ (use $K$ large) and over
$2^j>|x|$ gives $|\mathcal F^{-1}[R](x)|\le C_K|x|^{-N-2}$. $\square$

*Proof of Theorem 3.*  Let $t\ne0$.  Since $f,g\in\mathcal S$, their Fourier
transforms are Schwartz and all moments $m_j,n_j$ are finite.  Taylor's
theorem with integral remainder gives, for every $M\ge1$,
\begin{equation}
\widehat f(\xi)=\sum_{j=0}^{M}\frac{(-i\xi)^j}{j!}m_j+R^f_M(\xi),\qquad
\bigl|\partial^\beta R^f_M(\xi)\bigr|\le C_\beta|\xi|^{M+1-|\beta|}, \tag{10}
\end{equation}
and similarly for $\widehat g$; also, on $\mathbb R$,
$$\cos(t|\xi|^{1/2})=\sum_{k=0}^{M}\frac{(-1)^kt^{2k}}{(2k)!}|\xi|^k+r_M(\xi),
\qquad
\frac{\sin(t|\xi|^{1/2})}{|\xi|^{1/2}}
=\sum_{k=0}^{M}\frac{(-1)^kt^{2k+1}}{(2k+1)!}|\xi|^k+s_M(\xi), \tag{11}$$
with $|\partial^\beta r_M(\xi)|,|\partial^\beta s_M(\xi)|\le
C_{M,\beta,t}|\xi|^{M+1-|\beta|}$ (away from $\xi=0$, where all terms are
smooth; derivatives of $\xi\mapsto|\xi|^k$ satisfy the homogeneous bounds
$|\partial^\beta|\xi|^k|\le C|\xi|^{k-|\beta|}$ for $|\beta|\ge1$).

Expand
$u(t,x)=\mathcal F^{-1}[\widehat f\cos(t|\xi|^{1/2})+
\widehat g\,\sin(t|\xi|^{1/2})/|\xi|^{1/2}]$.
By hypothesis $m_0=n_0=0$; taking $M=4$ in (10)–(11) and collecting all
products of total degree $j+k\le4$ gives
$$\widehat u(t,\xi)=\sum_{j\ge1,\,k\ge0,\,j+k\le4}
\frac{(-i\xi)^j}{j!}\,|\xi|^k(-1)^k
\left[\frac{t^{2k}m_j}{(2k)!}+\frac{t^{2k+1}n_j}{(2k+1)!}\right]+R(\xi),$$
with $|\partial^\beta R(\xi)|\le C_\beta|\xi|^{5-|\beta|}$, so
$\mathcal F^{-1}[R](x)=O(|x|^{-6})$ by Lemma 7.

It remains to invert each term $\xi^j|\xi|^k$.  If $k$ is even,
$\xi^j|\xi|^k=\xi^{j+k}$ is a monomial and its inverse Fourier
transform is a derivative of $\delta_0$, supported at $x=0$.  If $k$ is
odd, the corresponding inverse Fourier transform is homogeneous of degree
$-1-j-k$ away from $0$.  We need $j+k\le4$ with $k$ odd, $j\ge1$:
$$(j,k)\in\{(1,1),(2,1),(3,1),(1,3)\}.$$
Using (I3) and (I4):
$$\mathcal F^{-1}[\xi|\xi|]=-i\frac d{dx}\Bigl(-\frac1{\pi x^2}\Bigr)
=\frac{-2i}{\pi x^3},$$
$$\mathcal F^{-1}[\xi^2|\xi|]=-i\frac d{dx}\Bigl(\frac{-2i}{\pi x^3}\Bigr)
=\frac{6}{\pi x^4},$$
$$\mathcal F^{-1}[\xi^3|\xi|]=\mathcal F^{-1}[\xi|\xi|^3]
=-i\frac d{dx}\bigl(c_{1,3}|x|^{-4}\bigr)
=-i\frac6\pi(-4x^{-5})=\frac{24i}{\pi x^5}.$$
With the general coefficient
$\frac{(-i)^j}{j!}(-1)^k\bigl[\frac{t^{2k}m_j}{(2k)!}+\frac{t^{2k+1}n_j}{(2k+1)!}\bigr]$,
the coefficients of these four symbols in $\widehat u$ are
$$(j,k)=(1,1):\quad i\Bigl(\frac{t^2m_1}{2}+\frac{t^3n_1}{6}\Bigr),\qquad
(j,k)=(2,1):\quad \frac{t^2m_2}{4}+\frac{t^3n_2}{12},$$
$$(j,k)=(3,1):\quad -i\Bigl(\frac{t^2m_3}{12}+\frac{t^3n_3}{36}\Bigr),\qquad
(j,k)=(1,3):\quad i\Bigl(\frac{t^6m_1}{720}+\frac{t^7n_1}{5040}\Bigr).$$
Multiplying by the kernels above and adding yields exactly (5). $\square$

*Consistency with archive Part V.*  If $m_0=\int f$ or $n_0=\int g$ is
nonzero, the same computation with $M=1$ produces the term $(j,k)=(0,1)$:
its coefficient in $\widehat u$ is
$m_0(-t^2/2)+n_0(-t^3/6)=-(t^2m_0+\frac13t^3n_0)/2$, and
$\mathcal F^{-1}[|\xi|]=-(1/\pi)x^{-2}$, so the contribution is
$(t^2m_0+\frac13t^3n_0)/(2\pi x^2)$.  This is exactly the Part V
Theorem 4 tail $A_{1,1/2}B(t)|x|^{-2}$ with $A_{1,1/2}=1/\pi$,
$B(t)=\frac{t^2}{2}\int f+\frac{t^3}{6}\int g$ (signed $x^{-2}$).  Thus
(5) is the next term of the Part V expansion when the leading coefficient
vanishes.

---

## 7. Verification

`verify.py` (mpmath, 30 digits, fixed grids/loops; output in
`verify_output.txt`, ending with `ALL CHECKS PASSED`) checks:

* **A1** three representations of $F$: (a) definition via $C_0,S_0$,
  (b) $b\int_0^1\cos(b^2(1-u^2))du$ — agreement to $6\cdot10^{-30}$;
* **A2** $H'+2ibH=1$, $\rho'=\cos\theta$,
  $\theta'=-2b-\sin\theta/\rho$ (finite differences, residual
  $<2\cdot10^{-18}$);
* **A3** $F>0$ on $(0,\sqrt{\pi/2}]$, $C_0,S_0>0$ on $(0,30]$,
  $\theta(\sqrt{\pi/2})=-1.05883\in(-\pi/2,0)$;
* **A4** $b^3|F(b)-\frac{\sqrt\pi}{2}\cos(b^2-\frac\pi4)|\le1$ on
  $[1,30]$ (max $0.249999$; the constant $1$ of (7) is confirmed);
* **A5** the certified bound $\rho\ge0.6675>0.66$ on
  $[\sqrt{\pi/2},4]$ (grid of 277 points plus $|\rho'|\le1$) and
  $\theta'<0$ on $[\sqrt{\pi/2},30]$;
* **A6** the first six zeros: $|F(b_k)|<10^{-30}$,
  $\theta(b_k)=\frac\pi2-k\pi$ to $10^{-30}$, the bound (3),
  monotonicity, sign alternation, $F>0$ on $(0,b_1)$;
* **A7** the certified sign $F(\sqrt{3\pi/4})=-0.050599\pm0.00181<0$
  (Riemann sum with $N=2000$ and error bound $\alpha_0\cdot3\pi/(4N)$)
  and $b_1<\sqrt{3\pi/4}$;
* **A8** the nodal set: $x_1=0.435267\ldots$ for $t=2$,
  $x_1>t^2/(3\pi)$, the bound (4), positivity of $K_{1/2}(2,x)$ for
  $|x|>x_1$ and sign alternation between consecutive zeros;
* **B1** the normalisation identity
  $\int_{|x|>\eta}K_{1/2}(t,x)dx=\frac8\pi\int_0^{t/(2\sqrt\eta)}F(b)db\to1$,
  $\int_0^{40}F=\pi/8$ to $0.0015$ (tail $O(1/B)$);
* **C1–C3** Theorem 3 for Gaussian data: with $f(x)=-2xe^{-x^2}$
  ($\int f=0$, $m_1=-\sqrt\pi$, $m_2=0$, $m_3=-\frac32\sqrt\pi$),
  $\pi x^3u(t,x)/(t^2m_1)=1.0308,\,1.0075,\,1.0019,\,1.00046$ at
  $x=10,20,40,80$; $x^5(u-\text{leading})\to-1.67376\ldots
  =(2t^2m_3-t^6m_1/30)/\pi$; and for the two-datum case
  $g(x)=f(x-1)$ ($n_1=m_1$, $n_2=-2\sqrt\pi$, $n_3=-\frac92\sqrt\pi$)
  the three-term prediction of (5) matches $u(1,60)$ to relative error
  $3\cdot10^{-5}$.

---

## 8. Scope and limitations

* Proved here: Theorems 1–3 for $d=1$, $s=\frac12$, $m=0$ (and the
  $s=\frac12$ kernel only; $L_{1/2}$ is not analysed).
* Not proved: the nodal set of $L_{1/2}$; the nodal set for $d\ge2$ or
  $s\ne\frac12$; the local (oscillatory) expansion of $K_{1/2}$ as
  $x\to0$ (only the qualitative statement that the zeros accumulate at
  $0$); the moment-vanishing tail in $d\ge2$; and a tail theorem for
  $L_{1/2}$-data with vanishing mass (the same method applies).
* Two finite computer-assisted bounds (**) are used; both have margins
  larger than $10^{-1}$ against numerical error $\lesssim10^{-25}$.
* Imported inputs are listed in §1 and in `sources.md`; no numerical
  claim is used as a substitute for a proof except the two certified
  finite checks (**).
