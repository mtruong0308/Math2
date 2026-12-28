# Time-fractional Caputo spectral heat equation on an interval: exact boundary layer, sharp $L^p$ gradient threshold, one-power spatial smoothing, and Caputo/Riemann--Liouville separation

**Scope and status.** This report establishes self-contained, exact results for the one-dimensional time-fractional Caputo diffusion equation on $\Omega=(0,\pi)$ with homogeneous Dirichlet boundary conditions and zero lower terminal. The main outputs are:

1. an exact Mittag--Leffler mode solution and its positivity/contraction (Theorem 1);
2. the exact normal derivative at $x=0$ and its short-time boundary-layer asymptotics, with a limiting boundary-layer profile (Theorem 2);
3. a sharp $L^p$ gradient-concentration threshold at $p=1$, with exact leading constants for every $1\le p<\infty$ (Theorem 3);
4. an exact classification of spatial regularity: the Caputo semigroup gains exactly one power of the Dirichlet Laplacian $A=-\partial_{xx}$ and no more, together with a sharp $H^{3/2}(\mathbb R)$ threshold for the zero extension of the constant-data solution (Theorem 4 and Corollary 4.2);
5. exact large-time algebraic asymptotics and a two-term boundary-derivative expansion (Theorem 5);
6. an exact identity separating the Caputo and Riemann--Liouville solutions with the same spectral initial datum, with the $t^{\alpha-1}$ Riemann--Liouville initial layer (Theorem 6).

All operator definitions, normalizations, spaces, boundary conditions and constants are stated below. The interval is dimensionless here; on $(0,L)$, the rescaling is recorded in \S 1.4. The results are mathematical statements about the stated operators; no claim of physical replacement or literature priority is made.

---

## 1. Definitions, normalization, and function spaces

### 1.1 The spatial operator and its eigenbasis

Let $\Omega=(0,\pi)$ and let $A$ be the Dirichlet Laplacian
$$
A=-\frac{d^2}{dx^2},\qquad
D(A)=H^2(0,\pi)\cap H_0^1(0,\pi),
$$
with the realization on $L^2(0,\pi)$. Its eigenpairs are
$$
\lambda_n=n^2,\qquad \varphi_n(x)=\sin(nx),\qquad n=1,2,\dots,
$$
with $\int_0^\pi \sin(nx)\sin(mx)\,dx=\frac{\pi}{2}\delta_{nm}$. For
$u_0\in L^2(0,\pi)$ write
$$
a_n=\frac{2}{\pi}\int_0^\pi u_0(y)\sin(ny)\,dy,\qquad
u_0=\sum_{n=1}^\infty a_n\sin(nx)\quad\text{in }L^2(0,\pi),
\qquad
\sum_{n=1}^\infty |a_n|^2\frac{\pi}{2}=\|u_0\|_{L^2}^2 .
\tag{1.1}
$$
For $\gamma\ge0$, the spectral power domain is
$$
D(A^\gamma)=\Big\{u=\sum_{n\ge1}a_n\sin(nx)\in L^2(0,\pi):
\sum_{n=1}^\infty n^{4\gamma}|a_n|^2<\infty\Big\}
\tag{1.2}
$$
(the squared norm is $\frac{\pi}{2}\sum n^{4\gamma}|a_n|^2$). Thus $D(A)=H^2(0,\pi)\cap H_0^1(0,\pi)$. For $s\ge0$, $H^s(\mathbb R)$ is the standard Bessel-potential Sobolev space with norm $\|(1+\xi^2)^{s/2}\hat f\|_{L^2(\mathbb R)}$; for a function $w$ on $(0,\pi)$, its zero extension is denoted $\widetilde w(x)=w(x)$ for $x\in(0,\pi)$ and $\widetilde w(x)=0$ otherwise.

### 1.2 Time-fractional derivatives and Mittag--Leffler functions

Throughout, $t>0$ and all fractional powers $t^\alpha$, $s^\alpha$ use the positive-real (principal) branch; in Laplace transforms $s$ lies in the principal sheet $|\arg s|<\pi$ with $s^\alpha=\exp(\alpha\operatorname{Log}s)$. For $0<\alpha<1$ and $f\in AC[0,T]$, the Caputo derivative with lower terminal $0$ is
$$
{}^C D_{0+}^\alpha f(t)=\frac{1}{\Gamma(1-\alpha)}\int_0^t (t-s)^{-\alpha}f'(s)\,ds,
\qquad
\mathcal L\{{}^C D_{0+}^\alpha f\}(s)=s^\alpha \widehat f(s)-s^{\alpha-1}f(0+),
\tag{1.3}
$$
in the abscissa of convergence of $\mathcal L f$, with the convention that the second identity holds for sufficiently regular (e.g. exponentially bounded $C^1$) $f$. The Riemann--Liouville derivative is
$$
D_{0+}^\alpha f(t)=\frac{d}{dt}\,I_{0+}^{1-\alpha}f(t),
\qquad
(I_{0+}^{1-\alpha}f)(t)=\frac{1}{\Gamma(1-\alpha)}\int_0^t (t-s)^{-\alpha}f(s)\,ds,
\tag{1.4}
$$
and $\mathcal L\{D_{0+}^\alpha f\}(s)=s^\alpha\widehat f(s)-(I_{0+}^{1-\alpha}f)(0+)$. The two derivatives are related on $AC[0,T]$ by
$$
{}^C D_{0+}^\alpha f(t)=D_{0+}^\alpha f(t)-\frac{f(0+)}{\Gamma(1-\alpha)}t^{-\alpha}.
\tag{1.5}
$$
The two-parameter Mittag--Leffler functions are the entire functions
$$
E_{\alpha,\beta}(z)=\sum_{k=0}^\infty \frac{z^k}{\Gamma(\alpha k+\beta)},\qquad
E_\alpha(z):=E_{\alpha,1}(z),
\tag{1.6}
$$
with the standard convention $1/\Gamma(z)=0$ at poles $z=0,-1,-2,\dots$.

### 1.3 The boundary-value problem and its function-space formulation

We study
$$
{}^C D_{0+}^\alpha u(t,x)-\partial_{xx}u(t,x)=0,\qquad
0<t\le T,\quad x\in(0,\pi),
\tag{1.7a}
$$
with
$$
u(t,0)=u(t,\pi)=0\quad(0<t\le T),\qquad
u(0,x)=u_0(x)\quad\text{in }L^2(0,\pi).
\tag{1.7b}
$$
Equivalently ${}^C D_{0+}^\alpha u+A u=0$. For $u_0\in L^2$ the appropriate notion is the mild (Volterra) solution, defined by the spectral formula (2.1) below; it satisfies the integral equation
$$
u(t)=u_0-A\, I_{0+}^\alpha u(t),\qquad
I_{0+}^\alpha g(t)=\frac{1}{\Gamma(\alpha)}\int_0^t(t-s)^{\alpha-1}g(s)\,ds,
\tag{1.8}
$$
in $L^2$. If $u_0\in D(A)$ and the compatibility conditions permit, the strong solution satisfies (1.7a) with ${}^C D_{0+}^\alpha$ defined in $L^2$; we only use (1.7a) as a strong equation in the classical spectral cases and (1.8) in general.

The distinguished incompatible datum is
$$
u_0\equiv1\quad\text{on }(0,\pi),\qquad
a_n=\frac{4}{\pi n}\ \ (n\ \text{odd}),\qquad a_n=0\ \ (n\ \text{even}).
\tag{1.9}
$$
It is discontinuous across the Dirichlet boundary when extended by zero, so $u_0\notin H^1_0(0,\pi)$. We write $U_\alpha(t,x)$ for the solution (2.1) with $u_0\equiv1$.

### 1.4 Scaling to an arbitrary interval

On $(0,L)$ the eigenvalues are $(n\pi/L)^2$. With $y=\pi x/L$,
$\widetilde u(\tau,y)=u\big((L/\pi)^{2/\alpha}\tau,\,L y/\pi\big)$ solves the same problem on $(0,\pi)$. Thus the spectral variable is $t^\alpha\lambda_n$, which is dimensionless if $x$ has a length and $t$ has dimensions $\text{length}^{2/\alpha}$ times an appropriate coefficient. All constants below are for $(0,\pi)$; the substitution $\tau=(\pi/L)^{2/\alpha}t$ gives the corresponding constants on $(0,L)$ (in particular $t^{\alpha/2}$ scales as $L$ and normal derivatives as $L^{-1}$).

---

## 2. Classical ingredients used

We isolate the standard facts in order to keep the proofs of the new results transparent.

**Lemma 2.1 (Mittag--Leffler facts for $0<\alpha<1$).** The following hold for $0<\alpha<1$ and $x\ge0$:

1. $E_\alpha(0)=1$, $E_{\alpha,\alpha}(0)=1/\Gamma(\alpha)$, and $E_\alpha$ is entire.
2. $E_\alpha(-x)$ is completely monotone in $x\ge0$; in particular $0<E_\alpha(-x)\le1$ and there is $C_\alpha<\infty$ with
   $$
   E_\alpha(-x)\le\frac{C_\alpha}{1+x}\qquad(x\ge0).
   \tag{2.1}
   $$
3. As $x\to\infty$, for every $N\ge1$,
   $$
   E_\alpha(-x)=\sum_{k=1}^N\frac{(-1)^{k+1}}{x^k\Gamma(1-\alpha k)}+O(x^{-N-1})
   \tag{2.2}
   $$
   (with $1/\Gamma$ zero at its poles); in particular $E_\alpha(-x)=x^{-1}/\Gamma(1-\alpha)+O(x^{-2})$ and $E_{\alpha,\alpha}(-x)=O(x^{-2})$.
4. The derivative identities
   $$
   \frac{d}{dt}E_\alpha(-\lambda t^\alpha)=-\lambda t^{\alpha-1}E_{\alpha,\alpha}(-\lambda t^\alpha)
   \qquad(\lambda\in\mathbb R,\ t>0)
   \tag{2.3}
   $$
   hold.
5. For $0<\beta<1$,
   $$
   \int_0^\infty x^{\beta-1}E_\alpha(-x)\,dx
   =\frac{\Gamma(\beta)\Gamma(1-\beta)}{\Gamma(1-\alpha\beta)}.
   \tag{2.4}
   $$
6. For $x>0$ and $0<\alpha<1$, the Stieltjes-type representation
   $$
   E_\alpha(-x)=\frac{\sin(\pi\alpha)}{\pi\alpha}\int_0^\infty
   \frac{x\,e^{-t^{1/\alpha}}}{t^2+2xt\cos(\pi\alpha)+x^2}\,dt
   \tag{2.5}
   $$
   holds.

*Proof sketch.* Items 1 and 4 follow from the power series (1.6) and termwise differentiation (for (2.3), shift the summation index). Item 2 is the classical complete-monotonicity theorem for $E_\alpha(-x)$ (equivalently, $E_\alpha(-x)$ is a Laplace transform, see Lemma 2.2); $xE_\alpha(-x)$ tends to the finite positive limit $1/\Gamma(1-\alpha)$ by (2.2), so (2.1) follows from continuity on $[0,\infty)$. Item 3 is the classical Mittag--Leffler asymptotic expansion. Item 5 is the classical Mellin transform formula; it follows, for example, from (2.5) after the substitutions $x=tu$ and $r=t^{1/\alpha}$ and the elementary beta integral. Item 6 is obtained from the Hankel contour formula for $E_\alpha$ and deformation to the two sides of the negative real axis. $\square$

**Lemma 2.2 (Mittag--Leffler density).** For every $0<\alpha<1$ there is a probability density $p_\alpha(s)\ge0$ on $(0,\infty)$ such that for all $\lambda\ge0$ and $t>0$
$$
E_\alpha(-\lambda t^\alpha)=\int_0^\infty e^{-\lambda t^\alpha s}\,p_\alpha(s)\,ds
=\int_0^\infty e^{-\lambda r}\,t^{-\alpha}p_\alpha(r/t^\alpha)\,dr.
\tag{2.6}
$$
Moreover:
* $p_\alpha(s)$ is bounded near $0$ with $p_\alpha(0+)=1/\Gamma(1-\alpha)$;
* all positive moments are finite:
  $$
  \int_0^\infty s^m p_\alpha(s)\,ds=\frac{m!}{\Gamma(\alpha m+1)},\qquad m=0,1,2,\dots;
  \tag{2.7}
  $$
* for every $c>0$ and every $N\ge1$,
  $$
  \int_0^\infty s^{-1/2}e^{-c y^2/s}p_\alpha(s)\,ds\le C_{c,N}(1+y)^{-2N},
  \qquad y\ge0.
  \tag{2.8}
  $$

*Proof sketch.* This is the one-parameter Mittag--Leffler density, uniquely characterized by its Laplace transform $E_\alpha(-\lambda)$; equivalently, it is the law at time $1$ of the inverse $\alpha$-stable subordinator (Laplace exponent $\lambda^\alpha$). At $\alpha=\frac12$, for example, $p_{1/2}(s)=\pi^{-1/2}e^{-s^2/4}$ (half-normal) is the inverse-subordinator density, whereas $(2\sqrt\pi)^{-1}s^{-3/2}e^{-1/(4s)}$ is the density of the $\frac12$-stable subordinator itself (Laplace transform $e^{-\sqrt\lambda}$), not of its inverse. Existence and complete monotonicity follow from Pollard's theorem; (2.7) comes from the Taylor series of $E_\alpha(-\lambda)$ at $\lambda=0$; and the small-$s$ value $p_\alpha(0+)=1/\Gamma(1-\alpha)$ requires Pollard's density asymptotics or a Tauberian theorem, not Abelian comparison alone. For (2.8), use $e^{-c y^2/s}\le C_N(s/y^2)^N$ for $y>0$ and the finiteness of $\int s^{N-1/2}p_\alpha(s)\,ds$ (boundedness near $0$ and (2.7) for the integer moment above $N-\frac12$). $\square$

**Lemma 2.3 (Heat equation on $(0,L)$ and its boundary layer).** Let $h_L(s,y)$ solve the classical heat equation $\partial_s h=\partial_{yy}h$ on $(0,L)$ with $h_L(s,0)=h_L(s,L)=0$ and $h_L(0,y)=1$ on $(0,L)$. Then:
1. the method-of-images formula
   $$
   h_L(s,y)=\sum_{k\in\mathbb Z}(-1)^k\operatorname{erf}\!\Big(\frac{y-kL}{2\sqrt s}\Big),
   \qquad
   \partial_y h_L(s,y)=\frac{1}{\sqrt{\pi s}}\sum_{k\in\mathbb Z}(-1)^k e^{-(y-kL)^2/(4s)}
   \tag{2.9}
   $$
   holds for $s>0$, $0<y<L$;
2. as $L\to\infty$, for each fixed $s>0,y\ge0$,
   $$
   h_L(s,y)\to\operatorname{erf}\!\Big(\frac{y}{2\sqrt s}\Big),\qquad
   \partial_y h_L(s,y)\to\frac{1}{\sqrt{\pi s}}e^{-y^2/(4s)};
   \tag{2.10}
   $$
3. there is an absolute constant $C>0$ such that for all $L,s>0$ and $0\le y\le L/2$,
   $$
   \big|\partial_y h_L(s,y)\big|\le C s^{-1/2}e^{-y^2/(4s)}.
   \tag{2.11}
   $$

*Proof sketch.* Formula (2.9) follows by integrating the Dirichlet heat kernel against the initial datum $1$ (equivalently, odd $2L$-periodic extension). The limit (2.10) is immediate from the $k=0$ term. For (2.11), if $L\ge\sqrt s$ use $|y-kL|\ge (|k|-\frac12)L\ge \frac{|k|-1/2}{1}\sqrt s$ and
$\sum_{k\ge1}e^{-(k-1/2)^2 L^2/(4s)}\le C e^{-L^2/(16s)}\le C e^{-y^2/(4s)}$; if $L<\sqrt s$, use the eigenfunction series
$\partial_y h_L(s,y)=\sum_{m\ \mathrm{odd}}\frac{4}{L}e^{-m^2\pi^2s/L^2}\cos(m\pi y/L)$ and $e^{-y^2/(4s)}\ge e^{-1/16}$; with $u=s/L^2>1$, $\frac{4}{L}e^{-\pi^2s/L^2}=4\sqrt u\,s^{-1/2}e^{-\pi^2 u}\le Cs^{-1/2}$ absorbs the $1/L$ factor. $\square$

**Lemma 2.4 (Euler--Maclaurin with remainder).** Let $f\in C^4[0,\infty)$ satisfy $f^{(j)}\in L^1(0,\infty)$ for $0\le j\le4$ and $f^{(j)}(\infty)=0$. Then for $0<\delta\le1$,
$$
\sum_{n=1}^\infty f(n\delta)=\frac{1}{\delta}\int_0^\infty f(u)\,du-\frac{f(0)}{2}+O(\delta),
\tag{2.12}
$$
where the $O(\delta)$ constant is $-\frac{\delta}{12}f'(0)$, bounded in absolute value by $\frac{\delta}{12}|f'(0)|\le\frac{\delta}{12}\int_0^\infty|f''(u)|\,du$, plus standard integrable remainder terms. Consequently, for even $f$ ($f'(0)=0$),
$$
\sum_{\substack{n\ge1\\ n\ \mathrm{odd}}} f(n\delta)
=\frac{1}{2\delta}\int_0^\infty f(u)\,du+O(\delta^3).
\tag{2.13}
$$

*Proof.* Standard Euler--Maclaurin applied to $n\ge1$ and to the even subsequence $n=2m$; subtracting removes the endpoint constant and leaves $+\frac{\delta}{12}f'(0)+O(\delta^3)$ (the $\delta f'(0)$ terms add: $-\frac{\delta}{12}f'(0)$ for $n\ge1$ and $-\frac{2\delta}{12}f'(0)$ for $n=2m$), which vanishes for even $f$ (then also $f'''(0)=0$). $\square$

---

## 3. Main results

### Theorem 1 (Exact spectral solution, positivity, and initial limit)

Let $0<\alpha<1$ and $u_0\in L^2(0,\pi)$ with coefficients $a_n$ as in (1.1). Define, for $t>0$,
$$
u_\alpha(t,x)=\sum_{n=1}^\infty a_n E_\alpha(-n^2 t^\alpha)\sin(nx).
\tag{3.1}
$$
Then:
1. the series (3.1) converges in $L^2(0,\pi)$ for every $t\ge0$ and in $D(A)$ for every $t>0$; it defines the unique mild solution of (1.7) in the sense of (1.8). If $u_0\in D(A^m)$ and compatibility holds so that the Caputo derivative is defined, (3.1) solves (1.7a) mode by mode;
2. $u_\alpha(t)\to u_0$ in $L^2(0,\pi)$ as $t\downarrow0$;
3. if $u_0\ge0$ a.e., then $u_\alpha(t,x)\ge0$ a.e. for every $t>0$; if in addition $u_0\not\equiv0$, then $u_\alpha(t,x)>0$ on $(0,\pi)$ for every $t>0$.
4. For $u_0\equiv1$, writing $U_\alpha(t,x)$, one has $0<U_\alpha(t,x)<1$ on $(0,\pi)$ and $U_\alpha(t,x)\to1$ for every fixed $x\in(0,\pi)$ as $t\downarrow0$.

*Proof.* By (2.1), $|E_\alpha(-n^2t^\alpha)|\le C/(1+n^2t^\alpha)$; in particular the factors are bounded by $1$ and, for fixed $t>0$, $n^2|E_\alpha(-n^2t^\alpha)|\le C/t^\alpha$. Hence (3.1) converges in $L^2$ and $\|A u_\alpha(t)\|_{L^2}\le Ct^{-\alpha}\|u_0\|_{L^2}$, proving $u_\alpha(t)\in D(A)$. The mild identity for each mode,
$$
E_\alpha(-\lambda t^\alpha)=1-\lambda\, I_{0+}^\alpha\big(E_\alpha(-\lambda s^\alpha)\big)(t),
\tag{3.2}
$$
follows by taking Laplace transforms using $\mathcal L\{E_\alpha(-\lambda t^\alpha)\}=s^{\alpha-1}/(s^\alpha+\lambda)$ \cite{podlubny1999,gorenflo2014}; multiplying by $a_n$, summing in $L^2$, and using boundedness of $A$ on the range gives (1.8). Uniqueness is the standard uniqueness of the Volterra equation with sectorial $A$ \cite{kubica2020}. Since $E_\alpha(-n^2t^\alpha)\to1$, termwise dominated convergence in $L^2$ gives $u_\alpha(t)\to u_0$ as $t\to0$.

For positivity, combine (2.6) with the classical heat semigroup: for $\lambda_n=n^2$,
$$
E_\alpha(-n^2t^\alpha)=\int_0^\infty e^{-n^2 t^\alpha s}p_\alpha(s)\,ds,
$$
so
$$
u_\alpha(t,x)=\int_0^\infty \big(e^{-t^\alpha sA}u_0\big)(x)\,p_\alpha(s)\,ds,
\tag{3.3}
$$
where $e^{-sA}$ is the Dirichlet heat semigroup. Since $e^{-sA}$ is positivity preserving and strictly positive on $(0,\pi)$ for $s>0$, (3.3) yields item 3. For $u_0\equiv1$ we have $0\le e^{-sA}1\le1$ and $e^{-sA}1\to0$ at the endpoints, giving $0\le U_\alpha\le1$; strict positivity follows from the strong maximum principle for the heat semigroup, and for fixed $x\in(0,\pi)$, $e^{-t^\alpha sA}1\to1$ dominatedly as $t\to0$ because $e^{-t^\alpha sA}1\to1$ for every fixed $s>0$ and $p_\alpha$ is a probability density. $\square$

### Theorem 2 (Exact boundary derivative and boundary-layer profile)

Let $0<\alpha<1$ and let $U_\alpha$ be the solution (3.1) with constant initial datum $u_0\equiv1$. Then for every $t>0$:
1. $U_\alpha(t,\cdot)\in C^\infty(0,\pi)\cap C^1[0,\pi]$, $U_\alpha(t,0)=U_\alpha(t,\pi)=0$, and the normal derivatives exist with the exact series
   $$
   \partial_x U_\alpha(t,0+)=\frac{4}{\pi}\sum_{\substack{n\ge1\\ n\ \mathrm{odd}}}E_\alpha(-n^2t^\alpha),
   \qquad
   \partial_x U_\alpha(t,\pi-)=-\partial_xU_\alpha(t,0+).
   \tag{3.4}
   $$
2. Moreover,
   $$
   \lim_{t\downarrow0}t^{\alpha/2}\partial_xU_\alpha(t,0+)
   =\frac{1}{\Gamma(1-\alpha/2)}.
   \tag{3.5}
   $$
3. Define the boundary-layer profile and its derivative by
   $$
   F_\alpha(y)=\int_0^\infty \operatorname{erf}\!\Big(\frac{y}{2\sqrt s}\Big)p_\alpha(s)\,ds,\qquad
   G_\alpha(y)=\frac{1}{\sqrt\pi}\int_0^\infty s^{-1/2}e^{-y^2/(4s)}p_\alpha(s)\,ds,
   \quad y\ge0.
   \tag{3.6}
   $$
   Then $F_\alpha(0)=0$, $F_\alpha(\infty)=1$, $F_\alpha'=G_\alpha$, and for each fixed $y\ge0$,
   $$
   \lim_{t\downarrow0} U_\alpha(t,t^{\alpha/2}y)=F_\alpha(y),\qquad
   \lim_{t\downarrow0}t^{\alpha/2}\partial_xU_\alpha(t,t^{\alpha/2}y)=G_\alpha(y).
   \tag{3.7}
   $$
   Equivalently, by Fourier inversion,
   $$
   G_\alpha(y)=\frac{2}{\pi}\int_0^\infty E_\alpha(-u^2)\cos(uy)\,du,
   \qquad
   F_\alpha(y)=\frac{2}{\pi}\int_0^\infty E_\alpha(-u^2)\frac{\sin(uy)}{u}\,du,
   \tag{3.8}
   $$
   and in particular
   $$
   G_\alpha(0)=\frac{1}{\Gamma(1-\alpha/2)},\qquad \int_0^\infty G_\alpha(y)\,dy=1.
   \tag{3.9}
   $$

*Proof.* For the constant datum, $a_n=4/(\pi n)$ for odd $n$. Since $E_\alpha(-n^2t^\alpha)\le C/(1+n^2t^\alpha)$, the differentiated sine series has coefficients $n a_nE=O(1/n^2)$ for odd $n$ and converges absolutely and uniformly on $[0,\pi]$; hence termwise differentiation is valid and gives (3.4). Symmetry $U_\alpha(t,\pi-x)=U_\alpha(t,x)$ gives the value at $\pi$.

For (3.5), put $\delta=t^{\alpha/2}$ and $f(u)=E_\alpha(-u^2)$. Then (3.4) is $(4/\pi)\sum_{n\ \mathrm{odd}}f(n\delta)$. By Lemma 2.4 and the Mellin formula (2.4) with $\beta=\frac12$,
$$
\int_0^\infty f(u)\,du=\int_0^\infty E_\alpha(-u^2)\,du
=\frac12\int_0^\infty x^{-1/2}E_\alpha(-x)\,dx
=\frac{\pi}{2\Gamma(1-\alpha/2)}.
\tag{3.10}
$$
Therefore
$$
\partial_xU_\alpha(t,0+)=\frac{4}{\pi}\left(\frac{1}{2\delta}\frac{\pi}{2\Gamma(1-\alpha/2)}+O(\delta^3)\right)
=\frac{t^{-\alpha/2}}{\Gamma(1-\alpha/2)}+O(t^{3\alpha/2}),
\tag{3.11}
$$
which proves (3.5).

For the profile, use (3.3) with the heat solution $H(s,x)=h_\pi(s,x)$ of Lemma 2.3. Set $h_t(s,y):=h_\pi(t^\alpha s,t^{\alpha/2}y)$; this is the heat solution with initial $1$ on $(0,\pi/t^{\alpha/2})$. Since $t^\alpha s$ has the same role as the time variable,
$$
U_\alpha(t,t^{\alpha/2}y)=\int_0^\infty h_\pi(t^\alpha s,t^{\alpha/2}y)p_\alpha(s)\,ds.
\tag{3.12}
$$
For fixed $s>0,y\ge0$, $h_\pi(t^\alpha s,t^{\alpha/2}y)\to\operatorname{erf}(y/(2\sqrt s))$ by (2.10) (with the domain length $L_\pi=\pi/t^{\alpha/2}\to\infty$ after scaling), and the bound $0\le h\le1$ permits dominated convergence, giving the first limit in (3.7). Differentiating (3.3) (justified by (2.11) and integrability of $s^{-1/2}p_\alpha$ from (2.8)) gives
$$
\partial_x U_\alpha(t,t^{\alpha/2}y)
=\frac{1}{t^{\alpha/2}}\int_0^\infty \partial_y h_t(s,y)\,p_\alpha(s)\,ds;
\tag{3.13}
$$
by (2.10), the scaled derivative tends to $G_\alpha(y)$. Formula (3.8) follows from $E_\alpha(-u^2)=\int_0^\infty e^{-u^2s}p_\alpha(s)\,ds$ and
$\int_0^\infty e^{-u^2s}\cos(uy)\,du=\frac{\sqrt\pi}{2\sqrt s}e^{-y^2/(4s)}$; the sine formula follows by integrating in $y$. Finally $G_\alpha(0)=(2/\pi)\int_0^\infty E_\alpha(-u^2)\,du=1/\Gamma(1-\alpha/2)$ by (3.10), and $\int_0^\infty G_\alpha=F_\alpha(\infty)-F_\alpha(0)=1$. $\square$

### Theorem 3 (Sharp $L^p$ boundary-gradient threshold)

Let $0<\alpha<1$ and let $U_\alpha$ be the constant-data solution of Theorem 2. For every $1\le p<\infty$, the gradient $\partial_xU_\alpha(t,\cdot)$ belongs to $L^p(0,\pi)$ for $t>0$, and
$$
\lim_{t\downarrow0}\ t^{\frac{\alpha(p-1)}{2p}}\,
\big\|\partial_xU_\alpha(t,\cdot)\big\|_{L^p(0,\pi)}
=\left(2\int_0^\infty G_\alpha(y)^p\,dy\right)^{1/p}.
\tag{3.14}
$$
In particular:
* for $p=1$, the left side is independent of the factor and
  $$
  \lim_{t\downarrow0}\|\partial_xU_\alpha(t,\cdot)\|_{L^1(0,\pi)}=2;
  \tag{3.15}
  $$
* for every $p>1$,
  $$
  \big\|\partial_xU_\alpha(t,\cdot)\big\|_{L^p(0,\pi)}
  \sim \left(2\int_0^\infty G_\alpha(y)^p\,dy\right)^{1/p}
  t^{-\frac{\alpha(p-1)}{2p}}\qquad(t\downarrow0),
  \tag{3.16}
  $$
  so the threshold $p=1$ is exact: the gradient is uniformly bounded in $L^1$ but unbounded in every $L^p$, $p>1$.
* for $p=2$,
  $$
  \lim_{t\downarrow0}t^{\alpha/4}\|\partial_xU_\alpha(t,\cdot)\|_{L^2(0,\pi)}
  =2\sqrt{\frac{I_{2,\alpha}}{\pi}},\qquad
  I_{2,\alpha}:=\int_0^\infty E_\alpha(-u^2)^2\,du.
  \tag{3.17}
  $$

*Proof.* Put $\delta=t^{\alpha/2}$ and $L=\pi/\delta$. Define
$$
q_t(y)=\delta\,\partial_xU_\alpha(t,\delta y),\qquad 0\le y\le L.
\tag{3.18}
$$
From (3.4) and symmetry,
$$
q_t(y)=\frac{4\delta}{\pi}\sum_{\substack{n\ge1\\ n\ \mathrm{odd}}}E_\alpha(-(n\delta)^2)\cos(n\delta y)=-\ q_t(L-y).
\tag{3.19}
$$
Hence
$$
\|\partial_xU_\alpha(t,\cdot)\|_{L^p(0,\pi)}^p
=\int_0^L |\delta^{-1}q_t(y)|^p\,\delta\,dy
=2\delta^{1-p}\int_0^{L/2}|q_t(y)|^p\,dy.
\tag{3.20}
$$
Multiplying by $t^{\alpha(p-1)/2}=\delta^{p-1}$ gives the exact identity
$$
t^{\frac{\alpha(p-1)}{2p}}\|\partial_xU_\alpha(t,\cdot)\|_{L^p(0,\pi)}
=\left(2\int_0^{L/2}|q_t(y)|^p\,dy\right)^{1/p}.
\tag{3.21}
$$
It remains to pass to the limit. By the scaling of (3.12) and (3.13),
$$
q_t(y)=\int_0^\infty \partial_y h_{L}(s,y)\,p_\alpha(s)\,ds,\qquad 0\le y\le L/2,
\tag{3.22}
$$
where $h_L$ is the heat solution of Lemma 2.3 (here the factor $t^{-\alpha/2}$ in (3.13) is exactly cancelled by $\delta$). By (2.11),
$$
|q_t(y)|\le C\int_0^\infty s^{-1/2}e^{-y^2/(4s)}p_\alpha(s)\,ds=C G_\alpha(y).
\tag{3.23}
$$
By (2.8), $G_\alpha\in L^p(0,\infty)$ for every finite $p$. For each fixed $y\ge0$, (2.10) gives $q_t(y)\to G_\alpha(y)$ as $t\downarrow0$. Dominated convergence on $(0,L/2)$ (extend $q_t$ by $0$ for $y>L/2$) yields
$$
\int_0^{L/2}|q_t(y)|^p\,dy\longrightarrow\int_0^\infty G_\alpha(y)^p\,dy,
\tag{3.24}
$$
which proves (3.14). Formula (3.15) uses $\int G_\alpha=1$ from (3.9). Formula (3.17) follows from (3.14) with $p=2$ and the cosine Plancherel identity: with $G_\alpha=\sqrt{2/\pi}\,\mathcal C(E_\alpha(-\cdot^2))$, where $\mathcal C f(y)=\sqrt{2/\pi}\int_0^\infty f(u)\cos(uy)\,du$ is the unitary cosine transform on $L^2(0,\infty)$,
$$
2\int_0^\infty G_\alpha(y)^2\,dy
=\frac{4}{\pi}\int_0^\infty E_\alpha(-u^2)^2\,du=\frac{4}{\pi}I_{2,\alpha}.
\tag{3.25}
$$
This also agrees with the direct spectral Parseval identity
$\|\partial_xU_\alpha(t,\cdot)\|_{L^2}^2=\frac{8}{\pi}\sum_{n\ \mathrm{odd}}E_\alpha(-n^2t^\alpha)^2$. $\square$

**Remark 3.1 (Weak-$L^1$ concentration).** From (3.18)--(3.19), the locally uniform convergence $q_t\to G_\alpha$ on $[0,\infty)$ (from (3.22) and (2.11) by dominated convergence) and the strict decrease of $G_\alpha$ (from (3.6)), one also obtains the distributional scaling of the boundary layer: for any regular value $\lambda>0$ of $G_\alpha$ (so that $\operatorname{meas}\{G_\alpha=\lambda\}=0$),
$$
\operatorname{meas}\{x\in(0,\pi):|\partial_xU_\alpha(t,x)|>t^{-\alpha/2}\lambda\}
\sim 2\,t^{\alpha/2}\,\operatorname{meas}\{y>0:G_\alpha(y)>\lambda\}
\qquad(t\downarrow0).
$$
Thus the $L^1$ norm tends to the finite value $2$ while the gradient concentrates on the boundary layer of width $O(t^{\alpha/2})$; all $L^p$ norms, $p>1$, diverge at the exact rate (3.16).

### Theorem 4 (Exact one-power smoothing and the $H^{3/2}$ threshold)

Let $0<\alpha<1$, fix $t>0$, and let $S_\alpha(t)=E_\alpha(-t^\alpha A)$ be the spectral solution operator (3.1).

1. $S_\alpha(t)$ maps $L^2(0,\pi)$ boundedly into $D(A)=H^2(0,\pi)\cap H_0^1(0,\pi)$:
   $$
   \|A S_\alpha(t)u_0\|_{L^2}\le \frac{C_\alpha}{t^\alpha}\|u_0\|_{L^2},
   \qquad
   A S_\alpha(t)u_0=\sum_{n\ge1} n^2 a_n E_\alpha(-n^2t^\alpha)\sin(nx).
   \tag{3.26}
   $$
2. For every $\gamma\ge0$ and fixed $t>0$,
   $$
   u_0\in D(A^\gamma)\quad\Longleftrightarrow\quad u_\alpha(t)\in D(A^{1+\gamma}).
   \tag{3.27}
   $$
   More precisely, there exist constants $0<c_{\alpha,t}\le C_{\alpha,t}<\infty$, depending only on $\alpha,t$ (and $\pi$), such that
   $$
   c_{\alpha,t}\|A^\gamma u_0\|_{L^2}\le \|A^{1+\gamma}u_\alpha(t)\|_{L^2}
   \le C_{\alpha,t}\|A^\gamma u_0\|_{L^2}.
   \tag{3.28}
   $$
   Thus the Caputo spectral flow gains exactly one power of $A$ (two spatial derivatives) and no more.
3. For every $u_0\in L^2(0,\pi)$ and $t>0$, $u_\alpha(t,\cdot)\in C^1[0,\pi]$ with $u_\alpha(t,0)=u_\alpha(t,\pi)=0$, and
   $$
   \partial_xu_\alpha(t,0+)=\sum_{n=1}^\infty n\,a_n E_\alpha(-n^2t^\alpha),
   \qquad
   \partial_xu_\alpha(t,\pi-)=\sum_{n=1}^\infty (-1)^n n\,a_n E_\alpha(-n^2t^\alpha),
   \tag{3.29}
   $$
   both series converging absolutely. Let $\widetilde u_\alpha(t)$ be the zero extension of $u_\alpha(t)$ from $(0,\pi)$ to $\mathbb R$. If $\partial_xu_\alpha(t,0+)=\partial_xu_\alpha(t,\pi-)=0$, then $\widetilde u_\alpha(t)\in H^{3/2}(\mathbb R)$. Otherwise,
   $$
   \widetilde u_\alpha(t)\in H^\sigma(\mathbb R)\quad\text{for all }\sigma<\tfrac32,
   \qquad
   \widetilde u_\alpha(t)\notin H^{3/2}(\mathbb R).
   \tag{3.30}
   $$

*Proof.* (1) By (2.1) (or the fact $\sup_{x>0}xE_\alpha(-x)<\infty$), for $x=t^\alpha n^2$,
$n^2E_\alpha(-t^\alpha n^2)\le C_\alpha/t^\alpha$. This gives (3.26). (2) In spectral coordinates,
$$
\|A^{1+\gamma}u_\alpha(t)\|_{L^2}^2
=\frac{\pi}{2}\sum_{n=1}^\infty n^{4+4\gamma}|a_n|^2E_\alpha(-n^2t^\alpha)^2,
\qquad
\|A^\gamma u_0\|_{L^2}^2=\frac{\pi}{2}\sum_{n=1}^\infty n^{4\gamma}|a_n|^2.
$$
The ratio of corresponding terms is $\big(n^2E_\alpha(-n^2t^\alpha)\big)^2$. For $n\ge1$, the argument $x=t^\alpha n^2$ lies in $[t^\alpha,\infty)$. By (2.1) and the asymptotic $E_\alpha(-x)\sim1/(x\Gamma(1-\alpha))$, the continuous positive function $x\mapsto xE_\alpha(-x)$ satisfies
$$
0<\inf_{x\ge t^\alpha}xE_\alpha(-x)\le\sup_{x\ge t^\alpha}xE_\alpha(-x)<\infty.
$$
This proves (3.28) and (3.27). (3) The series in (3.29) is absolutely convergent because $|n a_nE_\alpha(-n^2t^\alpha)|\le C_\alpha|a_n|/(nt^\alpha)$ and $(a_n)\in\ell^2$. Uniform convergence gives $C^1$ regularity on the closed interval and the boundary derivatives. For the zero extension, write $\widetilde w=\widetilde u_\alpha(t)$. Since $u_\alpha(t)\in D(A)\subset H^2(0,\pi)$ and $u_\alpha(t,0)=u_\alpha(t,\pi)=0$, $\widetilde w\in H^1(\mathbb R)$, and distributionally
$$
\widetilde w''=(\partial_{xx}u_\alpha(t))\,\mathbf 1_{(0,\pi)}
+d_0\,\delta_0-d_\pi\,\delta_\pi,
\qquad d_0=\partial_xu_\alpha(t,0+),\quad d_\pi=\partial_xu_\alpha(t,\pi-).
\tag{3.31}
$$
If $d_0=d_\pi=0$, then $\widetilde w''\in L^2(\mathbb R)$, hence $\widetilde w\in H^2(\mathbb R)\subset H^{3/2}(\mathbb R)$. If $(d_0,d_\pi)\ne(0,0)$, taking Fourier transforms in (3.31) shows
$$
\xi^2\widehat{\widetilde w}(\xi)=-\widehat{w_0}(\xi)-d_0+d_\pi e^{-i\pi\xi},
\qquad w_0=(\partial_{xx}u_\alpha(t))\mathbf 1_{(0,\pi)}\in L^2(\mathbb R).
\tag{3.32}
$$
The boundary factor $d_0-d_\pi e^{-i\pi\xi}$ does not vanish identically; hence $|\widehat{\widetilde w}(\xi)|\sim c/\xi^2$ along high frequencies in an $L^2$-average sense, and
$$
\|\widetilde w\|_{H^\sigma}^2\asymp\int_{\mathbb R}(1+\xi^2)^\sigma|\widehat{\widetilde w}(\xi)|^2\,d\xi
$$
converges for $\sigma<\frac32$ and diverges at $\sigma=\frac32$. This proves (3.30). $\square$

**Corollary 4.1 (Sharp $A$-power threshold for constant data).** For $u_0\equiv1$ and every fixed $t>0$,
$$
U_\alpha(t)\in D(A^\beta)\quad\Longleftrightarrow\quad \beta<\frac54
\qquad(\beta\ge0).
\tag{3.33}
$$
In particular $U_\alpha(t)\in D(A^{1+\gamma})$ exactly for $\gamma<\frac14$ and $U_\alpha(t)\notin D(A^{5/4})$.

*Proof.* For $u_0\equiv1$, $a_n=4/(\pi n)$ on odd $n$, so
$\|A^\gamma u_0\|_{L^2}^2=\frac{\pi}{2}\frac{16}{\pi^2}\sum_{n\ \mathrm{odd}}n^{4\gamma-2}<\infty$ iff $4\gamma-2<-1$, i.e. $\gamma<\frac14$. Theorem 4(2) with $1+\gamma=\beta$ gives (3.33). $\square$

**Corollary 4.2 (Sharp $H^{3/2}$ extension threshold for constant data).** For $u_0\equiv1$ and every $t>0$, the zero extension $\widetilde U_\alpha(t)$ of $U_\alpha(t)$ belongs to $H^\sigma(\mathbb R)$ for all $\sigma<\frac32$ and fails to belong to $H^{3/2}(\mathbb R)$. Indeed, by (3.4) and $E_\alpha(-n^2t^\alpha)>0$,
$$
\partial_xU_\alpha(t,0+)=\frac{4}{\pi}\sum_{n\ \mathrm{odd}}E_\alpha(-n^2t^\alpha)>0,
\qquad
\partial_xU_\alpha(t,\pi-)=- \partial_xU_\alpha(t,0+)\ne0,
\tag{3.34}
$$
so Theorem 4(3) applies with both boundary derivatives nonzero.

**Remark 4.3 (Order threshold $\alpha=1$).** The algebraic decay $E_\alpha(-x)\sim x^{-1}/\Gamma(1-\alpha)$ is specific to $0<\alpha<1$. At $\alpha=1$, $E_1(-n^2t)=e^{-n^2t}$ decays exponentially in $n$, so the classical heat semigroup maps every $u_0\in L^2$ into every $D(A^\beta)$, $\beta\ge0$. This does not imply that the zero extension lies in $H^{3/2}(\mathbb R)$ for all compatible data: $u_0=\sin x$ belongs to every $D(A^\beta)$, but $u(t)=e^{-t}\sin x$ has $\partial_xu(t,0+)=e^{-t}\ne0$, so its zero extension is not in $H^{3/2}(\mathbb R)$ for any $t>0$. The correct $H^{3/2}$ condition is the boundary-derivative criterion of Theorem 4(3). Thus $\alpha=1$ is a genuine sharp threshold for the one-power smoothing phenomenon in Theorem 4. As $\alpha\uparrow1$, the lower multiplier bound in (3.28) degenerates toward $0$ because the large-$x$ tail satisfies $xE_\alpha(-x)\to1/\Gamma(1-\alpha)\to0$ (indeed $\Gamma(1-\alpha)\to+\infty$); the upper bound does not require this divergent tail.

### Theorem 5 (Exact large-time algebraic asymptotics)

Fix $0<\alpha<1$. Let $u_\alpha$ be the solution (3.1) with $u_0\in L^2(0,\pi)$, $a_n$ as in (1.1).

1. For every $t\ge1$,
   $$
   \left\|u_\alpha(t)-\frac{t^{-\alpha}}{\Gamma(1-\alpha)}A^{-1}u_0\right\|_{L^2(0,\pi)}
   \le C_\alpha\,t^{-2\alpha}\|u_0\|_{L^2(0,\pi)}.
   \tag{3.35}
   $$
   The leading coefficient is exact:
   $$
   \lim_{t\to\infty}t^\alpha u_\alpha(t)
   =\frac{1}{\Gamma(1-\alpha)}A^{-1}u_0\qquad\text{in }L^2(0,\pi).
   \tag{3.36}
   $$
2. The boundary normal derivative satisfies, for $t\ge1$ (with the series from (3.29)),
   $$
   \partial_xu_\alpha(t,0+)
   =\frac{t^{-\alpha}}{\Gamma(1-\alpha)}\sum_{n=1}^\infty\frac{a_n}{n}
   +O_\alpha\!\left(t^{-2\alpha}\|u_0\|_{L^2}\right)\qquad(t\to\infty).
   \tag{3.37}
   $$
   If $u_0\in L^1(0,\pi)\cap L^2(0,\pi)$, then
   $\sum_{n\ge1}a_n/n=\frac1\pi\int_0^\pi(\pi-y)u_0(y)\,dy$.
3. For the constant datum $u_0\equiv1$,
   $$
   \partial_xU_\alpha(t,0+)
   =\frac{\pi}{2\Gamma(1-\alpha)}\,t^{-\alpha}
   -\frac{\pi^3}{24\Gamma(1-2\alpha)}\,t^{-2\alpha}
   +O_\alpha(t^{-3\alpha})\qquad(t\to\infty),
   \tag{3.38}
   $$
   where $1/\Gamma(1-2\alpha)=0$ when $\alpha=\frac12$. In particular
   $$
   \lim_{t\to\infty}t^\alpha\partial_xU_\alpha(t,0+)
   =\frac{\pi}{2\Gamma(1-\alpha)}.
   \tag{3.39}
   $$

*Proof.* By (2.2) with $N=2$, for $x\ge1$ (with a constant enlarged if necessary on a compact subinterval),
$$
E_\alpha(-x)-\frac{1}{x\Gamma(1-\alpha)}
=\frac{-1}{\Gamma(1-2\alpha)}\frac{1}{x^2}+O(x^{-3}).
\tag{3.40}
$$
For $t\ge1$ and $n\ge1$, $x=n^2t^\alpha\ge1$, so the difference $r_t(n):=E_\alpha(-n^2t^\alpha)-t^{-\alpha}/(\Gamma(1-\alpha)n^2)$ satisfies $|r_t(n)|\le C_\alpha t^{-2\alpha}n^{-4}$. Therefore
$$
\|u_\alpha(t)-t^{-\alpha}\Gamma(1-\alpha)^{-1}A^{-1}u_0\|_{L^2}^2
=\frac{\pi}{2}\sum_{n\ge1}|a_n|^2r_t(n)^2
\le C_\alpha t^{-4\alpha}\sum_{n\ge1}|a_n|^2
\le C_\alpha' t^{-4\alpha}\|u_0\|_{L^2}^2,
$$
which is (3.35). For (3.37), use (3.29) and estimate the remainder in the same way:
$$
\left|n a_n r_t(n)\right|\le C_\alpha |a_n|t^{-2\alpha}n^{-3},
$$
whose sum is bounded by $C_\alpha t^{-2\alpha}\|(a_n)\|_{\ell^2}(\sum n^{-6})^{1/2}$. If $u_0\in L^1$, the Fourier coefficient identity gives
$\sum_{n\ge1}a_n/n=\int_0^\pi \frac{\pi-y}{\pi}u_0(y)\,dy$ (since $u_0=\sum a_n\sin ny$ and $\int_0^\pi(\pi-y)\sin(ny)\,dy=\pi/n$). For constant data, $a_n=4/(\pi n)$ on odd $n$, and summing (3.40) over odd $n$ yields
$$
\partial_xU_\alpha(t,0+)
=\frac{4}{\pi}\sum_{n\ \mathrm{odd}}
\left[\frac{t^{-\alpha}}{\Gamma(1-\alpha)n^2}
-\frac{t^{-2\alpha}}{\Gamma(1-2\alpha)n^4}
+O(t^{-3\alpha}n^{-6})\right].
$$
Using $\sum_{n\ \mathrm{odd}}n^{-2}=\pi^2/8$ and $\sum_{n\ \mathrm{odd}}n^{-4}=\pi^4/96$ gives (3.38). $\square$

### Theorem 6 (Caputo versus Riemann--Liouville: exact identity and initial layer)

Fix $0<\alpha<1$ and $u_0\in L^2(0,\pi)$ with coefficients $a_n$. Define, for $t>0$,
$$
V_\alpha(t,x)=\sum_{n=1}^\infty a_n\,t^{\alpha-1}E_{\alpha,\alpha}(-n^2t^\alpha)\sin(nx)
=-A^{-1}\partial_t u_\alpha(t,x),
\tag{3.41}
$$
where the identity holds in $L^2(0,\pi)$ (indeed $\partial_t u_\alpha(t)\in L^2$ for $t>0$). Then:

1. $V_\alpha$ is the unique mild solution of the Riemann--Liouville problem
   $$
   D_{0+}^\alpha V_\alpha+A V_\alpha=0\quad\text{in }(0,\pi),
   \qquad
   \lim_{t\downarrow0}I_{0+}^{1-\alpha}V_\alpha(t)=u_0\quad\text{in }L^2(0,\pi),
   \tag{3.42}
   $$
   with zero Dirichlet boundary condition.
2. As $t\downarrow0$,
   $$
   V_\alpha(t)=\frac{t^{\alpha-1}}{\Gamma(\alpha)}u_0+o(t^{\alpha-1})\quad\text{in }L^2(0,\pi),
   \qquad\text{i.e.}\qquad
   \lim_{t\downarrow0}t^{1-\alpha}V_\alpha(t)=\frac{u_0}{\Gamma(\alpha)}.
   \tag{3.43}
   $$
   In contrast, the Caputo solution satisfies $u_\alpha(t)\to u_0$ in $L^2$ (Theorem 1). Thus the Riemann--Liouville problem with the same spectral initial datum has a singular short-time behavior $t^{\alpha-1}$, while the Caputo problem is bounded at $t=0$; the exact intertwining is (3.41).
3. For $u_0\equiv1$ the Caputo solution has the nonzero boundary derivative (3.34) for every $t>0$, while the Riemann--Liouville solution is given by the absolutely convergent series (3.41); in particular the identity (1.5) gives the inhomogeneous relation
   $$
   D_{0+}^\alpha U_\alpha(t,x)=-A U_\alpha(t,x)+\frac{t^{-\alpha}}{\Gamma(1-\alpha)}.
   \tag{3.44}
   $$

*Proof.* Take the Laplace transform in $t$ of a single mode. From (2.3), (1.6) and the standard Laplace formula (valid by termwise integration or \cite{podlubny1999})
$$
\mathcal L\{t^{\alpha-1}E_{\alpha,\alpha}(-\lambda t^\alpha)\}(s)=\frac{1}{s^\alpha+\lambda}.
\tag{3.45}
$$
Also $I_{0+}^{1-\alpha}\big(t^{\alpha-1}E_{\alpha,\alpha}(-\lambda t^\alpha)\big)\to1$ as $t\downarrow0$, because the Laplace transform of that fractional integral is $s^{\alpha-1}/(s^\alpha+\lambda)$ and the initial-value theorem as $s\to\infty$ gives $s\cdot s^{\alpha-1}/(s^\alpha+\lambda)\to1$. Applying the Laplace rule for $D_{0+}^\alpha$ from \S1.2 then gives
$$
\mathcal L\{D_{0+}^\alpha\big(t^{\alpha-1}E_{\alpha,\alpha}(-\lambda t^\alpha)\big)\}(s)
=\frac{s^\alpha}{s^\alpha+\lambda}-1=-\frac{\lambda}{s^\alpha+\lambda},
\tag{3.46}
$$
so the mode solves $D_{0+}^\alpha v+\lambda v=0$. Summing over $n$ with $a_n\in\ell^2$ gives (3.42); uniqueness follows again from the standard Volterra theory for sectors \cite{kubica2020}. Formula (3.43) follows from $E_{\alpha,\alpha}(0)=1/\Gamma(\alpha)$ and the uniform boundedness of $E_{\alpha,\alpha}(-x)$ on $[0,\infty)$ (Lemma 2.1), via dominated convergence in $\ell^2$. Finally, the derivative identity (2.3) gives mode by mode
$$
-A^{-1}\partial_t\big(E_\alpha(-n^2t^\alpha)\sin(nx)\big)
=t^{\alpha-1}E_{\alpha,\alpha}(-n^2t^\alpha)\sin(nx),
$$
which is (3.41). Relation (3.44) is (1.5) applied to the Caputo solution with initial value $u_0\equiv1$. $\square$

---

## 4. Explicit counterexamples and sharp thresholds obtained

We collect the statements that directly answer the "sharp threshold/explicit counterexample" requirement.

* **Counterexample 4.1 (Failure of $W^{1,p}$ bounds for every $p>1$, threshold $p=1$).** For the explicit smooth-for-$t>0$ solution $U_\alpha$ with constant incompatible datum $u_0\equiv1$, formula (3.16) gives $\|\partial_xU_\alpha(t)\|_{L^p}\sim C_p t^{-\alpha(p-1)/(2p)}$ for every $1\le p<\infty$ and $p>1$; in particular no bound uniform in $t$ can hold in any $W^{1,p}(0,\pi)$ with $p>1$, whereas (3.15) gives the exact finite limit $2$ in $W^{1,1}$ (variation). This is a quantitative nonlocal analogue of the incompatible-data boundary layer.
* **Counterexample 4.2 (Failure of $H^{3/2}$ regularity of the zero extension for every $t>0$).** For the same solution, $\widetilde U_\alpha(t)\notin H^{3/2}(\mathbb R)$ for every $t>0$ although $\widetilde U_\alpha(t)\in H^\sigma(\mathbb R)$ for all $\sigma<\frac32$ (Corollary 4.2); the critical exponent $\sigma=3/2$ is independent of $\alpha$ and $t$.
* **Sharp threshold 4.3 (Exact $A$-power $\beta=5/4$).** For constant datum, $U_\alpha(t)\in D(A^\beta)$ if and only if $\beta<5/4$ (Corollary 4.1); in particular $U_\alpha(t)\notin D(A^{5/4})$ for every $t>0$, while every $u_0\in L^2$ gives $U_\alpha(t)\in D(A)$ and no more than one power of $A$ in general (Theorem 4(2)).
* **Sharp threshold 4.4 (Time order $\alpha=1$).** For every $0<\alpha<1$ the spatial smoothing from $L^2$ is limited to one $A$-power because of the algebraic tail $E_\alpha(-x)\sim x^{-1}/\Gamma(1-\alpha)$; at $\alpha=1$ the exponential tail gives $C^\infty$ smoothing (Remark 4.3). Thus $\alpha=1$ is a sharp order threshold.
* **Counterexample 4.5 (Riemann--Liouville initial singularity versus Caputo boundedness).** With the same spectral initial datum $u_0$, the Caputo solution is bounded at $t=0$ in $L^2$, while the Riemann--Liouville solution satisfies (3.43), i.e. $V_\alpha(t)\sim t^{\alpha-1}u_0/\Gamma(\alpha)$, and is not continuous at $0$ for $u_0\ne0$; the exact identity (3.41) explains why the two initial-value problems cannot be identified.

---

## 5. Numerical verification

A complete double-precision verification is provided in [source_verify_fractional_caputo.py](source_verify_fractional_caputo.py), with saved output in [source_verification_output.txt](source_verification_output.txt). It uses the integral representation (2.5) for $E_\alpha(-x)$ (checked against the exact identity $E_{1/2}(-x)=e^{x^2}\operatorname{erfc}(x)$ to $5.6\times10^{-17}$), adaptive quadrature, and Euler--Maclaurin tail sums. The main checks are:

1. **Mellin integral (3.10).** For $\alpha=0.25,0.5,0.75$, numerical quadrature gives $\int_0^\infty E_\alpha(-u^2)\,du$ agreeing with $\pi/(2\Gamma(1-\alpha/2))$ to $\le5.4\times10^{-15}$.
2. **Short-time boundary derivative (3.5).** At $\delta=t^{\alpha/2}=0.03,0.05,0.1,0.2$, the scaled series $(4/\pi)t^{\alpha/2}\sum_{n\ \mathrm{odd}}E_\alpha(-n^2t^\alpha)$ agrees with $1/\Gamma(1-\alpha/2)$ to relative error below $2\times10^{-7}$ (and below $10^{-12}$ for several points); see [source_verification_output.txt](source_verification_output.txt), block [4].
3. **Boundary-layer profile (3.7)--(3.8).** The scaled Fourier series $q_t(y)$ at $y=0.5,1,2,4$ agrees with the independently quadrature-computed $G_\alpha(y)=(2/\pi)\int_0^\infty E_\alpha(-u^2)\cos(uy)\,du$ to $7\times10^{-6}$ or better (block [5]); $G_\alpha(0)$ agrees with $1/\Gamma(1-\alpha/2)$ to $\le3.4\times10^{-15}$ (block [3]).
4. **Sharp $L^p$ constants.** For $p=2$, the exact spectral sum $\delta^{1/2}\sqrt{8/\pi\sum_{\mathrm{odd}}E_\alpha(-n^2\delta^2)^2}$ agrees with $2\sqrt{I_{2,\alpha}/\pi}$ to $<10^{-8}$ relative error for $\delta\le0.1$ (and to $<3\times10^{-6}$ at $\delta=0.2$), and the independent numerical integral $\sqrt{2\int G_\alpha^2}$ agrees with $2\sqrt{I_{2,\alpha}/\pi}$ to $<1.3\times10^{-11}$ (block [6]). For $p=1$ and $p=3$ the scaled profile integrals give $2$ and the predicted $[2\int G_\alpha^3]^{1/3}$ to about $3\times10^{-4}$ for $p=1$ and $10^{-5}$ for $p=3$ (block [7]).
5. **Large-time expansion (3.38).** At $t=10^4$ the boundary derivative agrees with the two-term asymptotic to relative errors consistent with the $O(t^{-3\alpha})$ remainder, and $t^\alpha\partial_x U_\alpha(t,0+)\to\pi/(2\Gamma(1-\alpha))$ (block [8]).
6. **One-power threshold (Corollary 4.1) and Caputo--Riemann--Liouville identity (2.3).** The odd-series partial sums $\sum_{n\ \mathrm{odd}}n^{4\gamma-2}$ show the critical exponent $\gamma=\frac14$ (block [9]); the finite-difference check of $\frac{d}{dt}E_\alpha(-\lambda t^\alpha)=-\lambda t^{\alpha-1}E_{\alpha,\alpha}(-\lambda t^\alpha)$ agrees to relative error $\le1.6\times10^{-9}$ (block [10]).
7. **Exact Parseval identity (3.17).** Verified directly in the same block [6].

The numerical checks are consistency checks, not substitutes for the proofs above.

---

## 6. Open points

1. **Higher-dimensional bounded domains.** The one-power smoothing theorem is formulated for the Dirichlet Laplacian on an interval, where $D(A)\subset C^1[0,\pi]$ makes boundary derivatives classical. On a smooth bounded domain $\Omega\subset\mathbb R^d$, the analogous spectral result should give $D(A^{1+\gamma})$ classification with the same one-power loss, but the boundary layer is no longer a one-dimensional error function and the sharp Sobolev extension threshold becomes a boundary-trace problem; a complete analogue of Theorems 2--4 in $d\ge2$ is not proved here.
2. **Sharp $L^p$ constants in closed form.** The constants $2\int_0^\infty G_\alpha(y)^p\,dy$ are explicit integral expressions. For $p=2$ they reduce to the single integral $I_{2,\alpha}=\int E_\alpha(-u^2)^2du$; no closed form for general $p$ or for $I_{2,\alpha}$ in terms of elementary Gamma values is established here.
3. **Non-constant spatial coefficients and integral fractional Laplacians.** The spectral representation (3.1) is special to the constant-coefficient Dirichlet Laplacian. For an integral fractional Laplacian or a variable-coefficient operator one expects a boundary layer of a different scaling; sharp $L^p$ thresholds and exact boundary constants remain open in that setting.
4. **Nonlinear and tempered time-fractional equations.** For nonlinear equations ${}^C D_{0+}^\alpha u+A\Phi(u)=0$ or tempered Caputo derivatives, the algebraic tail controlling Theorem 4 can be modified or eliminated. Determining how the one-power smoothing threshold and the boundary-layer exponent depend on the memory kernel is an open problem.
5. **Transition $\alpha\uparrow1$ and $\alpha\downarrow0$.** The constants in Theorems 2--5 degenerate as $\alpha\uparrow1$ (or $\alpha\downarrow0$); a uniform two-scale analysis of the transition between the algebraic tail and the exponential heat kernel is not attempted here.
6. **Relation to integral/spectral fractional Laplacian boundary layers.** The exact boundary-layer identity (3.6) and the $H^{3/2}$ threshold are spectral in space; comparing them with the $x/ s$-type boundary layers of the integral fractional Laplacian on an interval is a separate direction.

---

## Appendix A. On the classical ingredients

For completeness we record the origin of the two classical formulas used most heavily in Theorem 2 and Theorem 3.

**A.1 Mellin formula (2.4).** Starting from (2.5), replacing $x=tu$ in the inner integral gives
$$
\int_0^\infty x^{\beta-1}E_\alpha(-x)\,dx
=\frac{\sin\pi\alpha}{\pi}\Gamma(\alpha\beta)
\int_0^\infty\frac{u^\beta\,du}{u^2+2u\cos\pi\alpha+1},
$$
where the $t$-integral is $\int_0^\infty t^{\beta-1}e^{-t^{1/\alpha}}dt=\alpha\Gamma(\alpha\beta)$. The remaining standard integral (evaluated by a contour integral around the negative real axis) is
$$
\int_0^\infty\frac{u^\beta\,du}{u^2+2u\cos\pi\alpha+1}
=\Gamma(\beta)\Gamma(1-\beta)\frac{\sin(\pi\alpha\beta)}{\sin(\pi\alpha)},
$$
and the Gamma reflection formula $\Gamma(\alpha\beta)\Gamma(1-\alpha\beta)=\pi/\sin(\pi\alpha\beta)$ yields (2.4).

**A.2 Stieltjes-type representation (2.5).** It is the real-axis form of the Hankel contour representation
$E_\alpha(-x)=\frac{1}{2\pi i}\int_{\mathrm{Ha}}s^{\alpha-1}e^s(s^\alpha+x)^{-1}ds$; deforming the Hankel contour to the two sides of the negative real axis and substituting $r=t^{1/\alpha}$ gives the positive integrand in (2.5). The same representation was used in the numerical verification and avoids cancellation in the Taylor series for large $x$.
