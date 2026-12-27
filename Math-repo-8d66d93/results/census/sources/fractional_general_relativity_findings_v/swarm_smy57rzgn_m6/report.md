# Smooth regular sources force a minimal sphere for every order $0<s<1$ of the fractional Lichnerowicz problem

**Member:** m6 (swarm `smy57rzgn`)  
**Status:** self-contained proof, explicit constants, deterministic numerical verification.  
No literature-priority claim is made. This is a controlled time-symmetric initial-data model in the fixed conformally flat chart of the archived Part VI model, not a generally covariant replacement of Einstein gravity.

---

## 1. Result and its relation to the archived work

The archived report `fractional_general_relativity_findings_iv/swarm_smy567602_m5` (swarm `smy567602`, member m5) proved that for the range

$$\frac12<s<1$$

certain piecewise-constant thin spherical shell densities $g\in L^\infty_c(\mathbb R^3)$ force a rotational minimal sphere in the nonlinear fractional Lichnerowicz problem

$$A_s\psi=g\psi^5\quad\text{in }\mathcal S'(\mathbb R^3),\qquad \psi>0,\qquad \psi(x)\to1\ \ (|x|\to\infty), \tag{1.1}$$

where $A_s=(-\Delta)^s$ is the Euclidean fractional Laplacian in the conformally flat chart $\gamma=\psi^4\delta$ (archived Part VI, `smy3iinmw` m8). Its scope section explicitly excluded:

* the range $0<s\le\frac12$ (where the archived shell-potential constant $C_q=4\pi\,3^{2-q}/(2-q)$ is undefined or negative);
* smooth ($C^\infty_c$) source densities, for which the archived report only mentioned a non-explicit mollification;
* arbitrary-strength smooth sources in the whole order range.

This report settles those three points simultaneously. For **every** $0<s<1$ we construct an explicit **$C^\infty_c$**, nonnegative, radial shell density $g$ for which (1.1) has a unique small solution $\psi$, uniformly within $1/10$ of $1$, while the areal radius $\mathcal A(r)=r\psi(r)^2$ has a negative derivative at an explicit radius $R$ outside the source and tends to $+\infty$ at infinity; hence a rotational minimal sphere exists strictly outside $\operatorname{supp}g$. Both the total source charge and the peak density can be made arbitrarily large. All constants are explicit and finite for every compact subinterval of $0<s<1$; they degenerate only at the endpoints $s=0,1$.

### 1.1 Constants

Fix $0<s<1$ and set
$$q:=3-2s\in(1,3),\qquad
\kappa_s:=2^{2s}\pi^{3/2}\frac{\Gamma(s)}{\Gamma(q/2)}>0,
\qquad B_0:=\frac1{100},\qquad \eta:=\frac1{10}. \tag{1.2}$$
Define
$$D(q):=\frac{q\pi e^{-1/3}3^q}{\kappa_s\,2^{5q/2+8}}>0,
\qquad
L(q):=\frac{\kappa_s D(q)}{55}
=\frac{q\pi e^{-1/3}3^q}{55\,2^{5q/2+8}}>0. \tag{1.3}$$
Define the three positive potential constants
$$
P_-(q):=4\pi\,4^q+\frac{4\pi\,3^{2-q}}{2-q}\quad(1<q<2),\qquad
P_2(\delta):=76\pi+8\pi\log\frac{3}{\delta}, \tag{1.4}
$$
$$P_+(q):=4\pi\,4^q+\frac{8\pi}{(q-2)(3-q)}\quad(2<q<3). \tag{1.5}$$
Finally set
$$
\delta_*(q):=
\begin{cases}
\dfrac12\min\left\{\dfrac14,\left(\dfrac{L(q)}{P_-(q)}\right)^{1/(q-1)}\right\},&1<q<2,\\[2.2ex]
\dfrac12\min\left\{\dfrac14,\left(\dfrac{L(q)}{62\pi}\right)^2\right\},&q=2,\\[2.2ex]
\dfrac12\min\left\{\dfrac14,\dfrac{L(q)}{P_+(q)}\right\},&2<q<3.
\end{cases} \tag{1.6}
$$
Every $\delta_*(q)$ is strictly positive and $\delta_*(q)\le 1/8$.

Let
$$\Phi(u):=
\begin{cases}
\exp\!\left(1-\dfrac1{1-u^2}\right),&|u|<1,\\[1ex]
0,&|u|\ge1.
\end{cases} \tag{1.7}$$
Then $\Phi\in C^\infty_c(\mathbb R)$, $0\le\Phi\le1$, $\Phi(0)=1$, and
$$\Phi(u)\ge e^{-1/3}\quad\text{whenever }|u|\le\tfrac12. \tag{1.8}$$

### 1.2 Main theorem

**Theorem 1.1.** *Let $0<s<1$, $q=3-2s$, and let $\kappa_s,D(q),L(q),\delta_*(q)$ be as in (1.2)--(1.6). Fix any $a>0$ and any $0<\delta\le\delta_*(q)$. Put*
$$\varepsilon:=\delta a,\qquad
g(x):=\frac{\mu}{\varepsilon}\,
\Phi\!\left(\frac{4(|x|-a)+3\varepsilon}{\varepsilon}\right), \tag{1.9}$$
*where*
$$
\mu:=
\begin{cases}
\dfrac{B_0\kappa_s}{P_-(q)\,a^{2-q}},&1<q<2,\\[2ex]
\dfrac{B_0\kappa_s}{P_2(\delta)},&q=2,\\[2ex]
\dfrac{B_0\kappa_s\,\varepsilon^{q-2}}{P_+(q)},&2<q<3.
\end{cases} \tag{1.10}
$$
*Then $g\in C^\infty_c(\mathbb R^3)$ is nonnegative, radial, supported in the closed annulus $\{a-\varepsilon\le|x|\le a-\varepsilon/2\}$. The following hold.*

1. **Regular nonlinear solution.** *Equation (1.1) has a unique solution $\psi$ with $\psi-1\in C_0(\mathbb R^3)$ and $\|\psi-1\|_{L^\infty(\mathbb R^3)}\le\eta$. It is rotationally symmetric, belongs to $C^\infty$ on $\{|x|>a-\varepsilon/2\}$, and satisfies*
   $$1\le\psi(x)\le\frac{11}{10}\quad(x\in\mathbb R^3). \tag{1.11}$$
   *In particular $g\in C^\infty_c$ and $g\psi^5$ is a bounded compactly supported density; no distributional source occurs.*

2. **Strict decrease of areal radius at $R:=a+\varepsilon/2$.** *Writing $\psi(r)$ for the radial profile,*
   $$\mathcal A(r):=r\,\psi(r)^2,\qquad
   \mathcal A'(R)=\psi(R)\bigl[\psi(R)+2R\,\psi'(R)\bigr]<0. \tag{1.12}$$

3. **Minimal sphere outside the smooth source.** *As $r\to\infty$,*
   $$\psi(r)\to1,\qquad \psi'(r)\to0,\qquad \mathcal A'(r)\to1. \tag{1.13}$$
   *Hence there exists $r_h>R>a$ with $\mathcal A'(r_h)=0$ at which $\mathcal A$ has a strict local minimum; equivalently $r=r_h$ is a rotational minimal sphere of $\gamma=\psi^4\delta$ lying strictly outside $\operatorname{supp}g$. Its area is $4\pi\mathcal A(r_h)^2$.*

4. **Arbitrarily strong smooth sources.** *The peak density and a lower bound for the total source charge are*
   $$\|g\|_\infty=\frac{\mu}{\varepsilon},\qquad
   Q:=\int_{\mathbb R^3}g(x)\,dx
   \ge \pi e^{-1/3}\mu\left(\frac{25a}{32}\right)^2. \tag{1.14}$$
   *For sufficiently large $a$ one can choose $\delta=\delta(a)\le\delta_*(q)$ such that both $Q\to\infty$ and $\|g\|_\infty\to\infty$ as $a\to\infty$; explicitly:*
   - *if $1<q<2$, take $\delta=a^{-4}$;*
   - *if $q=2$, take $\delta=a^{-2}$;*
   - *if $2<q<3$, take $\delta=a^{-(q-1)/(q-2)}$.*

   *Since $1\le\psi^5\le(11/10)^5$, the effective charge $Q_{\rm eff}:=\int g\psi^5$ also tends to infinity.*

The proof occupies Sections 2--5. The constants are deliberately elementary and not optimized.

---

## 2. Fractional Green kernel and shell potentials

### 2.1 The Riesz kernel

Let $\widehat f(\xi)=\int_{\mathbb R^3}e^{-ix\cdot\xi}f(x)\,dx$. With $q=3-2s$ and $\kappa_s$ as in (1.2), the standard homogeneous Fourier identity gives
$$\widehat{|x|^{-q}}(\xi)=\kappa_s|\xi|^{-2s}
\quad\Longrightarrow\quad
A_s|x|^{-q}=\kappa_s\delta_0\quad\text{in }\mathcal S'(\mathbb R^3). \tag{2.1}$$
Hence
$$G_s(x):=\frac1{\kappa_s}|x|^{-q},\qquad
K_s h:=G_s*h=\frac1{\kappa_s}\int_{\mathbb R^3}|x-y|^{-q}h(y)\,dy \tag{2.2}$$
satisfies $A_sK_s h=h$ in $\mathcal S'(\mathbb R^3)$ whenever $h\in L^\infty_c(\mathbb R^3)$ (in particular whenever $h$ is bounded and compactly supported). We record the two elementary properties needed below.

**Lemma 2.1 (continuity, decay, and exterior derivatives).** *Let $1<q<3$ and $h\in L^\infty_c(\mathbb R^3)$, with $\operatorname{supp}h\subset B(0,a_0)$.*

(a) *$K_s h\in C_0(\mathbb R^3)$ and*
$$|K_s h(x)|\le \frac{2^q}{\kappa_s|x|^q}\|h\|_1\qquad(|x|\ge2a_0). \tag{2.3}$$

(b) *If $x\notin\operatorname{supp}h$ and $d:=\operatorname{dist}(x,\operatorname{supp}h)>0$, then $K_s h$ is $C^\infty$ near $x$ and*
$$\nabla K_s h(x)
=-\frac{q}{\kappa_s}\int_{\mathbb R^3}
\frac{(x-y)}{|x-y|^{q+2}}\,h(y)\,dy. \tag{2.4}$$

**Proof.** For (a), the bound follows from $|x-y|\ge|x|-a_0\ge|x|/2$. Continuity follows by splitting the integral over $B(x_0,2\rho)$ and its complement: since $q<3$,
$$\int_{B(x_0,3\rho)}|x-y|^{-q}\,dy
\le 4\pi\int_0^{3\rho}t^{2-q}\,dt
=\frac{4\pi(3\rho)^{3-q}}{3-q}\longrightarrow0$$
uniformly for $|x-x_0|\le\rho$ as $\rho\downarrow0$, while outside $B(x_0,2\rho)$ the kernel is uniformly continuous. Part (b) is differentiation under the integral sign on the open set $\{|x-y|\ge d/2>0\}$. $\square$

### 2.2 Uniform potential bound for a thin shell in the whole range $1<q<3$

For $a>0$, $0<\varepsilon\le a/4$, and $x\in\mathbb R^3$, put
$$I_\varepsilon(x):=\int_{a-\varepsilon<|y|<a}|x-y|^{-q}\,dy. \tag{2.5}$$

**Lemma 2.2 (shell potential).** *Let $1<q<3$, $a>0$, and $0<\varepsilon\le a/4$. Then*
$$
I_\varepsilon(x)\le
\begin{cases}
P_-(q)\,\varepsilon\,a^{2-q},&1<q<2,\\[1ex]
P_2(\varepsilon/a)\,\varepsilon,&q=2,\\[1ex]
P_+(q)\,\varepsilon^{3-q},&2<q<3,
\end{cases} \qquad(x\in\mathbb R^3), \tag{2.6}
$$
*where $P_-(q),P_2,P_+(q)$ are defined in (1.4)--(1.5); note $P_2(\varepsilon/a)=76\pi+8\pi\log(3a/\varepsilon)$.*

**Proof.** Put $r=|x|$. The shell volume is at most
$$\frac{4\pi}{3}\bigl(a^3-(a-\varepsilon)^3\bigr)\le4\pi a^2\varepsilon. \tag{2.7}$$

*Range 1: $r\le a/2$.* For $y$ in the shell, $|y|\ge a-\varepsilon\ge3a/4$, hence
$|x-y|\ge|y|-r\ge a/4$. Therefore
$$I_\varepsilon(x)\le4\pi a^2\varepsilon\left(\frac a4\right)^{-q}
=4\pi\,4^q\,\varepsilon\,a^{2-q}. \tag{2.8}$$

*Range 3: $r\ge2a$.* Here $|x-y|\ge r-|y|\ge r-a\ge r/2\ge a$, so
$$I_\varepsilon(x)\le4\pi a^2\varepsilon\,a^{-q}=4\pi\,\varepsilon\,a^{2-q}. \tag{2.9}$$

*Range 2: $a/2<r<2a$.* We use spherical averaging around the origin. For $\rho>0$ put
$$J(r,\rho):=\int_{S^2}|re-\rho\omega|^{-q}\,d\Omega_\omega.$$
With $z=1-\cos\theta\in[0,2]$, $d\Omega=2\pi\,dz$, and $|re-\rho\omega|^2=(r-\rho)^2+2r\rho z$. Setting $p:=2-q$, elementary integration gives, for $p\ne0$,
$$J(r,\rho)
=\frac{2\pi}{p\,r\rho}\bigl[(r+\rho)^p-|r-\rho|^p\bigr], \tag{2.10}$$
and at $p=0$ (i.e. $q=2$),
$$J(r,\rho)=\frac{2\pi}{r\rho}\log\frac{r+\rho}{|r-\rho|}. \tag{2.11}$$
Thus
$$I_\varepsilon(x)=\int_{a-\varepsilon}^a\rho^2J(r,\rho)\,d\rho
=\frac{2\pi}{p\,r}\int_{a-\varepsilon}^a\rho\bigl[(r+\rho)^p-|r-\rho|^p\bigr]\,d\rho. \tag{2.12}$$

*Subcase $1<q<2$ (so $p=2-q\in(0,1)$).* The bracket is nonnegative and at most $(r+\rho)^p\le(3a)^p$ because $r<2a$ and $\rho\le a$. Since $r\ge a/2$,
$$I_\varepsilon(x)
\le\frac{2\pi}{p(a/2)}\int_{a-\varepsilon}^a a(3a)^p\,d\rho
=\frac{4\pi\,3^{2-q}}{2-q}\,\varepsilon\,a^{2-q}. \tag{2.13}$$
Together with (2.8)--(2.9) this gives the first line of (2.6).

*Subcase $2<q<3$ (so $p=-m$, $m=q-2\in(0,1)$).* The bracket is negative, and
$$\bigl|(r+\rho)^{-m}-|r-\rho|^{-m}\bigr|
\le |r-\rho|^{-m}.$$
Hence
$$I_\varepsilon(x)
\le\frac{2\pi}{m\,r}\int_{a-\varepsilon}^a\rho|r-\rho|^{-m}\,d\rho
\le\frac{4\pi}{m}\int_{a-\varepsilon}^a|r-\rho|^{-m}\,d\rho. \tag{2.14}$$
For any interval of length $\varepsilon$, one has
$$\int_{a-\varepsilon}^a|r-\rho|^{-m}\,d\rho
\le\frac{2\varepsilon^{1-m}}{1-m}. \tag{2.15}$$
Indeed, if $r\notin(a-\varepsilon,a)$ this follows from $\int_0^\varepsilon u^{-m}du=\varepsilon^{1-m}/(1-m)$; if $r$ lies in the interval, decompose it into two subintervals of lengths $\ell_1+\ell_2=\varepsilon$, integrate $u^{-m}$ on each, and use $\ell_1^{1-m}+\ell_2^{1-m}\le2\varepsilon^{1-m}$. Combining (2.14)--(2.15) yields
$$I_\varepsilon(x)\le \frac{8\pi}{(q-2)(3-q)}\,\varepsilon^{3-q}. \tag{2.16}$$
Together with (2.8)--(2.9), using $a^{2-q}\le\varepsilon^{2-q}$ for $q>2$ and $\varepsilon\le a$, this proves the third line of (2.6).

*Subcase $q=2$.* By (2.11),
$$I_\varepsilon(x)=\frac{2\pi}{r}\int_{a-\varepsilon}^a\rho\log\frac{r+\rho}{|r-\rho|}\,d\rho.$$
Since $r<2a$ and $\rho\le a$, we have $r+\rho<3a$ and
$\log\frac{r+\rho}{|r-\rho|}\le\log\frac{3a}{|r-\rho|}$. The function $u\mapsto\log(3a/u)$ is positive and decreasing on $(0,\min(r+\rho,3a))$. For an interval of $\rho$ of length $\varepsilon$, the integral of this function of $|r-\rho|$ is at most
$2\int_0^\varepsilon\log(3a/u)\,du
=2\varepsilon\bigl[\log(3a/\varepsilon)+1\bigr]$.
Consequently
$$I_\varepsilon(x)\le\frac{2\pi}{a/2}\cdot a\cdot2\varepsilon
\left[\log\frac{3a}{\varepsilon}+1\right]
=8\pi\varepsilon\left[\log\frac{3a}{\varepsilon}+1\right]. \tag{2.17}$$
Adding the bounds (2.8)--(2.9) (which give $4\pi4^2\varepsilon+4\pi\varepsilon=68\pi\varepsilon$) yields the middle line of (2.6). $\square$

**Remark 2.3.** For $1<q<2$, Lemma 2.2 recovers the qualitative form of the archived shell estimate, with slightly larger but still explicit constants. For $q\ge2$ the power-law behavior changes: at $q=2$ a logarithm appears, and for $2<q<3$ the local singularity dominates and scales as $\varepsilon^{3-q}$. Section 6 makes the obstruction to the archived constant explicit.

---

## 3. The smooth shell, a boundary-layer derivative, and the fixed point

### 3.1 Support and plateau of the smooth shell

With $\Phi$ from (1.7), set
$$g(x)=\frac{\mu}{\varepsilon}\Phi\!\left(u(|x|)\right),\qquad
u(r):=\frac{4(r-a)+3\varepsilon}{\varepsilon}. \tag{3.1}$$
Since $\varepsilon\le a/4$, the set where $u(|x|)\in(-1,1)$ is the open annulus
$a-\varepsilon<|x|<a-\varepsilon/2$, which stays away from $0$; hence $g\in C^\infty_c(\mathbb R^3)$. Clearly $g\ge0$ and $0\le g\le\mu/\varepsilon$. Moreover,
$$|u|\le\frac12\quad\Longleftrightarrow\quad
a-\frac{7\varepsilon}{8}\le|x|\le a-\frac{5\varepsilon}{8},
\qquad
\Phi(u)\ge e^{-1/3}\ \text{there}. \tag{3.2}$$

### 3.2 The boundary-layer derivative lower bound

Recall $R:=a+\varepsilon/2$. Since $\operatorname{supp}g\subset\{|x|\le a-\varepsilon/2\}$, the point $Re$ lies outside the support and at distance at least $\varepsilon$ from it; Lemma 2.1(b) applies. Let $v:=K_s g$.

**Lemma 3.1 (derivative lower bound).** *For every $1<q<3$, $a>0$, $0<\varepsilon\le a/4$, and $e\in S^2$,*
$$\frac{d}{dr}\Big|_{r=R}K_s g(re)=v'(R)\le -D(q)\,\mu\,\varepsilon^{1-q}, \tag{3.3}$$
*where $D(q)$ is given explicitly in (1.3).*

**Proof.** By (2.4),
$$v'(R)
=-\frac{q}{\kappa_s}\int_{\mathbb R^3}
\frac{R-e\cdot y}{|Re-y|^{q+2}}\,g(y)\,dy. \tag{3.4}$$
The integrand is positive for all $y$ with $|y|<R$ (here $|y|\le a-\varepsilon/2<R$), so the displayed derivative is negative. To obtain a lower bound for the integral, parametrize a subset of the shell in cylindrical coordinates around the axis $e$:
$$y=(a-t)e+z,\qquad z\perp e,\quad |z|=s,\qquad
\frac{2\varepsilon}{3}\le t\le\frac{5\varepsilon}{6},\quad 0\le s\le\frac{\varepsilon}{4}, \tag{3.5}$$
with volume element $dy=2\pi s\,ds\,dt$. We verify that this set lies in the plateau (3.2). Let $r=|y|=\sqrt{(a-t)^2+s^2}$. For the lower bound, $r\ge a-t\ge a-5\varepsilon/6>a-7\varepsilon/8$. For the upper bound, using $t\ge2\varepsilon/3$ and $s\le\varepsilon/4$,
$$
r^2\le\left(a-\frac{2\varepsilon}{3}\right)^2+\frac{\varepsilon^2}{16}.
$$
Subtracting $(a-5\varepsilon/8)^2$ gives
$-\frac{a\varepsilon}{12}+\frac{67\varepsilon^2}{576}<0$ because $\varepsilon\le a/4$ implies $a\varepsilon/12\ge\varepsilon^2/3>67\varepsilon^2/576$. Hence $r\le a-5\varepsilon/8$. Thus $u(r)\in[-1/2,1/2]$ and $g(y)\ge(\mu/\varepsilon)e^{-1/3}$ on this set. Also the set is inside the support.

On this set, since $e\cdot y=a-t$,
$$\tau:=R-e\cdot y=\frac{\varepsilon}{2}+t\in\left[\frac{7\varepsilon}{6},\frac{4\varepsilon}{3}\right],
\qquad |Re-y|^2=\tau^2+s^2.$$
Because $s\le\varepsilon/4$ and $\tau\ge7\varepsilon/6$, we have $s\le3\tau/14$, so $\tau^2+s^2\le2\tau^2$. Therefore
$$\frac{R-e\cdot y}{|Re-y|^{q+2}}
=\frac{\tau}{(\tau^2+s^2)^{(q+2)/2}}
\ge 2^{-(q+2)/2}\,\tau^{-q-1}. \tag{3.6}$$
Integrating over (3.5) and using $\tau\le4\varepsilon/3$ gives
$$
\begin{aligned}
\int_{\text{(3.5)}}\frac{R-e\cdot y}{|Re-y|^{q+2}}\,dy
&\ge 2^{-(q+2)/2}
\int_{2\varepsilon/3}^{5\varepsilon/6}\int_0^{\varepsilon/4}
\tau^{-q-1}\,2\pi s\,ds\,dt\\
&\ge 2^{-(q+2)/2}\cdot\pi\left(\frac{\varepsilon}{4}\right)^2
\cdot\frac{\varepsilon}{6}\cdot\left(\frac{4\varepsilon}{3}\right)^{-q-1}\\
&=\pi\,3^q\,2^{-(5q/2+8)}\,\varepsilon^{2-q}. \tag{3.7}
\end{aligned}
$$
Multiplying by $g(y)\ge(\mu/\varepsilon)e^{-1/3}$ and by $q/\kappa_s$ in (3.4) yields (3.3). $\square$

### 3.3 Existence and uniqueness of the nonlinear solution

By Lemma 2.2 and the choice (1.10),
$$\|K_s g\|_\infty\le B_0=\frac1{100}. \tag{3.8}$$
Indeed, for $1<q<2$ the bound is $P_-(q)\mu a^{2-q}/\kappa_s=B_0$; for $q=2$ it is $P_2(\delta)\mu/\kappa_s=B_0$; for $2<q<3$ it is $P_+(q)\mu\varepsilon^{2-q}/\kappa_s=B_0$.

Let
$$X_\eta:=\{u\in C_0(\mathbb R^3):\|u\|_\infty\le\eta\},\qquad
T(u):=K_s\bigl(g(1+u)^5\bigr). \tag{3.9}$$
By Lemma 2.1(a), $T$ maps $X_\eta$ into $C_0(\mathbb R^3)$. For $u\in X_\eta$,
$$\|T(u)\|_\infty\le(1+\eta)^5\|K_sg\|_\infty
=B_0(1.1)^5=0.0161051\le\eta. \tag{3.10}$$
For $u,v\in X_\eta$, $1+u,1+v\in[0.9,1.1]$, so
$|(1+u)^5-(1+v)^5|\le5(1.1)^4|u-v|$, and hence
$$\|T(u)-T(v)\|_\infty
\le5(1.1)^4B_0\|u-v\|_\infty
=0.073205\,\|u-v\|_\infty. \tag{3.11}$$
Thus $T$ is a contraction of $X_\eta$ into itself. Its unique fixed point $u$ gives $\psi:=1+u$ with
$$\psi=1+K_s(g\psi^5),\qquad
A_s\psi=g\psi^5\ \text{in }\mathcal S'(\mathbb R^3),\qquad
\|\psi-1\|_\infty\le\frac1{10}. \tag{3.12}$$
Since $g\ge0$ and $K_s$ has a positive kernel, $u=T(u)\ge0$ pointwise; thus $1\le\psi\le1.1$. Rotations preserve $g$ and map $X_\eta$ to itself, so uniqueness implies that $\psi$ is radial. Finally $g\psi^5\in L^\infty_c$, so Lemma 2.1(a) gives $\psi\in C_0(\mathbb R^3)$ and Lemma 2.1(b) gives $\psi\in C^\infty$ on the complement of the support of $g\psi^5$, in particular on $\{|x|>a-\varepsilon/2\}$. To see uniqueness in the stated class, let $\tilde\psi$ be another solution with $\tilde u:=\tilde\psi-1\in C_0$ and $\|\tilde u\|_\infty\le\eta$. Then $A_s\bigl(\tilde u-K_s(g(1+\tilde u)^5)\bigr)=0$ and the difference belongs to $C_0(\mathbb R^3)$. In the Fourier representation its multiplier is $|\xi|^{2s}$, so its Fourier transform is supported at $\xi=0$; hence it is a polynomial, boundedness forces a constant, and vanishing at infinity forces $0$. Thus $\tilde u=T(\tilde u)$, and the contraction has the unique fixed point $u$. This proves part 1 of Theorem 1.1.

---

## 4. The minimal sphere outside the source

We now use the radial profile and $R=a+\varepsilon/2$. Since $R>a-\varepsilon/2$, $\psi$ is $C^\infty$ near $|x|=R$ and at every $r>a-\varepsilon/2$.

### 4.1 The derivative comparison at $R$

Write $\sigma:=g\psi^5$. Because $1\le\psi\le1.1$, we have $\sigma\ge g$ pointwise. For $y\in\operatorname{supp}g$ one has $|y|\le a-\varepsilon/2<R$, hence $R-e\cdot y\ge\varepsilon>0$. From the derivative formula (2.4),
$$\psi'(R)
=-\frac{q}{\kappa_s}\int_{\mathbb R^3}
\frac{R-e\cdot y}{|Re-y|^{q+2}}\,\sigma(y)\,dy
\le -\frac{q}{\kappa_s}\int_{\mathbb R^3}
\frac{R-e\cdot y}{|Re-y|^{q+2}}\,g(y)\,dy
=v'(R).
\tag{4.1}$$
Combining with Lemma 3.1 gives
$$\psi'(R)\le -D(q)\,\mu\,\varepsilon^{1-q}. \tag{4.2}$$

### 4.2 Negativity of $\mathcal A'(R)$

For the conformally flat radial metric
$$\gamma=\psi(r)^4\bigl(dr^2+r^2d\Omega_2^2\bigr)
=d\ell^2+\mathcal A(r)^2d\Omega_2^2,\qquad
d\ell=\psi(r)^2dr,\quad \mathcal A(r)=r\psi(r)^2, \tag{4.3}$$
a rotational sphere $r=\mathrm{const}$ is minimal iff $\mathcal A'(r)=0$ (its mean curvature is $2\mathcal A'(r)/(\mathcal A\psi^2)$). By (4.2), $R\ge a$, and $\psi(R)\le11/10$,
$$\psi(R)+2R\psi'(R)
\le\frac{11}{10}-2aD(q)\mu\,\varepsilon^{1-q}. \tag{4.4}$$
We claim that the last expression is strictly negative. Recall $L(q)=\kappa_sD(q)/55$, so $2D(q)B_0\kappa_s=\frac{11}{10}L(q)$. Substituting (1.10) and $\varepsilon=\delta a$:

* If $1<q<2$,
  $$2aD\mu\varepsilon^{1-q}
  =\frac{2D B_0\kappa_s}{P_-(q)}\,\delta^{1-q}
  =\frac{\frac{11}{10}L(q)}{P_-(q)\,\delta^{q-1}}.$$
  Since $\delta\le\delta_*(q)\le\frac12(L/P_-)^{1/(q-1)}$,
  $\delta^{q-1}\le2^{-(q-1)}L/P_-<L/P_-$, and the expression exceeds $11/10$.

* If $q=2$,
  $$2aD\mu\varepsilon^{-1}
  =\frac{\frac{11}{10}L(2)}{\delta P_2(\delta)}.$$
  For $0<\delta\le1/4$ one has the elementary inequality
  $\delta\log(3/\delta)\le3\sqrt{\delta}$ (write $\delta=t^2$, $t\le1/2$, and use $\log(3/t^2)\le3/t$). Hence
  $$\delta P_2(\delta)
  =76\pi\delta+8\pi\delta\log(3/\delta)
  \le38\pi\sqrt{\delta}+24\pi\sqrt{\delta}
  =62\pi\sqrt{\delta}.$$
  Because $\delta\le\frac12(L/(62\pi))^2$, we get
  $\delta P_2(\delta)<L/\sqrt2<L$.

* If $2<q<3$,
  $$2aD\mu\varepsilon^{1-q}
  =\frac{2D B_0\kappa_s}{P_+(q)}\,\delta^{-1}
  =\frac{\frac{11}{10}L(q)}{P_+(q)\,\delta},$$
  and $\delta\le\frac12 L/P_+$ gives a value at least $11/5>11/10$.

In all three cases,
$\psi(R)+2R\psi'(R)<0$, and therefore
$$\mathcal A'(R)=\psi(R)\bigl[\psi(R)+2R\psi'(R)\bigr]<0. \tag{4.5}$$
This proves part 2.

### 4.3 Existence of the minimal sphere

Let $\sigma=g\psi^5$; it is bounded and supported in $B(0,a)$. For $|x|=r\ge2a$, Lemma 2.1(a) gives
$$|\psi(x)-1|=|K_s\sigma(x)|=O(r^{-q}), \tag{4.6}$$
and the exterior gradient estimate (the proof of (2.3) applied to $\nabla K_s\sigma$ in (2.4)) gives
$$|\nabla\psi(x)|=O(r^{-q-1}). \tag{4.7}$$
Since $\psi$ is radial, for $r\ge2a$,
$$\psi(r)=1+O(r^{-q}),\qquad
\psi'(r)=O(r^{-q-1}),\qquad
\mathcal A'(r)=\psi(r)^2+2r\psi(r)\psi'(r)
=1+O(r^{-q})\longrightarrow1. \tag{4.8}$$
Both $\psi$ and $\mathcal A'$ are continuous on $(a-\varepsilon/2,\infty)$; in particular $\mathcal A'$ is continuous on $[R,\infty)$. Since $\mathcal A'(R)<0$ and $\mathcal A'(r)>0$ for all sufficiently large $r$, the connected component of $\{r>R:\mathcal A'(r)<0\}$ containing a right-neighbourhood of $R$ is a bounded open interval $(c,d)$ with $d\in(R,\infty)$. Then $\mathcal A'(d)=0$, $\mathcal A'<0$ immediately to the left of $d$, and $\mathcal A'\ge0$ immediately to the right. Thus $r=r_h:=d>R>a$ is a strict local minimum of $\mathcal A$ and hence a rotational minimal sphere strictly outside $\operatorname{supp}g$. Its area is $4\pi\mathcal A(r_h)^2$. This proves part 3.

---

## 5. Arbitrarily strong smooth sources

From (1.7) and (3.2), $g\ge(\mu/\varepsilon)e^{-1/3}$ on
$r\in[a-7\varepsilon/8,a-5\varepsilon/8]$, an annulus of radial width $\varepsilon/4$. Since $\varepsilon\le a/4$, its inner radius satisfies $a-7\varepsilon/8\ge25a/32$. Its volume is at least
$$4\pi\left(\frac{25a}{32}\right)^2\frac{\varepsilon}{4}
=\pi\left(\frac{25a}{32}\right)^2\varepsilon.$$
Therefore
$$Q=\int_{\mathbb R^3}g\,dx
\ge\frac{\mu}{\varepsilon}e^{-1/3}\,
\pi\left(\frac{25a}{32}\right)^2\varepsilon
=\pi e^{-1/3}\mu\left(\frac{25a}{32}\right)^2. \tag{5.1}$$
Also $\Phi(0)=1$ at $r=a-3\varepsilon/4$, so
$\|g\|_\infty=\mu/\varepsilon$. This is (1.14).

Now choose sequences:

* **$1<q<2$.** Let $\delta:=a^{-4}$ (so $\varepsilon=a^{-3}$). For $a$ large enough, $\delta\le\delta_*(q)$. Then
  $\mu=B_0\kappa_s a^{q-2}/P_-(q)$,
  $$Q\ge \text{const}(q)\,a^{q}\to\infty\quad(q>1),
  \qquad
  \|g\|_\infty=\frac{\mu}{\varepsilon}
  =\text{const}(q)\,a^{q+1}\to\infty.$$

* **$q=2$.** Let $\delta:=a^{-2}$ (so $\varepsilon=a^{-1}$). Then
  $P_2(\delta)=76\pi+8\pi\log(3a^2)=O(\log a)$ and
  $\mu=B_0\kappa_s/P_2(\delta)\asymp1/\log a$. Hence
  $$Q\ge\text{const}\,\frac{a^2}{\log a}\to\infty,
  \qquad
  \|g\|_\infty=\frac{\mu}{\varepsilon}
  \asymp\frac{a}{\log a}\to\infty.$$

* **$2<q<3$.** Take $\delta:=a^{-p}$ with $p:=(q-1)/(q-2)=1+1/(q-2)>1$, so
  $\varepsilon=a^{-1/(q-2)}$. Then
  $\mu=B_0\kappa_s\varepsilon^{q-2}/P_+(q)
  =B_0\kappa_s a^{-1}/P_+(q)\asymp a^{-1}$, and
  $$Q\ge\text{const}(q)\,a\to\infty,
  \qquad
  \|g\|_\infty=\frac{\mu}{\varepsilon}
  =\text{const}(q)\,a^{(3-q)/(q-2)}\to\infty,$$
  because $3-q>0$.

In all cases $\delta\to0$, so for all sufficiently large $a$ the condition
$\delta\le\delta_*(q)$ holds (and $\varepsilon=\delta a\le a/4$ holds as well). Finally, since $1\le\psi\le11/10$, we have $Q\le Q_{\rm eff}=\int g\psi^5\le(11/10)^5Q$, so $Q_{\rm eff}\to\infty$ too. This proves part 4.

---

## 6. Why the archived $s>1/2$ restriction was not removable by its constant

The archived thin-shell estimate used the explicit constant
$C_q=4\pi\,3^{2-q}/(2-q)$ for $q\in(1,2)$. The obstruction at $q\ge2$ is structural, not merely a failed algebra step.

**Proposition 6.1 (failure of any $\varepsilon a^{2-q}$ bound for $q>2$).** *Let $2<q<3$, $a>0$, $0<\varepsilon\le a/4$, and put $x_0:=(a-\varepsilon/2)e$, $|e|=1$. Then*
$$\int_{a-\varepsilon<|y|<a}|x_0-y|^{-q}\,dy
\ge \frac{4\pi}{3-q}\left(\frac{\varepsilon}{4}\right)^{3-q}
=:L_q\,\varepsilon^{3-q}. \tag{6.1}$$
*Consequently, for every constant $C>0$ (in particular for any positive replacement of $C_q$),*
$$\sup_{x\in\mathbb R^3}\int_{a-\varepsilon<|y|<a}|x-y|^{-q}\,dy
\not\le C\,\varepsilon\,a^{2-q}
\quad\text{for all small }\varepsilon/a. \tag{6.2}$$
*Moreover $C_q<0$ for $2<q<3$, while the left side of (6.1) is positive; at $q=2$ the archived formula has a zero denominator.*

**Proof.** The ball $B(x_0,\varepsilon/4)$ is contained in the shell
$a-\varepsilon<|y|<a$: indeed its radii lie between
$a-\varepsilon/2-\varepsilon/4=a-3\varepsilon/4$ and
$a-\varepsilon/2+\varepsilon/4=a-\varepsilon/4$. Hence
$$
\int_{a-\varepsilon<|y|<a}|x_0-y|^{-q}\,dy
\ge\int_{B(x_0,\varepsilon/4)}|x_0-y|^{-q}\,dy
=4\pi\int_0^{\varepsilon/4}r^{2-q}\,dr
=\frac{4\pi}{3-q}\left(\frac{\varepsilon}{4}\right)^{3-q}.$$
For fixed $C>0$, the ratio of this lower bound to $C\varepsilon a^{2-q}$ equals
$\frac{4\pi}{C(3-q)4^{3-q}}(a/\varepsilon)^{q-2}\to\infty$ as $\varepsilon/a\to0$. For $2<q<3$, $2-q<0$ and $3^{2-q}>0$, so $C_q=4\pi3^{2-q}/(2-q)<0$. $\square$

Thus the two genuinely new estimates for the lower half of the order range are the logarithmic bound at $q=2$ and the $\varepsilon^{3-q}$ bound for $2<q<3$ in Lemma 2.2. They are exactly what allow the choice (1.10) of $\mu$ (which now depends on $\varepsilon$) and force the throat for $0<s\le1/2$ as well.

---

## 7. Verification, scope, and limitations

### 7.1 Deterministic checks

The script `verify.py` performs the following checks and ends with `ALL CHECKS PASSED`:

1. For nine values of $s\in(0,1)$ covering all three regimes, verifies $\kappa_s,D(q),L(q),\delta_*(q)>0$, the identity $L=\kappa_sD/55$, and $\delta_*\le1/8$.
2. Checks the fixed-point inequalities $B_0(1+\eta)^5\le\eta$ and $5B_0(1+\eta)^4<1$.
3. At $\delta=\delta_*(q)/2$, $a=1$, verifies the potential bound $\|K_sg\|_\infty\le B_0$ and the strict throat inequality $2aD\mu\varepsilon^{1-q}>11/10$ in every regime.
4. Numerically evaluates the exact angular-average integral (2.10)--(2.11) and the radial shell integral (2.12) on a grid of radii for seven $q\in(1,3)$ and four shell thicknesses, confirming the uniform bounds (2.6).
5. Numerically computes $v'(R)$ for $q=1.5,2,2.5$ at $\delta=0.05$ and confirms $v'(R)\le-D(q)\varepsilon^{1-q}$; it also checks the geometric subset integral (3.7) and the exact identity relating it to $D(q)$.
6. Samples the geometric subset (3.5) and confirms it lies in the shell and in the plateau $\{|u|\le1/2\}$ where $\Phi\ge e^{-1/3}$.
7. Checks the concrete archived-bound counterexample $q=5/2$, $a=1$, $\varepsilon=1/100$, and the divergence of the ratio in (6.2).
8. Evaluates the explicit strong-source sequences and confirms $Q>1$, $\|g\|_\infty>1$, $\delta\le\delta_*$, and $\varepsilon\le a/4$.

### 7.2 Scope and limitations

* **Range of $s$.** The theorem covers every $0<s<1$, i.e. $1<q<3$. It does not cover $s=0$ (where $A_0$ is the identity and the model degenerates) or $s\ge1$. The constants $D(q)$ and $P_\pm(q)$ degenerate as $q\to1$ or $q\to3$; no uniformity in $s$ near the endpoints is claimed.
* **Special smooth shell, not arbitrary smooth source.** The theorem constructs an explicit smooth radial shell density. It does not prove that every smooth source with large total charge creates a throat, nor does it give a sharp minimal-charge threshold for a prescribed smooth density. The fixed-point condition $\|K_sg\|_\infty\le B_0$ is sufficient, not necessary.
* **Small solution only.** Uniqueness is proved only inside the closed ball $\|\psi-1\|_\infty\le1/10$; other large solutions, if any, are not addressed.
* **Regularity.** For $q>2$ (i.e. $s<1/2$) the Riesz potential of a bounded density need not be $C^1$ inside the source; we only claim continuity on $\mathbb R^3$ and $C^\infty$ regularity outside the support, which is all that is needed for the areal-radius derivative at $R$ and at infinity. For $q<2$ the solution is in fact $C^1$ globally, but this is not used.
* **Minimal sphere.** We prove existence of at least one rotational minimal sphere strictly outside the source. We do not prove uniqueness of the outermost minimal sphere, stability under non-rotational variations, or any global mass/Penrose inequality.
* **Fixed conformally flat chart.** As in archived Part VI and iv/m5, $A_s$ is the Euclidean Riesz fractional Laplacian in isotropic coordinates. The archived dilation obstruction remains; this is not a covariant fractional Yamabe construction.
* **Lorentzian evolution and thermodynamics.** The result concerns time-symmetric Riemannian initial data only; no Lorentzian evolution, Hawking temperature, or surface gravity is assigned.
* **Literature priority.** All function-theoretic estimates are proved directly here; no priority in the fractional-gravity or fractional-Yamabe literature is claimed.
