# Critical-order boundary dichotomy for fractional Dirichlet Laplacians on an interval

**Member:** m8, swarm smy3j7b6h  
**Scope and status.** This report gives a self-contained, rigorous comparison, at the critical order $s=1/2$ in one space dimension, between the integral (restricted) fractional Laplacian and the spectral fractional Dirichlet Laplacian on $(-1,1)$, both subject to zero Dirichlet data, with the same explicit constant right-hand side $f\equiv1$. Exact closed-form solutions are obtained when possible; for the spectral operator the exact Fourier series has a computable boundary expansion. The main new quantitative outcomes are: (i) the exact boundary coefficients $\sqrt2\,\delta^{1/2}$ and $(2/\pi)\delta\log(1/\delta)$; (ii) exact global invariants involving $\pi$, $G$, and $\zeta(3)$; and (iii) sharp Sobolev thresholds $1$ and $3/2$ for the zero extensions of the two solutions, although both lie in the same critical form domain $H_{00}^{1/2}(-1,1)$. Statements are mathematical only; no physical replacement or literature-priority claim is made.

---

## 1. Definitions, normalizations, function spaces

Let $\Omega=(-1,1)$ and let $d(x)=\operatorname{dist}(x,\partial\Omega)=1-|x|$ for $x\in\Omega$. All coordinates below are dimensionless on this fixed interval. Scaling to $(-R,R)$ is stated in Remark 1.1.

### 1.1 Integral (restricted) fractional Laplacian

For $0<s<1$ in dimension $n=1$, the symmetric fractional Laplacian is
$$
(-\Delta)^s u(x)
 =C_{1,s}\,\mathrm{p.v.}\int_{\mathbb R}
 \frac{u(x)-u(y)}{|x-y|^{1+2s}}\,dy,
 \qquad
 C_{1,s}=\frac{2^{2s}s\,\Gamma(s+\tfrac12)}
 {\sqrt\pi\,\Gamma(1-s)}.
 \tag{1.1}
$$
At $s=\tfrac12$,
$$
C_{1,1/2}=\frac{2\cdot \tfrac12\,\Gamma(1)}{\sqrt\pi\,\Gamma(1/2)}
 =\frac1\pi .
\tag{1.2}
$$
Thus, for $x\in\Omega$,
$$
A_Iu(x):=(-\Delta)^{1/2}_{\mathrm{int}}u(x)
 =\frac1\pi\,\mathrm{p.v.}\int_{\mathbb R}
 \frac{u(x)-u(y)}{(x-y)^2}\,dy,
 \qquad u\equiv0\ \text{on }\mathbb R\setminus\Omega .
\tag{1.3}
$$
Equivalently, $A_I$ is the operator associated with the closed form
$$
\mathcal E_I(u,v)=\frac{1}{2\pi}
 \int_{\mathbb R}\int_{\mathbb R}
 \frac{(u(x)-u(y))(v(x)-v(y))}{(x-y)^2}\,dx\,dy,
\tag{1.4}
$$
on the homogeneous space of functions vanishing on $\mathbb R\setminus\Omega$ in $H^{1/2}(\mathbb R)$. The corresponding form domain is the critical Lions--Magenes space
$$
H_{00}^{1/2}(\Omega)
 =\left\{u\in H^{1/2}(\Omega):
 \int_\Omega\frac{|u(x)|^2}{d(x)}\,dx<\infty\right\},
\tag{1.5}
$$
identified with functions in $H^{1/2}(\mathbb R)$ supported in $\overline\Omega$. On $\mathbb R$, the Fourier multiplier of $(-\Delta)^{1/2}$ is $|\xi|$ for the convention $\widehat u(\xi)=\int_{\mathbb R}e^{-ix\xi}u(x)\,dx$.

### 1.2 Spectral fractional Dirichlet Laplacian

Let $-\Delta_D$ be the Dirichlet Laplacian on $L^2(\Omega)$. Its eigenpairs are
$$
\lambda_n=\left(\frac{n\pi}{2}\right)^2,\qquad
\varphi_n(x)=\sin\!\left(\frac{n\pi(x+1)}2\right),\qquad n=1,2,\dots,
\tag{1.6}
$$
with $\{\varphi_n\}$ orthonormal in $L^2(\Omega)$. The spectral fractional Laplacian of order $s=1/2$ is
$$
A_S:=(-\Delta_D)^{1/2},\qquad
A_Su=\sum_{n=1}^\infty
 \lambda_n^{1/2}\,\langle u,\varphi_n\rangle\,\varphi_n
 =\sum_{n=1}^\infty\frac{n\pi}{2}\,
 \langle u,\varphi_n\rangle\,\varphi_n ,
\tag{1.7}
$$
with operator domain
$$
D(A_S)=\left\{u\in L^2(\Omega):
 \sum_{n=1}^\infty \lambda_n\,|\langle u,\varphi_n\rangle|^2<\infty\right\}.
\tag{1.8}
$$
Its form domain is again $H_{00}^{1/2}(\Omega)$ (with an equivalent spectral norm); the boundary condition is encoded by the Dirichlet basis rather than by exterior values.

### 1.3 Sobolev spaces

For $t\ge0$, $H^t(\mathbb R)$ is the Bessel-potential Sobolev space. For $0<t<1$ its seminorm is
$$
[v]_{H^t(\mathbb R)}^2
 =\int_{\mathbb R}\int_{\mathbb R}
 \frac{|v(x)-v(y)|^2}{|x-y|^{1+2t}}\,dx\,dy .
\tag{1.9}
$$
If $u$ is defined on $\Omega$, $E_0u$ denotes extension by zero to $\mathbb R$. We write $u\in H^t(\mathbb R)$ below as shorthand for $E_0u\in H^t(\mathbb R)$ when no confusion is possible.

**Remark 1.1 (scaling and dimensions).** The choice $\Omega=(-1,1)$ fixes the length unit. On $(-R,R)$, set $x=RX$ and $u_R(x)=R\,u_1(x/R)$. Since $A_I$ and $A_S$ have order one, they scale as $R^{-1}$, and $u_R$ solves the same unit-forcing problem. Thus the integral solution on $(-R,R)$ is $\sqrt{R^2-x^2}$, with boundary coefficient $\sqrt{2R}$, and the spectral logarithmic coefficient transforms as $u_R(R-\delta)=\frac{2\delta}{\pi}\log\frac{4R}{\pi\delta}+O(\delta)$. All dimensions are therefore consistent: operator order $1$ has dimension inverse length and the solution amplitude has dimension length when $f\equiv1$.

---

## 2. Main exact solutions

### Theorem 2.1 (Integral fractional Laplacian: explicit algebraic solution)

Define
$$
u_I(x)=
\begin{cases}
\sqrt{1-x^2},& |x|<1,\\[2mm]
0,& |x|\ge1.
\end{cases}
\tag{2.1}
$$
Then $u_I\in H_{00}^{1/2}(\Omega)$ and
$$
A_Iu_I(x)=1\qquad\text{for every }x\in(-1,1),
\tag{2.2}
$$
where $A_I$ is normalized by (1.3). Moreover $u_I$ is the unique weak solution in $H_{00}^{1/2}(\Omega)$ and, near the right endpoint $\delta=1-x\downarrow0$,
$$
u_I(1-\delta)=\sqrt{2\delta-\delta^2}
 =\sqrt{2\delta}\left(1-\frac{\delta}{4}+O(\delta^2)\right),
\tag{2.3}
$$
so that
$$
\delta^{-1/2}u_I(1-\delta)\longrightarrow \sqrt2,
\qquad
u_I'(1-\delta)=-\frac{1}{\sqrt{2\delta}}+O(\delta^{1/2}).
\tag{2.4}
$$
The same expansion holds at $x=-1+\delta$ by symmetry.

#### Proof

Let $\mathbb H^+=\{z=x+it:t>0\}$. Since $1-z^2$ has no zero in $\mathbb H^+$ and $\mathbb H^+$ is simply connected, there is an analytic square root $q$ on $\mathbb H^+$ determined by $q(it)>0$ for $t>0$. Then
$$
q(z)^2=1-z^2,\qquad
q(z)=-iz+O(z^{-1})\quad (|z|\to\infty,\ \operatorname{Im}z\ge0).
\tag{2.5}
$$
Indeed, the sign is fixed on the positive imaginary axis where $q(it)=\sqrt{1+t^2}$ and $-i(it)=t>0$. On real boundary values,
$$
q(x)=
\begin{cases}
+\sqrt{1-x^2},& |x|<1,\\
\text{purely imaginary},& |x|>1.
\end{cases}
\tag{2.6}
$$
Define
$$
F(z)=iz+q(z),\qquad w(x,t)=\operatorname{Re}F(x+it).
\tag{2.7}
$$
Then $w$ is harmonic in $\mathbb H^+$, bounded because $F(z)=O(z^{-1})$ at infinity by (2.5), and its continuous boundary value is
$$
w(x,0)=\operatorname{Re}q(x)=u_I(x).
\tag{2.8}
$$
By uniqueness of the bounded Poisson extension in the upper half-plane,
$$
w(x,t)=\frac1\pi\int_{\mathbb R}\frac{t}{(x-y)^2+t^2}\,u_I(y)\,dy.
\tag{2.9}
$$
Let us record the boundary Dirichlet-to-Neumann calculation. Putting $r=y-x$, one has
$$
-\partial_t w(x,t)=\frac1\pi\int_{\mathbb R}
 \frac{t^2-r^2}{(r^2+t^2)^2}\,[u(x+r)-u(x)]\,dr,
\tag{2.10}
$$
where we subtracted $u(x)$ since the kernel integrates to zero. For $u\in C^2$ near $x$ and compactly supported, the limit $t\downarrow0$ gives
$$
-\lim_{t\downarrow0}\partial_t w(x,t)
 =\frac1\pi\,\mathrm{p.v.}\int_{\mathbb R}
 \frac{u(x)-u(y)}{(x-y)^2}\,dy.
\tag{2.11}
$$
Now $F'(z)=i+q'(z)=i-\dfrac{z}{q(z)}$. For $x\in(-1,1)$, $q(x)>0$ and
$$
F'(x)=i-\frac{x}{\sqrt{1-x^2}},
\qquad \operatorname{Im}F'(x)=1.
\tag{2.12}
$$
Because $F$ is analytic and $F'=w_x-i w_t$ along the boundary (from the Cauchy--Riemann equations), (2.12) yields $-\partial_t w(x,0+)=1$. Combining with (2.11) proves (2.2) pointwise. The expansion (2.3)--(2.4) follows by Taylor expansion of $\sqrt{2\delta-\delta^2}$. Strict convexity of the Dirichlet form (1.4) gives uniqueness. Membership in $H_{00}^{1/2}(\Omega)$ is proved in Theorem 4.1 below. $\square$

---

### Theorem 2.2 (Spectral fractional Laplacian: exact series and logarithmic boundary layer)

For $x\in(-1,1)$, define
$$
u_S(x)=\frac{8}{\pi^2}\sum_{m=0}^{\infty}
 \frac{\sin\!\left(\frac{(2m+1)\pi(x+1)}2\right)}{(2m+1)^2}
 =\frac{8}{\pi^2}\sum_{m=0}^{\infty}
 \frac{(-1)^m\cos\!\left(\frac{(2m+1)\pi x}{2}\right)}{(2m+1)^2}.
\tag{2.13}
$$
Then the series converges absolutely and uniformly on $[-1,1]$, $u_S$ is the unique solution of
$$
A_Su_S=1\quad\text{in }\Omega,
\qquad u_S(\pm1)=0,
\tag{2.14}
$$
and $u_S$ is even. As $\delta=1-x\downarrow0$,
$$
\boxed{\;
u_S(1-\delta)
 =\frac{2\delta}{\pi}\left(\log\frac{4}{\pi\delta}+1\right)
 -\frac{\pi}{72}\delta^3
 -\frac{7\pi^3}{57600}\delta^5+O(\delta^7).
\;}
\tag{2.15}
$$
Equivalently,
$$
u_S(1-\delta)
 =\frac{2}{\pi}\,\delta\log\frac1\delta
 +\frac{2}{\pi}\left(1+\log\frac4\pi\right)\delta
 +O(\delta^3),
\tag{2.16}
$$
and
$$
\frac{u_S(1-\delta)}{\delta\log(1/\delta)}\longrightarrow\frac2\pi,
\qquad
u_S'(1-\delta)
 =-\frac{2}{\pi}\log\frac{4}{\pi\delta}+O(\delta^2).
\tag{2.17}
$$
The same value and derivative asymptotics hold at $x=-1+\delta$ with the sign of the inner derivative reversed.

#### Proof

Let $b_n=\langle1,\varphi_n\rangle$. Using $y=x+1\in(0,2)$,
$$
b_n=\int_0^2\sin\!\left(\frac{n\pi y}{2}\right)dy
 =\frac{2}{n\pi}\bigl(1-(-1)^n\bigr)
 =\begin{cases}\dfrac{4}{n\pi},& n\text{ odd},\\[2mm]0,&n\text{ even}.\end{cases}
\tag{2.18}
$$
Since the eigenvalue of $A_S$ on $\varphi_n$ is $(n\pi/2)$, the unique spectral solution has coefficients
$$
\langle u_S,\varphi_{2m+1}\rangle
 =\frac{b_{2m+1}}{(2m+1)\pi/2}
 =\frac{8}{\pi^2(2m+1)^2}.
\tag{2.19}
$$
Absolute and uniform convergence follow from $\sum(2m+1)^{-2}<\infty$. The second identity in (2.13) uses
$\sin((2m+1)\pi(x+1)/2)=(-1)^m\cos((2m+1)\pi x/2)$.

It remains to sum the boundary series. Put $\alpha=\pi\delta/2\in(0,\pi)$. For odd $n$,
$$
\sin(n\pi-n\alpha)=\sin(n\alpha),
$$
so
$$
u_S(1-\delta)=\frac{8}{\pi^2}S(\alpha),
\qquad
S(\alpha):=\sum_{m=0}^{\infty}
 \frac{\sin((2m+1)\alpha)}{(2m+1)^2}.
\tag{2.20}
$$
We claim that
$$
S(\alpha)=\frac12\int_0^\alpha
 \log\cot\frac t2\,dt,\qquad 0<\alpha<\pi.
\tag{2.21}
$$
Indeed, from the standard Fourier series
$-\log(2\sin(t/2))=\sum_{n\ge1}\cos(nt)/n$, subtracting its even part gives
$$
\sum_{m=0}^{\infty}\frac{\cos((2m+1)t)}{2m+1}
 =-\log\!\left(2\sin\frac t2\right)
 +\frac12\log(2\sin t)
 =\frac12\log\cot\frac t2,
\tag{2.22}
$$
for $0<t<\pi$. Integrating from $0$ to $\alpha$ (justified by Abel summation with coefficients $r^{2m+1}\uparrow1$, or equally by the dilogarithm identity $S(\alpha)=\operatorname{Im}[\operatorname{Li}_2(e^{i\alpha})-\frac14\operatorname{Li}_2(e^{2i\alpha})]$) yields (2.21).

Now use the Laurent expansion
$$
\cot z=\frac1z-\frac z3-\frac{z^3}{45}+O(z^5).
$$
With $z=t/2$,
$$
\frac t2\cot\frac t2
 =1-\frac{t^2}{12}-\frac{t^4}{720}+O(t^6),
$$
and therefore
$$
\frac12\log\cot\frac t2
 =\frac12\log\frac2t
 -\frac{t^2}{24}
 -\frac{7t^4}{2880}+O(t^6).
\tag{2.23}
$$
Integrating termwise from $0$ to $\alpha$ gives
$$
S(\alpha)=\frac{\alpha}{2}\log\frac{2}{\alpha}
 +\frac{\alpha}{2}
 -\frac{\alpha^3}{72}
 -\frac{7\alpha^5}{14400}+O(\alpha^7).
\tag{2.24}
$$
Inserting $\alpha=\pi\delta/2$ into (2.20) yields (2.15). Differentiating with respect to $\delta$ in (2.15) and using $u_S'(1-\delta)=-d/d\delta\,u_S(1-\delta)$ yields (2.17). $\square$

---

## 3. Exact global invariants and pointwise diagnostic values

### Proposition 3.1

For the solutions $u_I$ and $u_S$ of Theorems 2.1 and 2.2, with all integrals over $(-1,1)$,
$$
\begin{aligned}
u_I(0)&=1, &
\int_\Omega u_I(x)\,dx&=\frac{\pi}{2}, &
\|u_I\|_{L^2(\Omega)}^2&=\frac43,\\[1mm]
u_S(0)&=\frac{8G}{\pi^2}, &
\int_\Omega u_S(x)\,dx&=\frac{28\,\zeta(3)}{\pi^3}, &
\|u_S\|_{L^2(\Omega)}^2&=\frac23,
\end{aligned}
\tag{3.1}
$$
where $G=\sum_{m=0}^\infty(-1)^m/(2m+1)^2$ is Catalan's constant. Moreover, the quadratic-form energies coincide with the forcing integrals:
$$
\langle A_Iu_I,u_I\rangle=\int_\Omega u_I=\frac{\pi}{2},
\qquad
\langle A_Su_S,u_S\rangle=\int_\Omega u_S
 =\frac{28\zeta(3)}{\pi^3}.
\tag{3.2}
$$

#### Proof

The identities for $u_I$ are immediate from (2.1). For $u_S$, at $x=0$ the cosine series gives
$$
u_S(0)=\frac{8}{\pi^2}\sum_{m=0}^\infty\frac{(-1)^m}{(2m+1)^2}
 =\frac{8G}{\pi^2}.
$$
Parseval's identity with $\langle u_S,\varphi_{2m+1}\rangle=8/[\pi^2(2m+1)^2]$ and the coefficient (2.18) gives
$$
\int_\Omega u_S
 =\sum_{m=0}^\infty
 \frac{4}{(2m+1)\pi}\frac{8}{\pi^2(2m+1)^2}
 =\frac{32}{\pi^3}\sum_{m=0}^\infty\frac1{(2m+1)^3}
 =\frac{32}{\pi^3}\left(1-\frac18\right)\zeta(3)
 =\frac{28\zeta(3)}{\pi^3}.
$$
Similarly,
$$
\|u_S\|_2^2
 =\sum_{m=0}^\infty\frac{64}{\pi^4(2m+1)^4}
 =\frac{64}{\pi^4}\left(1-\frac1{16}\right)\frac{\pi^4}{90}
 =\frac23.
$$
Equation (3.2) is the identity $\langle A^{1/2}u,u\rangle=\langle1,u\rangle$ for the respective self-adjoint operators. $\square$

Numerically, $u_S(0)=0.7424537454\ldots<1=u_I(0)$,
$\int u_S=1.0855090289\ldots<\pi/2=1.5707963268\ldots$, and
$\|u_S\|_2^2=2/3<4/3=\|u_I\|_2^2$. Thus the two solutions differ quantitatively, not only by boundary terms.

---

## 4. Sharp Sobolev thresholds and critical trace spaces

We first isolate the endpoint model calculation.

### Lemma 4.1 (Endpoint singularities in fractional Sobolev spaces)

Let $\chi\in C_c^\infty(\mathbb R)$ equal $1$ near $0$.

1. For $\beta>0$, put $f_\beta(x)=\chi(x)x_+^\beta$, where $x_+=x$ for $x>0$ and $0$ otherwise. For $0<t<1$,
   $$
   f_\beta\in H^t(\mathbb R)
   \quad\Longleftrightarrow\quad
   t<\beta+\frac12 .
   \tag{4.1}
   $$
2. Let $g(x)=\chi(x)\mathbf1_{x>0}\log(1/x)$. Then for $0\le\sigma<1$,
   $$
   g\in H^\sigma(\mathbb R)
   \quad\Longleftrightarrow\quad
   \sigma<\frac12 .
   \tag{4.2}
   $$

#### Proof

Only the neighborhood of $0$ contributes after localizing. For $f_\beta$, consider the cross-boundary part of the seminorm (1.9), with $x>0$ and $y=-s<0$:
$$
I_{\mathrm{cross}}(t)
 =\int_0^\varepsilon\int_0^\varepsilon
 \frac{x^{2\beta}}{(x+s)^{1+2t}}\,ds\,dx.
\tag{4.3}
$$
For $t>0$,
$$
\int_0^\varepsilon (x+s)^{-1-2t}\,ds
 =\frac{1}{2t}\bigl(x^{-2t}-(x+\varepsilon)^{-2t}\bigr)
 \asymp x^{-2t}
 \quad(x\downarrow0),
\tag{4.4}
$$
so $I_{\mathrm{cross}}(t)<\infty$ exactly when $2\beta-2t>-1$, i.e. $t<\beta+\tfrac12$; at equality the integral is logarithmically divergent. The part with $x,y>0$ is handled by the substitution $(x,y)=(\rho,\rho z)$; it yields the same convergence condition $\int_0\rho^{2\beta-2t}\,d\rho<\infty$, while the part away from $0$ is smooth. This proves (4.1).

For $g$, the cross-boundary contribution is
$$
\int_0^\varepsilon\int_0^\varepsilon
\frac{|\log(1/x)|^2}{(x+s)^{1+2\sigma}}\,ds\,dx,
$$
whose inner integral behaves as $x^{-2\sigma}$ for $\sigma>0$. It is finite exactly when $\int_0|\log x|^2x^{-2\sigma}\,dx<\infty$, i.e. $\sigma<\tfrac12$; at $\sigma=\tfrac12$ it diverges as $\int|\log x|^2x^{-1}\,dx$. The same scaling controls the same-half-axis region, and the rest is smooth. At $\sigma=0$, $g\in L^2$ because $|\log x|^2$ is integrable. $\square$

### Theorem 4.2 (Sharp regularity dichotomy)

Let $E_0$ denote extension by zero from $\Omega=(-1,1)$ to $\mathbb R$.

1. For $u_I=\sqrt{1-x^2}\,\mathbf1_{(-1,1)}$:
   $$
   u_I\in H_{00}^{1/2}(\Omega),\qquad
   E_0u_I\in H^t(\mathbb R)\ \text{for every }0\le t<1,
   \qquad
   E_0u_I\notin H^1(\mathbb R).
   \tag{4.5}
   $$
   Thus the maximal Sobolev regularity threshold is exactly $t=1$.

2. For $u_S$ from (2.13):
   $$
   u_S\in H_0^1(\Omega),\qquad
   E_0u_S\in H^t(\mathbb R)\ \text{for every }0\le t<\frac32,
   \qquad
   E_0u_S\notin H^{3/2}(\mathbb R).
   \tag{4.6}
   $$
   Thus the maximal Sobolev regularity threshold is exactly $t=3/2$.

In particular, both solutions belong to the same critical form domain $H_{00}^{1/2}(\Omega)$ and both are zero at the boundary, but their zero extensions have thresholds separated by exactly $1/2$. Moreover, near the right endpoint,
$$
\frac{u_S(1-\delta)}{u_I(1-\delta)}
 \sim \frac{\sqrt2}{\pi}\,\sqrt\delta\,\log\frac1\delta
 \longrightarrow0.
\tag{4.7}
$$

#### Proof

Membership in $H_{00}^{1/2}(\Omega)$ follows from the weighted characterization (1.5). For $u_I$, near $x=1-\delta$ one has $|u_I|^2\sim2\delta$ while $d\sim\delta$, so the weight integral is bounded; similarly near $-1$. Also $u_I\in H^{1/2}(\mathbb R)$ follows from (4.1) with $\beta=1/2$ and $t=1/2<1$. For $u_S$, $u_S\in H^1(\mathbb R)$ will be shown just below, hence in particular $u_S\in H^{1/2}(\mathbb R)$ and the weight integral is finite because $|u_S|^2/d\sim\delta|\log\delta|^2$ near endpoints.

For $u_I$: near $x=1$ it agrees, up to a smooth factor, with $f_{1/2}$ from Lemma 4.1; the same holds near $x=-1$. Hence $E_0u_I\in H^t(\mathbb R)$ for every $t<1$. On the other hand, its distributional derivative is
$$
(E_0u_I)'(x)=-\frac{x}{\sqrt{1-x^2}}\quad(|x|<1),
\qquad 0\quad(|x|>1),
$$
and
$$
\int_{-1}^{1}\frac{x^2}{1-x^2}\,dx=\infty.
\tag{4.8}
$$
Thus $E_0u_I\notin H^1(\mathbb R)$. Since $H^t(\mathbb R)\subset H^1(\mathbb R)$ for $t\ge1$, there is no regularity above $1$.

For $u_S$: from (2.17), near $x=1-r$ ($r\downarrow0$),
$$
u_S'(1-r)=-\frac{2}{\pi}\log\frac1r+O(1),
\tag{4.9}
$$
and symmetrically $u_S'(-1+r)=\frac{2}{\pi}\log(1/r)+O(1)$. Also $u_S(\pm1)=0$. Since $\int_0|\log r|^2\,dr<\infty$, the weak derivative $E_0(u_S')$ belongs to $L^2(\mathbb R)$ and there is no boundary delta contribution (the traces vanish), so $E_0u_S\in H^1(\mathbb R)$.

Because the derivative behaves near an endpoint like the model function $g$ of Lemma 4.1(2), $u_S'\in H^\sigma(\mathbb R)$ exactly for $\sigma<1/2$. But for $0<\sigma<1$,
$$
E_0u_S\in H^{1+\sigma}(\mathbb R)
 \quad\Longleftrightarrow\quad
 E_0(u_S')\in H^\sigma(\mathbb R).
\tag{4.10}
$$
Hence $E_0u_S\in H^{1+\sigma}(\mathbb R)$ for all $\sigma<1/2$, while $E_0u_S\notin H^{3/2}(\mathbb R)$ because the cross-boundary fractional integral of $u_S'$ diverges at $\sigma=1/2$:
$$
\int_0^\varepsilon\int_0^\varepsilon
\frac{|\log(1/r)|^2}{(r+s)^2}\,ds\,dr
\ \ge\ c\int_0^\varepsilon\frac{|\log r|^2}{r}\,dr
 =\infty.
\tag{4.11}
$$
Sobolev nesting excludes all $t\ge3/2$. This proves (4.6). Finally, (4.7) follows from (2.3) and (2.16). $\square$

---

## 5. Computational verification

The script [`verify.py`](verify.py) uses `mpmath` at 60-decimal precision; its full output is saved in [`verification_output.txt`](verification_output.txt). The checks performed were:

1. **Direct singular-integral evaluation of $A_Iu_I$.** Using an analytic subtraction of the principal-value term,
   $$
   \frac1\pi\mathrm{p.v.}\int_{\mathbb R}\frac{u_I(x)-u_I(y)}{(x-y)^2}\,dy=1
   $$
   was evaluated at $x=-0.8,-0.3,0,0.4,0.9$; the absolute error was below $3\times10^{-22}$ at every point (and $1.6\times10^{-35}$ at $x=0$).

2. **Exact spectral series versus polylogarithm representation.** The partial sums of (2.13) at $N=20000$ odd modes agreed with
   $$
   u_S(x)=\frac{8}{\pi^2}\operatorname{Im}\!\left[
   \operatorname{Li}_2(e^{i\theta})-\frac14\operatorname{Li}_2(e^{2i\theta})\right],
   \quad \theta=\frac{\pi(x+1)}2,
   $$
   to better than $2\times10^{-9}$ at the tested interior points (the residual is the truncation error of the $N=20000$ direct sum). The integrated representation (2.21) agreed with the polylogarithm series to $10^{-61}$.

3. **Boundary expansion.** For $\delta=10^{-2},10^{-3},10^{-4},10^{-5}$, the quantity
   $[u_S(1-\delta)-(2\delta/\pi)(\log(4/(\pi\delta))+1)]/\delta^3$
   approached $-\pi/72=-0.043633231299858\ldots$; after subtracting the cubic term, division by $\delta^5$ approached $-7\pi^3/57600=-0.003768123902\ldots$, confirming (2.15).

4. **Integral boundary profile and exact invariants.** The convergence
   $u_I(1-\delta)/\sqrt{2\delta}\to1$ with next factor $1-\delta/4$ was verified to $O(\delta^2)$, and numerical quadrature confirmed the values in (3.1) to working precision.

5. **Exterior flux sanity check.** From the same analytic extension (2.7), the boundary Dirichlet-to-Neumann density outside $(-1,1)$ on $x>1$ is
   $$
   \operatorname{Im}F'(x)=1-\frac{x}{\sqrt{x^2-1}},
   $$
   whose integral from $1$ to $R$ is $(R-\sqrt{R^2-1})-1\to-1$, cancelling half of the interior flux $\int_{-1}^{1}1\,dx=2$; the other tail gives the second half.

---

## 6. Open points

1. **Exact Green kernel at $s=1/2$.** We obtained the exact solution for $f\equiv1$, but did not derive a closed-form Green kernel $G_{1/2}(x,y)$ on $(-1,1)$ and the corresponding pointwise kernel asymptotic for general $f$.
2. **Two-parameter $(s,x)$ asymptotics.** The precise way the constant in $\delta^{2s}$ ($s<1/2$), $\delta$ ($s>1/2$), and $\delta|\log\delta|$ ($s=1/2$) blows up as $s\to1/2$, and the uniform expansion in $(s,x)$, remain outside this report.
3. **Higher dimensions and balls.** The analogue of the explicit constant $1$ and of the exact coefficient $2/\pi$, and the corresponding Sobolev thresholds in dimension $n\ge2$ or in a ball, are not treated here.
4. **Pointwise ordering.** The global invariants and boundary expansions show $u_S$ and $u_I$ are quantitatively different; a complete elementary proof of pointwise ordering $u_S(x)\le u_I(x)$ on $(-1,1)$ (rather than invoking operator ordering from the literature) was not pursued.
5. **Lower regularity forcing.** For $f$ merely in $H^{-1/2}(\Omega)$ or with boundary singularities, the sharp mapping into weighted boundary spaces requires a separate Besov-space analysis.

---

## 7. Summary of the derived results

- **Exact integral solution:** $A_I\sqrt{1-x^2}\,\mathbf1_{(-1,1)}=1$ with normalization $A_I=(1/\pi)\mathrm{p.v.}\int(u(x)-u(y))/(x-y)^2$ and zero exterior data (Theorem 2.1).
- **Exact spectral solution and layer:** the series (2.13) and its boundary expansion
  $u_S(1-\delta)=\frac{2\delta}{\pi}(\log\frac{4}{\pi\delta}+1)-\frac{\pi}{72}\delta^3-\frac{7\pi^3}{57600}\delta^5+O(\delta^7)$ (Theorem 2.2).
- **Exact constants:** boundary coefficients $\sqrt2$ and $2/\pi$; center values $1$ and $8G/\pi^2$; means $\pi/2$ and $28\zeta(3)/\pi^3$; squared $L^2$ norms $4/3$ and $2/3$ (Proposition 3.1).
- **Sharp Sobolev thresholds:** $1$ for the integral solution and $3/2$ for the spectral solution, despite both belonging to the common critical form domain $H_{00}^{1/2}(-1,1)$ (Theorem 4.2).
