# Hyperbolic fractional perimeter with an intrinsic exponential-cutoff kernel on $\mathbb H^2$: exact nonlocal curvature of horoballs and geodesic balls

**Member:** `m8` — **swarm:** `smy53zv3c` — **direction:** `d9` (DG6, Part IV open point 3).

**Status.** Complete, self-contained theorem with proof, explicit constants, and deterministic numerical corroboration in `verify.py` (saved output in `verify_output.txt`, ending in `ALL CHECKS PASSED`). No literature-priority claim is made; provenance is separated in `sources.md`.

---

## 1. Setting, conventions, and the kernel

Let $\mathbb H^2$ be the real hyperbolic plane of sectional curvature $-1$. We use the upper half-plane model
\[
\mathbb H^2=\{(x,t)\in\mathbb R\times(0,\infty)\},\qquad
ds^2=\frac{dx^2+dt^2}{t^2},\qquad
dv(x,t)=\frac{dx\,dt}{t^2}.
\]
The hyperbolic distance $d$ is given by
\[
\cosh d\bigl((x,t),(y,s)\bigr)
=\frac{(x-y)^2+t^2+s^2}{2ts}
=1+\frac{(x-y)^2+(t-s)^2}{2ts}.
\tag{1.1}
\]
In particular, for $x_0=(0,1)$ and $y=(z,t)$,
\[
\cosh d(x_0,y)-1=\frac{z^2+(t-1)^2}{2t}.
\tag{1.2}
\]
We fix $0<\alpha<1$ and define the intrinsic kernel
\[
K_\alpha(x,y):=\bigl(\cosh d(x,y)-1\bigr)^{-1-\alpha/2}.
\tag{1.3}
\]
Because $\cosh d-1=2\sinh^2(d/2)$, this is also
\[
K_\alpha(x,y)=2^{-1-\alpha/2}\bigl(\sinh(d(x,y)/2)\bigr)^{-2-\alpha}.
\tag{1.4}
\]
It depends only on the Riemannian distance, is smooth off the diagonal, and has the two asymptotic regimes
\[
K_\alpha(x,y)\sim 2^{1+\alpha/2}d(x,y)^{-2-\alpha}
\quad(d(x,y)\downarrow0),
\tag{1.5}
\]
and
\[
K_\alpha(x,y)\sim 2^{1+\alpha/2}e^{-(1+\alpha/2)d(x,y)}
\quad(d(x,y)\to\infty).
\tag{1.6}
\]
Thus it has the same local fractional singularity order $n+\alpha=2+\alpha$ as the archived geodesic kernel on a surface, while the factor $(\cosh d-1)^{1+\alpha/2}$ supplies an intrinsic exponential cutoff at infinity. In contrast to the algebraic kernel $d^{-2-\alpha}$ on $\mathbb H^2$, which gives infinite perimeter for every bounded set because of the exponential volume growth (archived Part IV, Corollary 2), the kernel (1.3) is integrable at infinity:
\[
\int_{\mathbb H^2}K_\alpha(x,y)\,dv(y)<\infty\qquad(\alpha>0).
\tag{1.7}
\]
Indeed, in geodesic polar coordinates about $x$, $dv=\sinh r\,dr\,d\theta$ and
$K_\alpha\le C e^{-(1+\alpha/2)r}$, so the radial integral is bounded by
$C'\int_0^\infty e^{-\alpha r/2}\,dr<\infty$.

For a measurable set $E\subset\mathbb H^2$ and a bounded open set $\Omega\subset\mathbb H^2$ we define the regional fractional perimeter by
\[
P_\alpha(E;\Omega):=
\int_{E\cap\Omega}\int_{\Omega\setminus E} K_\alpha(x,y)\,dv(x)\,dv(y).
\tag{1.8}
\]
When $\Omega=\mathbb H^2$ we write $P_\alpha(E)=P_\alpha(E;\mathbb H^2)$; it is finite whenever $E$ has finite volume and $C^{1,1}$ boundary, in particular for every geodesic ball. For a $C^2$ domain $E$ and $x\in\partial E$ the nonlocal mean curvature (with the sign convention of archived Part IV, equation (1.5)) is
\[
H_{\alpha,E}(x):=\operatorname{PV}_{\varepsilon\downarrow0}
\int_{\mathbb H^2\setminus B_\varepsilon(x)}
\bigl(\mathbf 1_{E^c}(y)-\mathbf 1_E(y)\bigr)K_\alpha(x,y)\,dv(y),
\tag{1.9}
\]
where the principal value is taken over hyperbolic geodesic balls centred at $x$. The regional version $H_{\alpha,E}^{(\Omega)}(x)$ restricts $y$ to $\Omega$. Finally, for a smooth boundary function $\varphi$ with compact support, $E_t$ denotes the set obtained by moving $\partial E$ a signed normal distance $t\varphi$ (positive $\varphi$ expands $E$).

The main results are Theorems 1--3 below.

---

## 2. Existence of the curvature and first variation

### Theorem 1 (principal value and first variation)

Let $0<\alpha<1$ and let $E\subset\mathbb H^2$ be a domain with $C^2$ boundary.

1. For every $x\in\partial E$ the principal value $H_{\alpha,E}(x)$ in (1.9) exists and is finite; $H_{\alpha,E}$ is continuous along $\partial E$ in local coordinates.
2. Let $\Omega\subset\mathbb H^2$ be bounded and open, and let $\varphi\in C_c^2(\partial E\cap\Omega)$. Then
   \[
   \left.\frac{d}{dt}\right|_{t=0}P_\alpha(E_t;\Omega)
   =\int_{\partial E\cap\Omega}H_{\alpha,E}^{(\Omega)}(x)\,\varphi(x)\,d\sigma(x),
   \tag{2.1}
   \]
   where $d\sigma$ is hyperbolic arc length on $\partial E$.
3. If, in addition, $E$ is bounded (or if the variation is compactly supported in one coordinate chart of an unbounded $E$ and one passes to the limit $\Omega\uparrow\mathbb H^2$), then
   \[
   H_{\alpha,E}^{(\Omega)}(x)\longrightarrow H_{\alpha,E}(x)
   \qquad(\Omega\uparrow\mathbb H^2)
   \tag{2.2}
   \]
   locally uniformly on $\partial E$; consequently
   \[
   \left.\frac{d}{dt}\right|_{t=0}P_\alpha(E_t)
   =\int_{\partial E}H_{\alpha,E}(x)\,\varphi(x)\,d\sigma(x)
   \tag{2.3}
   \]
   whenever the left side is defined (full perimeter for bounded $E$, or the localized variation density for an unbounded $E$).

#### Proof

**Local finiteness of the principal value.** Choose Fermi coordinates $(u,z)\in(-\varepsilon,\varepsilon)\times\mathbb R$ centred at $x$, with $u$ signed distance to $\partial E$ (positive in $E$), and write $\partial E$ locally as $u=\psi(z)$ with $\psi(0)=0$, $\psi'(0)=0$ and $|\psi(z)|=O(z^2)$ for $C^2$ boundary. In these coordinates $dv=(1+O(u^2+z^2))\,du\,dz$ and by (1.5)
\[
K_\alpha(x,y)=2^{1+\alpha/2}(u^2+z^2)^{-1-\alpha/2}\bigl(1+O(u^2+z^2)\bigr).
\tag{2.4}
\]
After deleting the ball $d(x,y)<\varepsilon_0$, the integral in (1.9) converges absolutely because $K_\alpha\in L^1(\mathbb H^2)$ by (1.7). To pass to the limit $\varepsilon_0\downarrow0$, compare the curved boundary $u=\psi(z)$ to the flat tangent half-plane $u=0$. The flat half-plane contribution is odd under $u\mapsto-u$ and cancels in the symmetric ball principal value. The region between the two boundaries has normal thickness $O(z^2)$; on it, using (2.4), the absolute contribution is bounded by
\[
C\int_{|z|<\delta}\int_{|u|\le C z^2}(u^2+z^2)^{-1-\alpha/2}\,du\,dz
\le C'\int_{|z|<\delta}|z|^2|z|^{-2-\alpha}\,dz
=C'\int_0^\delta \rho^{-\alpha}\,d\rho<\infty
\quad(\alpha<1).
\]
(The same estimate appears in the archived Part IV proof of Theorem 3; we have restated it for the kernel (1.3), whose local form (2.4) has the same singularity.) Away from the diagonal, dominated convergence applies because $K_\alpha\in L^1(\mathbb H^2)$ and the boundary is locally compact. This proves (1).

**First variation.** Put $\chi_t=\mathbf 1_{E_t}$. By symmetry of the kernel and (1.8),
\[
P_\alpha(E_t;\Omega)
=\frac12\int_{\Omega\times\Omega}
\bigl(\chi_t(x)-\chi_t(y)\bigr)^2K_\alpha(x,y)\,dv(x)\,dv(y).
\tag{2.5}
\]
Differentiating distributionally, $\dot\chi=\varphi\,\delta_{\partial E}$ (with the sign convention that positive $\varphi$ expands $E$). The same cutoff argument as for (2.4) justifies interchanging derivative and integral; one obtains
\[
\left.\frac{d}{dt}\right|_{t=0}P_\alpha(E_t;\Omega)
=2\int_{\partial E\cap\Omega}\varphi(x)
\left[\int_{\Omega}\bigl(\tfrac12-\mathbf 1_E(y)\bigr)K_\alpha(x,y)\,dv(y)\right]d\sigma(x),
\]
where at a boundary density point $\chi(x)$ is replaced by $1/2$ in the symmetric principal value. Since
$2(\tfrac12-\mathbf 1_E(y))=\mathbf 1_{E^c}(y)-\mathbf 1_E(y)$, this is (2.1). The singular near-diagonal part is estimated as above; the only difference from the compact Riemannian case is the far tail, which is integrable by (1.7).

**Convergence to the full curvature.** For fixed $x\in\partial E$,
\[
H_{\alpha,E}^{(\Omega)}(x)-H_{\alpha,E}(x)
=-\int_{\mathbb H^2\setminus\Omega}
\bigl(\mathbf 1_{E^c}(y)-\mathbf 1_E(y)\bigr)K_\alpha(x,y)\,dv(y).
\]
Its absolute value is at most $\int_{\mathbb H^2\setminus\Omega}K_\alpha(x,y)\,dv(y)$, which tends to $0$ as $\Omega\uparrow\mathbb H^2$ by (1.7), uniformly for $x$ in a compact boundary piece (the kernel is continuous in $x$ and the exponential tail estimate is uniform). This gives (2.2) and hence (2.3). $\square$

---

## 3. Exact curvature of a horoball

### Theorem 2 (horoball)

Let $H=\{t>1\}\subset\mathbb H^2$ be a horoball bounded by the horocycle $\{t=1\}$, and let $x_0=(0,1)\in\partial H$. Then
\[
H_{\alpha,H}(x)=\frac{4\pi}{\alpha\,2^{\alpha/2}\cos(\pi\alpha/2)}
\qquad\text{for every }x\in\partial H,
\tag{3.1}
\]
independently of $x$ and of the horoball. Equivalently,
\[
H_{\alpha,H}
=2^{1+\alpha/2}\sqrt{\pi}\,
\frac{\Gamma\!\left(\frac{1+\alpha}{2}\right)}{\Gamma\!\left(1+\frac{\alpha}{2}\right)}
\,B\!\left(\frac{\alpha}{2},1-\alpha\right).
\tag{3.2}
\]
In particular $H_{\alpha,H}>0$ for every $0<\alpha<1$. The full perimeter $P_\alpha(H)$ is infinite (because $\partial H$ has infinite length and $K_\alpha$ is invariant under horospherical translations), but every compactly supported normal variation satisfies
\[
\left.\frac{d}{dt}\right|_{t=0}P_\alpha(H_t;\Omega)
=\frac{4\pi}{\alpha\,2^{\alpha/2}\cos(\pi\alpha/2)}
\int_{\partial H}\varphi\,d\sigma ,
\tag{3.3}
\]
for any bounded $\Omega$ containing the support of $\varphi$, and in the localized/full sense of Theorem 1(3).

#### Proof

By isometry invariance of the hyperbolic distance and volume, every horoball has the same curvature; horospherical translations act transitively on $\partial H$, so the curvature is constant along $\partial H$. It therefore suffices to evaluate at $x_0=(0,1)$.

Using (1.2), write $t>0$ and integrate over $z\in\mathbb R$ first. Set
\[
s:=\frac{\alpha}{2}\in\left(0,\frac12\right),\qquad p:=1+s.
\]
For fixed $t$,
\[
K_\alpha(x_0,(z,t))
=(2t)^p\bigl(z^2+(t-1)^2\bigr)^{-p}.
\tag{3.4}
\]
Using the classical integral
\[
\int_{-\infty}^{\infty}(z^2+a^2)^{-p}\,dz
=\sqrt{\pi}\,\frac{\Gamma(p-\frac12)}{\Gamma(p)}\,|a|^{1-2p}
\qquad(p>1/2),
\tag{3.5}
\]
with $p=1+s$ (so $p-\tfrac12=(1+\alpha)/2$, $1-2p=-1-\alpha$) and $a=t-1$, we obtain
\[
\int_{\mathbb R}K_\alpha(x_0,(z,t))\,\frac{dz}{t^2}
=C_\alpha\,t^{s-1}|t-1|^{-1-2s},
\tag{3.6}
\]
where
\[
C_\alpha:=2^{1+\alpha/2}\sqrt{\pi}\,
\frac{\Gamma\!\left(\frac{1+\alpha}{2}\right)}{\Gamma\!\left(1+\frac{\alpha}{2}\right)}.
\tag{3.7}
\]
Since $K_\alpha(x_0,\cdot)\in L^1(\mathbb H^2)$ by (1.7), the $z$-integration is justified by Fubini outside the diagonal. On $\partial H$, $H=\{t>1\}$ is the inside and $\{t<1\}$ the outside. The geodesic ball cutoff $d(x_0,y)>\varepsilon$ is, in the $(z,u=t-1)$ coordinates near $x_0$, the complement of the disk
$z^2+(u-\eta)^2<2\eta+\eta^2$ with $\eta=\cosh\varepsilon-1=O(\varepsilon^2)$; compared with the symmetric normal cutoff $|u|>\delta$, the difference is a crescent of thickness $O(\varepsilon^2)$ at radius $O(\varepsilon)$, whose signed contribution is $O(\varepsilon^{1-\alpha})\to0$ because $\alpha<1$. Hence the geodesic-ball principal value agrees with the symmetric normal finite part. Thus
\[
H_{\alpha,H}(x_0)
=C_\alpha\lim_{\delta\downarrow0}\left[
\int_0^{1-\delta} t^{s-1}(1-t)^{-1-2s}\,dt
-\int_{1+\delta}^{\infty}t^{s-1}(t-1)^{-1-2s}\,dt
\right].
\tag{3.8}
\]
In the second integral substitute $t=1/u$:
\[
\int_{1+\delta}^{\infty}t^{s-1}(t-1)^{-1-2s}\,dt
=\int_{1/(1+\delta)}^{1}u^{s}(1-u)^{-1-2s}\,du.
\tag{3.9}
\]
Because $1-\delta$ and $1/(1+\delta)$ differ by $O(\delta^2)$ and the integrand has the integrable singular factor $(1-u)^{-2s}$ after the subtraction below, the limit is
\[
\int_0^1\bigl(t^{s-1}-t^s\bigr)(1-t)^{-1-2s}\,dt
=\int_0^1 t^{s-1}(1-t)^{-2s}\,dt
=B(s,1-2s).
\tag{3.10}
\]
Hence
\[
H_{\alpha,H}=C_\alpha B(s,1-2s)
=2^{1+\alpha/2}\sqrt{\pi}\,
\frac{\Gamma(\frac{1+\alpha}{2})}{\Gamma(1+\frac{\alpha}{2})}
\frac{\Gamma(\frac{\alpha}{2})\Gamma(1-\alpha)}{\Gamma(1-\frac{\alpha}{2})}.
\tag{3.11}
\]
Using $\Gamma(1+\frac{\alpha}{2})=\frac{\alpha}{2}\Gamma(\frac{\alpha}{2})$, the reflection identity
$\Gamma(\frac{1+\alpha}{2})\Gamma(\frac{1-\alpha}{2})=\pi/\cos(\pi\alpha/2)$, and the duplication identity
$\Gamma(\frac{1-\alpha}{2})\Gamma(1-\frac{\alpha}{2})=2^{\alpha}\sqrt{\pi}\,\Gamma(1-\alpha)$, (3.11) simplifies to
\[
H_{\alpha,H}=\frac{4\pi}{\alpha\,2^{\alpha/2}\cos(\pi\alpha/2)}.
\tag{3.12}
\]
Positivity is clear since $\alpha>0$ and $|\alpha|/2<1/2$ so $\cos(\pi\alpha/2)>0$. The variation formula (3.3) follows from Theorem 1(2)--(3) applied to a large ball containing the support of $\varphi$ and then passing to the limit. $\square$

---

## 4. Exact curvature of a geodesic ball

### Theorem 3 (geodesic ball)

Let $B_R(o)\subset\mathbb H^2$ be the closed geodesic ball of centre $o$ and radius $R>0$, and let $x\in\partial B_R(o)$. Then $H_{\alpha,B_R}(x)$ is independent of $x$ and equals
\[
\boxed{\;
H_{\alpha,B_R}
=\frac{8}{\alpha}\bigl(2\sinh^2 R\bigr)^{-\alpha/2}\cosh R
\int_0^{\pi/2}\frac{\sin^{-\alpha}\varphi}
{1+\sinh^2R\,\sin^2\varphi}\,d\varphi
\;}
\tag{4.1}
\]
and, in hypergeometric form,
\[
\boxed{\;
H_{\alpha,B_R}
=\frac{2^{2-\alpha/2}\sqrt{\pi}\,
\Gamma\!\left(\frac{1-\alpha}{2}\right)}
{\alpha\,\Gamma\!\left(1-\frac{\alpha}{2}\right)}
\frac{\cosh R}{\sinh^{\alpha}R}\,
{}_2F_1\!\left(
1,\frac{1-\alpha}{2};1-\frac{\alpha}{2};-\sinh^2 R
\right).
\;}
\tag{4.2}
\]
Equivalently, by the Pfaff transformation,
\[
H_{\alpha,B_R}
=\frac{2^{2-\alpha/2}\sqrt{\pi}\,
\Gamma\!\left(\frac{1-\alpha}{2}\right)}
{\alpha\,\Gamma\!\left(1-\frac{\alpha}{2}\right)}
\frac{1}{\sinh^{\alpha}R\,\cosh R}\,
{}_2F_1\!\left(
1,\frac12;1-\frac{\alpha}{2};\tanh^2 R
\right).
\tag{4.3}
\]
In particular $H_{\alpha,B_R}>0$ for every $R>0$ and $0<\alpha<1$.

#### Proof

Fix $x\in\partial B_R(o)$. By rotational symmetry around $o$, the value is independent of $x$. Use geodesic polar coordinates $(t,\theta)$ centred at $x$:
\[
y=\exp_x(t\omega),\qquad 0<t<\infty,\quad \omega\in\mathbb S^1,
\qquad dv(y)=\sinh t\,dt\,d\theta,\qquad d(x,y)=t.
\tag{4.4}
\]
Let $\theta$ be the angle at $x$ between the geodesic from $x$ to $o$ and the direction $\omega$ from $x$ to $y$. The hyperbolic law of cosines gives
\[
\cosh d(o,y)=\cosh R\cosh t-\sinh R\sinh t\cos\theta.
\tag{4.5}
\]
Thus $y\in B_R(o)$ if and only if $\cosh d(o,y)<\cosh R$, which is equivalent to
\[
\cos\theta>c_R(t):=\coth R\,\tanh(t/2).
\tag{4.6}
\]
Here $c_R(t)\in(0,1)$ for $0<t<2R$, $c_R(2R)=1$, and $c_R(t)>1$ for $t>2R$. Consequently the signed angular measure (outside minus inside) is
\[
A_R(t):=\int_0^{2\pi}\bigl(\mathbf 1_{\{B_R^c\}}-\mathbf 1_{\{B_R\}}\bigr)\,d\theta
=
\begin{cases}
4\arcsin c_R(t),&0<t<2R,\\[1mm]
2\pi,&t>2R.
\end{cases}
\tag{4.7}
\]
(For $0<c<1$, the set $\{\cos\theta>c\}$ has measure $2\arccos c$, so the signed measure is $2\pi-4\arccos c=4\arcsin c$; for $c>1$ the ball contributes nothing.)

Since $K_\alpha$ depends only on $t=d(x,y)$,
\[
H_{\alpha,B_R}
=\int_0^\infty \sinh t\,(\cosh t-1)^{-1-\alpha/2}A_R(t)\,dt
=:I_1+I_2.
\tag{4.8}
\]
The tail is elementary. Put $U_0:=\cosh(2R)-1=2\sinh^2R$ and $U=\cosh t-1$, so $dU=\sinh t\,dt$. With $s=\alpha/2$,
\[
I_2=2\pi\int_{U_0}^\infty U^{-1-s}\,dU
=\frac{2\pi}{s}U_0^{-s}
=\frac{4\pi}{\alpha}U_0^{-\alpha/2}.
\tag{4.9}
\]
For $I_1$, make the same substitution $U=\cosh t-1$. Then $t\in(0,2R)$ corresponds to $U\in(0,U_0)$,
$\tanh(t/2)=\sqrt{U/(U+2)}$, and therefore
\[
I_1=4\int_0^{U_0}U^{-1-s}\arcsin\!\left(\coth R\sqrt{\frac{U}{U+2}}\right)dU.
\tag{4.10}
\]
Set $c(U)=\coth R\sqrt{U/(U+2)}$ and $a=\coth R$, so $U_0=2/(a^2-1)=2\sinh^2R$ and $c(U_0)=1$. A direct differentiation gives
\[
\frac{d}{dU}\arcsin c(U)
=\frac{\cosh R}{\sqrt U\,(U+2)\,\sqrt{U_0-U}}.
\tag{4.11}
\]
[Indeed, $c'(U)=a/[\sqrt U(U+2)^{3/2}]$ and
$\sqrt{1-c(U)^2}=\sqrt{a^2-1}\sqrt{U_0-U}/\sqrt{U+2}$; since
$a/\sqrt{a^2-1}=\cosh R$, (4.11) follows.] Integrate (4.10) by parts with $v(U)=-U^{-s}/s$. The boundary term at $U=U_0$ is
\[
4\cdot\frac{\pi}{2}\cdot\left(-\frac{U_0^{-s}}{s}\right)
=-\frac{2\pi}{s}U_0^{-s}
=-\frac{4\pi}{\alpha}U_0^{-\alpha/2},
\tag{4.12}
\]
which cancels $I_2$ from (4.9); the boundary term at $U=0$ vanishes because $\arcsin c(U)=O(\sqrt U)$ and $s<1/2$. We are left with
\[
H_{\alpha,B_R}
=\frac{4\cosh R}{s}\int_0^{U_0}
\frac{U^{-s-1/2}}{(U+2)\sqrt{U_0-U}}\,dU.
\tag{4.13}
\]
Substitute $U=U_0\sin^2\varphi$, $\varphi\in(0,\pi/2)$. Then
\[
H_{\alpha,B_R}
=\frac{8\cosh R}{\alpha}\,U_0^{-s}
\int_0^{\pi/2}\frac{\sin^{-2s}\varphi}
{1+\frac{U_0}{2}\sin^2\varphi}\,d\varphi.
\tag{4.14}
\]
Since $U_0/2=\sinh^2R$ and $2s=\alpha$, this is (4.1).

To obtain (4.2), set $u=\sin^2\varphi$ in the remaining integral:
\[
\int_0^{\pi/2}\frac{\sin^{-\alpha}\varphi}{1+\sinh^2R\sin^2\varphi}\,d\varphi
=\frac12\int_0^1
u^{-\frac{\alpha+1}{2}}(1-u)^{-1/2}(1+\sinh^2R\,u)^{-1}du.
\tag{4.15}
\]
By the Euler integral representation of the Gauss hypergeometric function,
\[
\int_0^1u^{a-1}(1-u)^{b-1}(1-zu)^{-c}\,du
=B(a,b)\,{}_2F_1(c,a;a+b;z),
\]
with $a=(1-\alpha)/2$, $b=1/2$, $c=1$, $z=-\sinh^2R$, (4.15) equals
\[
\frac12 B\!\left(\frac{1-\alpha}{2},\frac12\right)
{}_2F_1\!\left(1,\frac{1-\alpha}{2};1-\frac{\alpha}{2};-\sinh^2R\right).
\]
Inserting this into (4.14) and using
$U_0^{-\alpha/2}=2^{-\alpha/2}\sinh^{-\alpha}R$ and
$B(\frac{1-\alpha}{2},\frac12)=\sqrt{\pi}\Gamma(\frac{1-\alpha}{2})/\Gamma(1-\frac{\alpha}{2})$
gives (4.2). Equation (4.3) is the Pfaff transformation
${}_2F_1(a,b;c;z)=(1-z)^{-a}{}_2F_1(a,c-b;c;z/(z-1))$ with $a=1$, $b=(1-\alpha)/2$, $c=1-\alpha/2$, $z=-\sinh^2R$. Positivity follows from the integral (4.1) (or (4.14)), whose integrand is strictly positive. $\square$

### Corollary 4 (Euclidean small-ball and horoball large-ball limits)

For fixed $\alpha\in(0,1)$,
\[
\lim_{R\downarrow0}R^{\alpha}H_{\alpha,B_R}
=2^{1+\alpha/2}\,
H_{2,\alpha}^{\mathrm{Eucl}}(1)
=\frac{2^{2-\alpha/2}\sqrt{\pi}\,\Gamma\!\left(\frac{1-\alpha}{2}\right)}
{\alpha\,\Gamma\!\left(1-\frac{\alpha}{2}\right)},
\tag{4.16}
\]
where $H_{2,\alpha}^{\mathrm{Eucl}}(R)
=2^{1-\alpha}\sqrt{\pi}\Gamma(\frac{1-\alpha}{2})
\bigl/[\alpha\Gamma(1-\frac{\alpha}{2})]\,R^{-\alpha}$
is the archived Euclidean nonlocal mean curvature of a disk of radius $R$
(Part IV, Theorem 7), and $2^{1+\alpha/2}$ is the ratio
$K_\alpha(x,y)/|x-y|^{-2-\alpha}$ as $d(x,y)\downarrow0$ from (1.5). Moreover,
\[
\lim_{R\to\infty}H_{\alpha,B_R}
=\frac{4\pi}{\alpha\,2^{\alpha/2}\cos(\pi\alpha/2)}
=H_{\alpha,H},
\tag{4.17}
\]
the horoball curvature (3.1): a geodesic sphere through a fixed boundary point with centre escaping to infinity converges to a horocycle through that point.

#### Proof

Equation (4.16) follows immediately from (4.2) because $\sinh R\sim R$, $\cosh R\to1$ and the hypergeometric factor tends to $1$ as $R\to0$.

For (4.17), write $A=\sinh R$ and
\[
K_2(R):=\int_0^{\pi/2}\frac{\sin^{-\alpha}\varphi}{1+A^2\sin^2\varphi}\,d\varphi.
\]
With $y=A\tan\varphi$ one obtains
\[
K_2(R)
=\frac1A\int_0^\infty
\frac{(A^2+y^2)^{\alpha/2}y^{-\alpha}}{1+y^2}\,dy
=A^{\alpha-1}\int_0^\infty
\frac{(1+(y/A)^2)^{\alpha/2}y^{-\alpha}}{1+y^2}\,dy.
\]
Since $0<\alpha<1$, $(1+(y/A)^2)^{\alpha/2}\le (1+y^2)^{\alpha/2}$ and dominated convergence gives
\[
\lim_{A\to\infty}A^{1-\alpha}K_2(R)
=\int_0^\infty\frac{y^{-\alpha}}{1+y^2}\,dy
=\frac12 B\!\left(\frac{1-\alpha}{2},\frac{1+\alpha}{2}\right)
=\frac{\pi}{2\cos(\pi\alpha/2)}.
\]
Inserting this into (4.1) with $\cosh R/A\to1$ and
$U_0^{-\alpha/2}\sim 2^{-\alpha/2}A^{-\alpha}$ yields
\[
\lim_{R\to\infty}H_{\alpha,B_R}
=\frac{8}{\alpha}2^{-\alpha/2}\cdot
\frac{\pi}{2\cos(\pi\alpha/2)}
=\frac{4\pi}{\alpha\,2^{\alpha/2}\cos(\pi\alpha/2)},
\]
which is (3.1). $\square$

---

## 5. Remarks, scope, and limitations

- The kernel (1.3) is defined on every $\mathbb H^n$ by
  $(\cosh d-1)^{-(n+\alpha)/2}$, but for $n\ge3$ its decay
  $e^{-(n+\alpha)d/2}$ does not beat the hyperbolic volume growth $e^{(n-1)d}$
  unless $\alpha>n-2$, which is incompatible with $0<\alpha<1$ when $n\ge3$.
  Thus the present exact theorem is genuinely two-dimensional; it does not
  claim a higher-dimensional version of the same closed form.
- The horoball has infinite full perimeter, so its curvature is a local density
  defined by the principal value (1.9) and its variation formula is the
  localized formula (3.3). The geodesic ball has finite perimeter, so (2.3)
  applies directly.
- We do not claim that geodesic balls or horoballs solve any hyperbolic
  fractional isoperimetric problem for this kernel; only the exact curvatures
  and first variation above are proved. No claim of literature priority is
  made.

---

## 6. Deterministic verification

The script `verify.py` (Python 3; uses `mpmath` and `sympy`, both available with
the installed mathematics stack) checks:

1. the short- and long-distance asymptotics (1.5)--(1.6);
2. the elementary $z$-integral (3.5)--(3.6) by independent quadrature;
3. the cancellation identity (3.10) and the Beta/Gamma simplification (3.11)--(3.12);
4. the direct geodesic-ball integral (4.10) against (4.1)--(4.2) for several
   values of $\alpha$ and $R$;
5. the hypergeometric/Pfaff identity (4.2)--(4.3);
6. the small-$R$ Euclidean limit (4.16) and the large-$R$ horoball limit (4.17).

The saved transcript `verify_output.txt` ends in `ALL CHECKS PASSED`.
