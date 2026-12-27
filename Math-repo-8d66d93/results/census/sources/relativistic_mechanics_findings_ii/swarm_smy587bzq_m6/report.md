# General-dimension Riesz distributions: sharp Huygens orders, explicit kernels, and the positivity threshold for fractional powers of the d'Alembertian

**Member:** m6, swarm `smy587bzq`  
**Direction:** d8 (Part I, general spacetime dimensions)  
**Status:** complete proof; deterministic verification in `verify.py` with saved output `verify_output.txt`.

---

## 0. Summary of results

Let $d\ge 1$ be the spatial dimension, $n=d+1$ the spacetime dimension,
$s(x)=t^2-|\mathbf x|^2$, and $\overline V_+=\{t\ge |\mathbf x|\}$,
$\partial V_+=\{t=|\mathbf x|\}$. For $\alpha>0$, let
$R_{2\alpha}^{(n)}$ be the canonical future-supported Riesz distribution with
Laplace transform $(q^2)^{-\alpha}$ on the future tube; it is the distribution
kernel of the causal fractional inverse $\Box_{\mathrm{ret}}^{-\alpha}$.

Write
\[
  \alpha_0:=\frac{d-1}{2},
  \qquad
  E_d:=\left\{\frac{d-1}{2}-k:\ k\in\mathbb Z,\ 0\le k\le \left\lfloor\frac{d-2}{2}\right\rfloor\right\}
\]
(with $E_1=\varnothing$). Equivalently:
- if $d=2r+1$ is odd ($r\ge1$), then $E_d=\{1,2,\dots,r\}$;
- if $d=2r$ is even ($r\ge1$), then $E_d=\{\tfrac12,\tfrac32,\dots,r-\tfrac12\}$.

The main results are:

1. **Complete support/Huygens classification in all dimensions.**
   $\operatorname{supp} R_{2\alpha}^{(n)}=\partial V_+$ (sharp Huygens
   propagation) if and only if $\alpha\in E_d$. For every other $\alpha>0$,
   $\operatorname{supp} R_{2\alpha}^{(n)}=\overline V_+$, so the kernel has a
   nonzero interior tail.
2. **Explicit cone-supported kernels at all exceptional orders.** For
   $\alpha=\alpha_k=\alpha_0-k\in E_d$,
   \[
     R_{2\alpha_k}^{(n)}
     = C_n\,2^k\left(\prod_{j=0}^{k-1}(n-4-2j)\right)
       H(t)\,\delta^{(k)}\!\bigl(t^2-|\mathbf x|^2\bigr),
     \qquad
     C_n=\frac{1}{2^{n-3}\pi^{(n-2)/2}\Gamma\!\bigl((n-2)/2\bigr)}
     \quad(n\ge3).
   \]
   All scalar factors are positive. For $k=0$ this is a positive measure on
   the future light cone; for $k\ge1$ it is a positive multiple of a
   $k$-th normal derivative of the cone measure and is not a positive
   distribution.
3. **Sharp positive-measure order threshold.** $R_{2\alpha}^{(n)}$ is a
   positive distribution (equivalently, a positive Radon measure) if and only
   if
   \[
     \alpha\ge \alpha_0=\frac{d-1}{2}
   \]
   (for $d=1$ this reads: every $\alpha>0$). For $\alpha>\alpha_0$ the kernel
   is the positive locally integrable function
   \[
     R_{2\alpha}^{(n)}(t,\mathbf x)
     =\frac{\mathbf 1_{t>|\mathbf x|}}
       {2^{2\alpha-1}\pi^{(n-2)/2}\Gamma(\alpha)\Gamma(\alpha-\alpha_0)}
       \bigl(t^2-|\mathbf x|^2\bigr)^{\alpha-(d+1)/2}.
   \]
   At $\alpha=\alpha_0$ it is the positive cone measure $C_nH(t)\delta(t^2-|\mathbf x|^2)$.
   For $0<\alpha<\alpha_0$ it is never positive (at exceptional orders it is a
   derivative of the cone measure of order $k\ge1$; at non-exceptional orders
   it either has a negative pairing or cannot be a Radon measure because its
   interior density diverges non-integrably at the cone).
4. **Consequences in odd spatial dimensions $d\ge5$.** For $d=2r+1$,
   Huygens propagation occurs at **all** integer orders
   $\alpha=1,2,\dots,r=(d-1)/2$, not only at $\alpha=1$. This corrects the
   tentative suggestion in the archived open problem list that only
   $\alpha=1$ might occur in odd dimensions. Among these Huygens orders only
   the top one, $\alpha=r$, is positivity preserving. In particular:
   - in $d=5$: Huygens orders are $\alpha=1,2$; positivity holds exactly for
     $\alpha\ge2$; $R_4^{(6)}=H(t)\delta(s)/(8\pi^2)$ is a positive Huygens
     measure, while $R_2^{(6)}=H(t)\delta'(s)/(2\pi^2)$ is Huygens but
     sign-indefinite;
   - the classical wave order $\alpha=1$ is positivity preserving among odd
     $d\ge3$ only for $d=3$; for $d=5,7,\dots$ its retarded propagator is
     supported on the cone but changes sign.

The rest of the report proves these statements from the Riesz definition, gives
explicit dimensional corollaries, and specifies the deterministic checks.

---

## 1. Conventions, the Riesz family, and four lemmas

Let $\mathbb M^{1,d}=\mathbb R\times\mathbb R^d$ with metric
$\eta=\operatorname{diag}(1,-1,\dots,-1)$, $x=(t,\mathbf x)$,
$r=|\mathbf x|$, $s(x)=t^2-r^2$,
\[
  \Box=\partial_t^2-\Delta_{\mathbf x}.
\]
For a covector $q$, $q^2=(q^0)^2-|\mathbf q|^2$. The future cone is
$V_+=\{t>r\}$ and $\overline V_+=\{t\ge r\}$. A distribution supported in
$\overline V_+$ has a Laplace transform
$\mathcal L K(q)=\langle K,e^{-q\cdot x}\rangle$ holomorphic in the future tube
$\mathcal T^+=\{\Re q^0>|\Re\mathbf q|\}$.

### 1.1 Definition of $R_z^{(n)}$

For $\Re z>n-2$ (which implies $\Re z>0$) set
\[
  R_z^{(n)}(x)
  =\frac{H(t)\,\mathbf 1_{\{t>r\}}\,s(x)^{(z-n)/2}}
    {2^{z-1}\pi^{(n-2)/2}\Gamma(z/2)\Gamma\!\bigl((z-n+2)/2\bigr)},
  \tag{1.1}
\]
where $H(t)=\mathbf 1_{t\ge0}$ and the future cone restriction is understood
via $H(t)\mathbf 1_{\{t>r\}}$. Local integrability holds because
$(z-n)/2>-1$ near the light cone and the homogeneity degree at the apex is
$\Re z-n$, giving radial integrand $\rho^{\Re z-1}d\rho$ with $\Re z>0$.
For general $z\in\mathbb C$ define
\[
  R_z^{(n)}:=\Box^m R_{z+2m}^{(n)}
  \tag{1.2}
\]
with any $m\in\mathbb N$ such that $\Re(z+2m)>n+2$; this is independent of $m$
by Lemma 1.2 below. The operation $\Box^m$ is local, real for real $z$, and
preserves support in $\overline V_+$.

We write
\[
  c_{n,z}:=\frac{1}{2^{z-1}\pi^{(n-2)/2}\Gamma(z/2)\Gamma\!\bigl((z-n+2)/2\bigr)} .
\tag{1.3}
\]

### 1.2 Lemma (wave operator on Lorentz radial functions)

For any smooth function $f$ of one variable, on the future cone,
\[
  \Box\,f(s)=4s\,f''(s)+2n\,f'(s).
  \tag{1.4}
\]
In particular, for $f(s)=s^h$,
\[
  \Box\,s^h=2h(2h-2+n)\,s^{h-1}.
  \tag{1.5}
\]

*Proof.* The chain rule gives
$\partial_t f(s)=2t f'(s)$, $\partial_t^2f=2f'+4t^2f''$,
$\partial_{x_i}f=-2x_i f'$, and
$\Delta f=-2d f'+4r^2f''$. Hence
$\Box f=\partial_t^2f-\Delta f=2(d+1)f'+4(t^2-r^2)f''=2n f'+4s f''$. $\square$

### 1.3 Lemma (Riesz recursion)

For $\Re z>n+2$,
\[
  \Box R_z^{(n)}=R_{z-2}^{(n)}.
  \tag{1.6}
\]
Consequently (1.2) is well defined and (1.6) holds distributionally for all
$z\in\mathbb C$. Moreover $R_z^{(n)}$ is Lorentz invariant, supported in
$\overline V_+$, real for real $z$, and
\[
  R_0^{(n)}=\delta_0,\qquad R_z^{(n)}*R_w^{(n)}=R_{z+w}^{(n)}.
  \tag{1.7}
\]

*Proof.* Put $h=(z-n)/2$. For $\Re z>n+2$ we have $\Re h>1$, so the
distributional derivatives in (1.4) have no boundary terms at $s=0$ and are
locally integrable. By (1.5),
\[
  \Box\bigl(H(t)\mathbf 1_{\{t>r\}}s^h\bigr)
  =2h(2h-2+n)H(t)\mathbf 1_{\{t>r\}}s^{h-1}
  =(z-n)(z-2)H(t)\mathbf 1_{\{t>r\}}s^{(z-2-n)/2}.
\]
The coefficient ratio is
\[
  \frac{c_{n,z-2}}{c_{n,z}}
  =4\,\Gamma\!\left(\frac z2\right)\Gamma\!\left(\frac{z-n+2}{2}\right)
     \Big/\left[\Gamma\!\left(\frac{z-2}{2}\right)\Gamma\!\left(\frac{z-n}{2}\right)\right]
  =4\cdot\frac{z-2}{2}\cdot\frac{z-n}{2}=(z-n)(z-2),
\]
which yields (1.6). Analytic continuation in $z$ and the definition (1.2)
extend it to all $z$ and prove independence of $m$. Lorentz invariance,
reality and support follow from (1.1) and locality of $\Box^m$. $R_0=\delta_0$
and the convolution semigroup follow from Laplace transform (Lemma 1.4)
uniqueness. $\square$

### 1.4 Lemma (general-dimension Laplace transform)

On the future tube, with the branch of $(q^2)^{-z/2}$ positive on real future
timelike $q$,
\[
  \mathcal L R_z^{(n)}(q)=(q^2)^{-z/2}
  \qquad\text{for all }z\in\mathbb C.
  \tag{1.8}
\]

*Proof.* For $\Re z>n-2$, by Lorentz invariance it suffices to take a real
future timelike $q=(s_0,0,\dots,0)$, $s_0>0$. Put $d=n-1$,
$h=(z-n)/2$, and let $S_{d-1}=2\pi^{d/2}/\Gamma(d/2)$ be the area of the unit
sphere in $\mathbb R^d$. With $\mathbf x=t\rho\boldsymbol\omega$,
$\rho\in[0,1]$, $d^d x=t^d\rho^{d-1}d\rho\,d\omega$ and
$t^2-r^2=t^2(1-\rho^2)$:
\[
  \mathcal L R_z^{(n)}(s_0,0)
  =c_{n,z}S_{d-1}
   \left(\int_0^\infty e^{-s_0t}t^{z-1}\,dt\right)
   \left(\int_0^1\rho^{d-1}(1-\rho^2)^h\,d\rho\right).
\]
The two integrals are $\Gamma(z)/s_0^z$ and
$\tfrac12 B(d/2,h+1)=\tfrac12\Gamma(d/2)\Gamma(h+1)/\Gamma((z+1)/2)$.
Multiplying by $S_{d-1}$ cancels $\Gamma(d/2)$ and gives
\[
  \mathcal L R_z^{(n)}(s_0,0)
  =\frac{\Gamma(z)\,\pi^{1/2}}
    {2^{z-1}\Gamma(z/2)\Gamma((z+1)/2)\,s_0^z}
  =\frac{1}{s_0^z}=(q^2)^{-z/2},
\]
using Legendre duplication
$\Gamma(z)=2^{z-1}\pi^{-1/2}\Gamma(z/2)\Gamma((z+1)/2)$. Analyticity in the
tube extends the identity to all $q\in\mathcal T^+$; the recursion
$\mathcal L(\Box K)=q^2\mathcal L K$ extends it to all $z$. Uniqueness of the
Laplace transform for distributions supported in $\overline V_+$ gives the
semigroup law. $\square$

### 1.5 Lemma (pairing away from the light cone)

Let $\varphi\in C_c^\infty(\mathbb R^{1,d})$ with
$\operatorname{supp}\varphi\subset\{t>r\}$. Then for every $z$ with $\Re z>0$,
\[
  \bigl\langle R_z^{(n)},\varphi\bigr\rangle
  =c_{n,z}\int_{t>r}s(x)^{(z-n)/2}\varphi(x)\,dx.
  \tag{1.9}
\]
Moreover $c_{n,z}$ is holomorphic in $\Re z>0$, and it vanishes exactly at
\[
  z\in E_n':=\{n-2,\ n-4,\ n-6,\dots,\ n-2-2k,\dots\}\cap(0,\infty),
  \tag{1.10}
\]
i.e. at the orders where $(z-n+2)/2\in\{0,-1,-2,\dots\}$ is a pole of
$\Gamma$. At every other $z>0$, $c_{n,z}\ne0$.

*Proof.* On the support of $\varphi$, $s(x)\ge c_\varphi>0$, so
$z\mapsto c_{n,z}\int s^{(z-n)/2}\varphi$ is holomorphic on $\Re z>0$. For
$\Re z>n-2$ it equals $\langle R_z,\varphi\rangle$ by (1.1). Both sides are
holomorphic in $\Re z>0$ (the right side because (1.2) with $m$ chosen so that
$\Re(z+2m)>n+2$ gives the holomorphic expression
$c_{n,z+2m}\int s^{(z+2m-n)/2}\Box^m\varphi$), so the identity theorem gives
(1.9). The zeros of $c_{n,z}$ are the poles of $\Gamma((z-n+2)/2)$; on
$\Re z>0$ the factor $\Gamma(z/2)$ has no poles. Note that
$E_n'=\{\frac z2:\alpha\in E_d\}$ because $z=2\alpha$. $\square$

---

## 2. Support and Huygens classification

Recall that $R_{2\alpha}^{(n)}$ obeys the sharp Huygens principle when its
support is contained in $\partial V_+=\{t=r\}$; since it is supported in
$\overline V_+$, this is equivalent to $\operatorname{supp}R_{2\alpha}^{(n)}=\partial V_+$.

### 2.1 Theorem (support/Huygens classification in all dimensions)

For every $d\ge1$ and every $\alpha>0$,
\[
  \operatorname{supp}R_{2\alpha}^{(n)}
  =
  \begin{cases}
    \partial V_+, & \alpha\in E_d,\\[2mm]
    \overline V_+, & \alpha\notin E_d.
  \end{cases}
  \tag{2.1}
\]
In particular:
- in $1+1$ ($d=1$), $E_1=\varnothing$, so sharp Huygens propagation fails for
  every $\alpha>0$;
- in $3+1$ ($d=3$), $E_3=\{1\}$, recovering the archived result;
- in odd $d=2r+1\ge5$, $E_d=\{1,2,\dots,r\}$, so sharp Huygens propagation
  holds at all integer orders $1\le \alpha\le (d-1)/2$;
- in even $d=2r$, $E_d=\{\tfrac12,\tfrac32,\dots,r-\tfrac12\}$.

*Proof.* By definition $R_z^{(n)}$ is supported in $\overline V_+$.

**(a) $\alpha\notin E_d$.** Then $z=2\alpha>0$ and $c_{n,z}\ne0$ by Lemma
1.5. Let $x_0\in V_+$ be any point strictly inside the future cone. Choose
$0\ne\varphi\in C_c^\infty(V_+)$ supported in a small ball around $x_0$. On
the support of $\varphi$, $s>0$, so $s^{(z-n)/2}>0$; hence the integral in
(1.9) is strictly positive. Since $c_{n,z}\ne0$, the pairing is nonzero, so
$x_0\in\operatorname{supp}R_z^{(n)}$. Therefore $\overline V_+\subseteq
\operatorname{supp}R_z^{(n)}$, and equality holds.

**(b) $\alpha\in E_d$.** Write $\alpha=\alpha_k=\alpha_0-k$,
$0\le k\le \lfloor(d-2)/2\rfloor$, so $z=2\alpha=n-2-2k>0$. We use the
explicit formula of Theorem 3.1 below:
\[
  R_z^{(n)}
  =C_n\,2^k\Bigl(\prod_{j=0}^{k-1}(n-4-2j)\Bigr)
    H(t)\,\delta^{(k)}(s).
  \tag{2.2}
\]
Every $\delta^{(k)}(s)$ is supported on the hypersurface $\{s=0\}$; both
components $\{t=r\}$ and $\{t=-r\}$ are present in $\delta(s)$ on
$\mathbb R^{1+d}$, but multiplication by $H(t)$ retains exactly
$\{t\ge0,\ s=0\}=\partial V_+$. Thus
$\operatorname{supp}R_z^{(n)}\subseteq\partial V_+$. The coefficient is
nonzero, and a nonzero derivative of $\delta$ on the smooth part of the cone
has support equal to the whole cone (and the apex is in its closure); hence
equality holds. $\square$

### 2.2 Explicit kernels at exceptional orders

The formula (2.2) is proved next.

#### 2.2.1 The residue at $z=n-2$ ($k=0$)

Take $n\ge3$ and let $z\to n-2$ from above. Put $h=(z-n)/2\to-1$. Since
$\Gamma(h+1)\sim 1/(h+1)$ as $h\to-1$, we have
\[
  c_{n,z}
  =\frac{1}{2^{z-1}\pi^{(n-2)/2}\Gamma(z/2)\Gamma(h+1)}
  \sim \frac{h+1}{2^{n-3}\pi^{(n-2)/2}\Gamma((n-2)/2)}.
\]
As distributions on the future cone, using the coordinates $(r,\boldsymbol
\omega,s)$ with $t=\sqrt{r^2+s}$ and
$dt=ds/(2\sqrt{r^2+s})$,
\[
  (h+1)H(t)\mathbf 1_{\{t>r\}}s^h\ \longrightarrow\ \delta(s)
\]
because for every test function $g(s)$,
$(h+1)\int_0^\infty s^h g(s)\,ds\to g(0)$. Hence
\[
  R_{n-2}^{(n)}=C_n H(t)\,\delta(s),
  \qquad
  C_n=\frac{1}{2^{n-3}\pi^{(n-2)/2}\Gamma\!\bigl((n-2)/2\bigr)} .
  \tag{2.3}
\]
For $n=4$, $C_4=1/(2\pi)$ and
$H(t)\delta(t^2-r^2)=\delta(t-r)/(2r)$, giving
$R_2^{(4)}=\delta(t-r)/(4\pi r)$, in agreement with the archive. For $n=3$,
$C_3=1/\pi$ and $R_1^{(3)}=\delta(t-r)/(2\pi r)$.

An independent normalization check of (2.3): at $q=(s_0,0)$,
\[
  \mathcal L\bigl(C_nH(t)\delta(s)\bigr)(s_0,0)
  =\frac{C_nS_{d-1}}2\int_0^\infty e^{-s_0r}r^{d-2}\,dr
  =\frac{C_nS_{d-1}\Gamma(d-1)}{2s_0^{d-1}}
  =\frac{1}{s_0^{d-1}}=s_0^{-(n-2)},
\]
where the last coefficient identity follows from Legendre duplication with
$z=d-1$; by Lemma 1.4 and uniqueness of the Laplace transform, this confirms
(2.3) without relying on the residue computation.

#### 2.2.2 Iteration to $k\ge1$

For a distribution supported near the smooth part of the cone ($r>0$), $s$ is
a local transverse coordinate and by (1.4),
\[
  \Box=\Box_s:=4s\,\partial_s^2+2n\,\partial_s.
\]
For $j\ge0$, using $s\delta^{(j)}=-j\delta^{(j-1)}$ (where
$\delta^{(j)}=\partial_s^j\delta$),
\[
  \Box_s\,\delta^{(j)}(s)
  =4s\,\delta^{(j+2)}(s)+2n\,\delta^{(j+1)}(s)
  =\bigl(-4(j+2)+2n\bigr)\delta^{(j+1)}(s)
  =2(n-2j-4)\,\delta^{(j+1)}(s).
  \tag{2.4}
\]
Now iterate $R_{n-2-2k}^{(n)}=\Box^kR_{n-2}^{(n)}$. At step $j=0,\dots,k-1$
we have $j\le k-1$, hence
$n-2j-4\ge n-2k-2=z>0$; all factors are strictly positive and no factor
vanishes. Any difference between the iterated expression and (2.2) is
supported at the apex $\{0\}$ because (2.4) is valid away from $r=0$. Both
sides are homogeneous of degree $z-n=-2-2k$. A distribution supported at the
origin and homogeneous of degree $-2-2k$ must vanish: the derivatives
$\partial^\beta\delta_0$ have homogeneity degree $-n-|\beta|$; equality
$-n-|\beta|=-2-2k$ would require $|\beta|=2+2k-n<0$ because
$n>2k+2$ (as $z=n-2-2k>0$). Thus there is no apex term and
\[
  R_{n-2-2k}^{(n)}
  =C_n\,2^k\left(\prod_{j=0}^{k-1}(n-4-2j)\right)H(t)\delta^{(k)}(s).
  \tag{2.5}
\]
This proves (2.2). The distribution $\delta^{(k)}(s)$ is understood by its
pairing
\[
  \bigl\langle H(t)\delta^{(k)}(s),\varphi\bigr\rangle
  =\int_{S^{d-1}}\!\int_0^\infty (-1)^k
   \partial_s^k\!\left[
     \frac{\varphi(\sqrt{r^2+s},r\boldsymbol\omega)}{2\sqrt{r^2+s}}
   \right]_{s=0}r^{d-1}\,dr\,d\omega .
  \tag{2.6}
\]
All scalar coefficients in (2.5) are strictly positive because
$n-4-2j\ge n-2k-2=z>0$ for $0\le j\le k-1$.

---

## 3. Positivity classification

### 3.1 Theorem (positivity threshold)

For $d\ge1$, $n=d+1$, and $\alpha>0$:
1. if $\alpha>\alpha_0=(d-1)/2$, then $R_{2\alpha}^{(n)}$ is a positive
   locally integrable function and defines a positive Radon measure supported
   on $\overline V_+$;
2. if $\alpha=\alpha_0$ (which requires $d\ge2$), then
   $R_{2\alpha}^{(n)}=C_nH(t)\delta(s)$ is a positive Radon measure supported
   on $\partial V_+$;
3. if $0<\alpha<\alpha_0$, then $R_{2\alpha}^{(n)}$ is not a positive
   distribution.

Hence $R_{2\alpha}^{(n)}$ is positive **iff** $\alpha\ge\alpha_0$ (all
$\alpha>0$ when $d=1$).

*Proof.*

**(1) $\alpha>\alpha_0$.** Here $h=(z-n)/2=\alpha-(d+1)/2>-1$ and
$z=2\alpha>0$. Formula (1.1) is a locally integrable function on
$V_+$: near the light cone $s^h$ is integrable since $h>-1$, near the apex the
radial integrand is $\rho^{z-1}$ with $z>0$. Its coefficient is
\[
  c_{n,2\alpha}
  =\frac{1}{2^{2\alpha-1}\pi^{(n-2)/2}\Gamma(\alpha)
     \Gamma(\alpha-\alpha_0)}>0,
\]
because both Gamma arguments are positive. Since $s^h>0$ on $V_+$, the
distribution is a nonnegative function, hence a positive measure. Its support
is $\overline V_+$ by Theorem 2.1.

**(2) $\alpha=\alpha_0$.** This is $k=0$ in (2.3): $C_n>0$ and
$\langle H(t)\delta(s),\varphi\rangle\ge0$ for every $\varphi\ge0$ by the
$k=0$ instance of (2.6). It is a positive measure on $\partial V_+$.

**(3a) Exceptional $0<\alpha<\alpha_0$.** Then $\alpha=\alpha_k$ with $k\ge1$
and (2.5) is a positive scalar multiple of $H(t)\delta^{(k)}(s)$. We show it
is not positive. Choose $0\ne\psi\in C_c^\infty(0,\infty)$, $\psi\ge0$, with
support near $r=1$. Choose $h_0\in C_c^\infty((-\varepsilon,\varepsilon))$,
$h_0\ge0$, with $(-1)^k h_0^{(k)}(0)<0$; such an $h_0$ exists: take a
nonnegative bump $\chi_0$ with $\chi_0^{(k)}\not\equiv0$ (its integral is
zero, so it takes both signs) and one of its small translates
$h_0(s)=\chi_0(s-a)$. Define
\[
  \varphi(t,\mathbf x)=2t\,\psi(|\mathbf x|)\,h_0(t^2-|\mathbf x|^2).
\]
For $\varepsilon$ small the support lies where $|\mathbf x|$ is near $1$ and
$t>0$, so $\varphi\in C_c^\infty$, $\varphi\ge0$, and $\varphi\ne0$. By
(2.6),
\[
  \bigl\langle H(t)\delta^{(k)}(s),\varphi\bigr\rangle
  =(-1)^k h_0^{(k)}(0)
   \int_{S^{d-1}}\!\int_0^\infty \psi(r)r^{d-1}\,dr\,d\omega<0.
\]
Thus $R_{2\alpha}^{(n)}$ is not positive. (Equivalently, $\delta^{(k)}(s)$
for $k\ge1$ has distribution order $k$, while positive distributions are
Radon measures of order $0$.)

**(3b) Non-exceptional $0<\alpha<\alpha_0$.** Put $z=2\alpha$ and
$h=(z-n)/2=\alpha-(d+1)/2<-1$. By Lemma 1.5, $c_{n,z}\ne0$.
If $c_{n,z}<0$, take any $0\ne\varphi\in C_c^\infty(V_+)$ with
$\varphi\ge0$; then (1.9) gives a strictly negative pairing because the
integral is positive. Thus $R_z$ is not positive.

It remains to exclude the case $c_{n,z}>0$. Suppose for contradiction that
$R_z$ is a positive distribution. By the theorem that positive distributions
are positive Radon measures, let $\mu$ be the positive Radon measure
representing $R_z$. On the open future cone $U=V_+$, (1.9) says that for
every $\varphi\in C_c^\infty(U)$,
$\int\varphi\,d\mu=c_{n,z}\int_U s^h\varphi\,dx$. Since both sides are
positive Radon measures on $U$ and agree on test functions, uniqueness of the
Riesz representation gives
\[
  \mu|_U=c_{n,z}\,s^h\,dx .
\]
Choose a smooth point $p=(1,e_1)$ on the light cone ($|e_1|=1$) and a small
ball $B=B(p,\varepsilon)$ whose closure lies away from the apex and whose
radius is less than $1/4$. Since $\mu$ is a Radon measure, $\mu(\overline
B)<\infty$. On the other hand, in local coordinates
$u=t-r>0$ near $p$, $s=t^2-r^2=(t-r)(t+r)\asymp 2u$, while $dx$ is
comparable to $du$ times a smooth measure on the sphere and radial variable.
Because $h<-1$,
\[
  \mu(B)\ge\mu(B\cap U)
  =c_{n,z}\int_{B\cap U}s^h\,dx
  \asymp c_{n,z}\int_0^\delta u^h\,du=+\infty,
\]
a contradiction. Therefore $R_z$ is not positive.

This completes the proof. $\square$

### 3.2 Sign of the interior coefficient below threshold

For completeness, when $0<\alpha<\alpha_0$ is non-exceptional, put
$\gamma=\alpha_0-\alpha>0$ and $m=\lfloor\gamma\rfloor$. Then
$\Gamma(\alpha-\alpha_0)=\Gamma(-\gamma)$ and
\[
  \Gamma(-\gamma)=-\frac{\pi}{\gamma\,\Gamma(\gamma)\sin(\pi\gamma)},
\]
so
\[
  \operatorname{sign} c_{n,2\alpha}=(-1)^{m+1}.
  \tag{3.1}
\]
Thus the interior pairing with a nonnegative test function alternates in
sign with the interval $\gamma\in(m,m+1)$; when the sign is positive, the
non-positivity is detected by the non-integrability argument of part (3b),
not by the sign on interior test functions.

---

## 4. Dimensional corollaries and explicit low-dimensional kernels

The following table records the exceptional Huygens set, the positivity
threshold, and the nature of the top Huygens kernel.

| $d$ | $n$ | Huygens orders $E_d$ | positivity threshold $\alpha_0$ | positive Huygens order | classical $\alpha=1$ |
|---|---|---|---|---|---|
| 1 | 2 | $\varnothing$ | $0$ (all $\alpha>0$) | none | non-Huygens, positive |
| 2 | 3 | $\{\tfrac12\}$ | $\tfrac12$ | $\tfrac12$ | non-Huygens, positive |
| 3 | 4 | $\{1\}$ | $1$ | $1$ | Huygens, positive $\delta(t-r)/(4\pi r)$ |
| 4 | 5 | $\{\tfrac32,\tfrac12\}$ | $\tfrac32$ | $\tfrac32$ | non-Huygens, non-positive |
| 5 | 6 | $\{2,1\}$ | $2$ | $2$ | Huygens, sign-indefinite $\delta'(s)$ |
| 6 | 7 | $\{\tfrac52,\tfrac32,\tfrac12\}$ | $\tfrac52$ | $\tfrac52$ | non-Huygens, non-positive |
| 7 | 8 | $\{3,2,1\}$ | $3$ | $3$ | Huygens, sign-indefinite |

Selected exact formulas:

- **$1+1$ ($d=1$, $n=2$).** For all $\alpha>0$,
  \[
    R_{2\alpha}^{(2)}(t,x)
    =\frac{\mathbf 1_{t>|x|}}{2^{2\alpha-1}\Gamma(\alpha)^2}
      (t^2-x^2)^{\alpha-1}\ge0.
  \]
  This recovers the archived formula; there is no Huygens order and no
  positivity threshold.

- **$3+1$ ($d=3$, $n=4$).** $E_3=\{1\}$:
  \[
    R_2^{(4)}(t,\mathbf x)=\frac{\delta(t-r)}{4\pi r},
    \qquad
    R_{2\alpha}^{(4)}(t,\mathbf x)
    =\frac{\mathbf 1_{t>r}}
      {2^{2\alpha-1}\pi\Gamma(\alpha)\Gamma(\alpha-1)}
      (t^2-r^2)^{\alpha-2}\quad(\alpha>1).
  \]
  The archived positivity threshold $\alpha=1$ and Huygens uniqueness at
  $\alpha=1$ are recovered.

- **$5+1$ ($d=5$, $n=6$).** $E_5=\{2,1\}$, $C_6=1/(8\pi^2)$:
  \[
    R_4^{(6)}(t,\mathbf x)
      =\frac{H(t)\delta(t^2-|\mathbf x|^2)}{8\pi^2}
      \quad\text{(positive measure on }\partial V_+),
  \]
  \[
    R_2^{(6)}(t,\mathbf x)
      =\frac{H(t)\delta'(t^2-|\mathbf x|^2)}{2\pi^2}
      \quad\text{(Huygens, order-1 derivative, not positive)}.
  \]
  Indeed $\Box^2R_4^{(6)}=\delta_0$ and $\Box R_2^{(6)}=\delta_0$. Note that
  for $R_2^{(6)}$ the naive one-dimensional identity
  $\Box_s\delta'=2(n-6)\delta''=0$ vanishes on the smooth part of the cone;
  the missing delta at the apex is supplied by the singularity at $r=0$, and
  the Laplace transform (verified numerically in `verify.py`) gives
  $\Box R_2^{(6)}=\delta_0$. For $\alpha\ge2$ the kernels are positive; for
  $0<\alpha<2$ they are non-positive. In particular the ordinary wave
  propagator $R_2^{(6)}$ is Huygens but changes sign, and positivity first
  occurs at $\alpha=2$.

- **$7+1$ ($d=7$, $n=8$).** $E_7=\{3,2,1\}$; all three orders are Huygens,
  only $\alpha=3$ is a positive measure, and $\alpha=1,2$ are derivatives
  $\delta^{(2)}(s),\delta'(s)$ with positive coefficients.

### 4.1 Large-time tails for non-Huygens orders

For $\alpha>\alpha_0$ the explicit density gives, at fixed $\mathbf x$ and
$t\to+\infty$,
\[
  R_{2\alpha}^{(n)}(t,\mathbf x)
  \sim \frac{t^{\,2\alpha-n}}
    {2^{2\alpha-1}\pi^{(n-2)/2}\Gamma(\alpha)\Gamma(\alpha-\alpha_0)} .
  \tag{4.1}
\]
Thus the tail exponent is $2\alpha-n=2\alpha-d-1$; it vanishes at the
positivity-threshold boundary in the sense that the kernel degenerates to a
cone measure there. Near the light cone ($s\downarrow0$) the density behaves
as $s^{\alpha-(d+1)/2}$, integrable exactly when $\alpha>\alpha_0$.

---

## 5. Relation to archived work and scope

### 5.1 Archived inputs

This report uses the definitions and conventions of the archived m6 report
(`.ultramath/smy3daw2a/m6/report.md`) and of Part I of
`results/relativistic_mechanics_findings.tex`: the Riesz distributions
$R_z^{(n)}$, the causal fractional inverse
$K_\alpha=K_\alpha^{(n)}=R_{2\alpha}^{(n)}$, the Laplace-tube convention,
and the exact $1+1$ and $3+1$ kernels. The archived results proved the
$n=2$ and $n=4$ formulas, positivity thresholds and Huygens statements, and
posed as Open Problem 2 a complete support classification for all dimensions,
especially odd spatial $d\ge5$.

### 5.2 New content proved here

1. General-$n$ definitions, recursion, Laplace transform, and pairing formula
   (Lemmas 1.2--1.5), valid for every $d\ge1$.
2. Complete support/Huygens classification for all $n=d+1$ and all
   $\alpha>0$ (Theorem 2.1), including the full exceptional set $E_d$.
3. Explicit conical kernels at every exceptional order (2.5), with exact
   positive coefficients and derivative order $k$.
4. General positivity threshold $\alpha\ge(d-1)/2$ (Theorem 3.1), including
   the non-integrability obstruction when $c_{n,2\alpha}>0$.
5. Correction of the tentative archived suggestion that only $\alpha=1$
   occurs in odd $d\ge3$: for $d=2r+1$ all integer orders $1\le\alpha\le r$
   are Huygens, and for $r\ge2$ only the top order is positivity preserving.

No other archived member report is needed for the proofs. No literature
priority claim is made; the Riesz distribution family is classical, and the
proofs here are self-contained.

### 5.3 Scope and limitations

- The theorem covers the flat Minkowski massless d'Alembertian and its
  translation-invariant causal fractional inverses $R_{2\alpha}^{(n)}$.
  Massive operators $(q^2+m^2)^{-\alpha}$, curved spacetimes, finite
  temperature, Källén--Lehmann spectral theory and Hilbert/Krein positivity
  are outside this result (some are the subject of other directions).
- "Positivity" means positivity as a distribution / Radon measure, not
  Hilbert-space or reflection positivity.
- Huygens property means distributional support contained in the light cone.
- The analytic continuation of Riesz distributions is standard; all
  statements are distributional.
- Numerical checks in `verify.py` are consistency checks of formulas and
  signs, not a substitute for the proofs.

---

## 6. Deterministic verification

`verify.py` (run with `python3 verify.py`) performs only deterministic
symbolic and quadrature checks and prints `ALL CHECKS PASSED` on success:

1. SymPy verification for $d=1,2,3,4,5,7,8$ of
   $\Box s^h=2h(2h-2+n)s^{h-1}$ and hence of
   $\Box f(s)=4sf''(s)+2nf'(s)$.
2. Symbolic Gamma simplification of $c_{n,z-2}/c_{n,z}=(z-n)(z-2)$.
3. Numerical mpmath evaluation (60-digit precision) of the general-$n$
   spherical-coordinate Laplace integral for $n=2,\dots,8$ and several $z$,
   plus direct $\rho$-quadrature for $n=2,3,4,5$, agreeing with $s_0^{-z}$.
4. Enumeration of the Huygens set $E_d$ for $d=2,\dots,10$, checking
   $z=n-2-2k$, the Gamma zero $(z-n+2)/2=-k$, and positivity of
   $C_n2^k\prod_{j=0}^{k-1}(n-4-2j)$.
5. Verification of the sign rule
   $\operatorname{sign}c_{n,2\alpha}=(-1)^{\lfloor\alpha_0-\alpha\rfloor+1}$
   for sample non-exceptional $\alpha<\alpha_0$ in $d=2,\dots,10$, and
   $h<-1$.
6. Verification of the positivity threshold, the Huygens table for
   $d=1,\dots,7$, the $d=5$ and $d=7$ claims, and the fact that among Huygens
   orders only the top one is a positive measure.
7. Independent numerical Laplace transforms of
   $H(t)\delta^{(k)}(t^2-r^2)$ for $k=0,1,2$ in $n=3,\dots,8$, matching
   $s_0^{-(n-2-2k)}$ to better than $10^{-20}$ relative error (in fact
   $10^{-31}$--$10^{-61}$ at the working precision).
8. Checks of the archived $n=2$ and $n=4$ constants and formulas, including
   $C_4=1/(2\pi)$, $C_6=1/(8\pi^2)$, and $4C_6=1/(2\pi^2)$.

The saved output is in `verify_output.txt` and ends with
`ALL CHECKS PASSED`.
