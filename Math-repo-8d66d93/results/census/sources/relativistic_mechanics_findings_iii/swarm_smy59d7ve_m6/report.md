# Massive fractional propagators in all spacetime dimensions: exact Bessel kernels, full-cone support, and failure of positivity for every fractional order

**Member:** m6, swarm `smy59d7ve`  
**Direction:** d4 (massive fractional wave operators; follow-up to volume I Part I and `smy587bzq/m6`)  
**Status:** complete proof; deterministic verification in `verify.py`, saved output in `verify_output.txt`.

---

## 0. Summary of results

Let $d\ge 1$ be the spatial dimension, $n=d+1$ the spacetime dimension,
\[
  s(x):=t^2-|\mathbf x|^2,\qquad
  V_+:=\{t>|\mathbf x|\},\qquad
  \overline V_+=\{t\ge|\mathbf x|\},
\]
and let
\[
  \Box:=\partial_t^2-\Delta_{\mathbf x},\qquad
  P_m:=\Box+m^2,\qquad m>0.
\]
For $\alpha>0$, let $G_\alpha=G_\alpha^{(d,m)}$ be the causal family with Laplace transform
\[
  \mathcal L G_\alpha(q)=(q^2+m^2)^{-\alpha}
  \qquad(q\text{ in the future tube}),
\tag{0.1}
\]
supported in $\overline V_+$. Put
\[
  \alpha_0:=\frac{d-1}{2},\qquad
  \nu:=\alpha-\frac{d+1}{2},\qquad
  C_\alpha:=C_\alpha^{(d,m)}
  :=\frac{1}{2^d\pi^{(d-1)/2}\Gamma(\alpha)\,(2m)^{\nu}},
\tag{0.2}
\]
and, on the interior cone, define
\[
  g_\alpha(t,\mathbf x)
  :=C_\alpha\,u^{\nu}J_\nu(mu),
  \qquad u:=\sqrt{s(t,\mathbf x)}=\sqrt{t^2-|\mathbf x|^2},
\tag{0.3}
\]
where $J_\nu$ is the Bessel function of the first kind with the positive real branch for $u>0$.

The main results are:

1. **Explicit locally integrable kernel for $\alpha>\alpha_0$.**
   If $\alpha>\alpha_0$, then $G_\alpha$ is the locally integrable function
   \[
     G_\alpha(t,\mathbf x)
     =\frac{\mathbf 1_{\{t>|\mathbf x|\}}}{2^d\pi^{(d-1)/2}\Gamma(\alpha)}
       \left(\frac{\sqrt{t^2-|\mathbf x|^2}}{2m}\right)^{\alpha-(d+1)/2}
       J_{\alpha-(d+1)/2}\!\left(m\sqrt{t^2-|\mathbf x|^2}\right).
   \tag{0.4}
   \]
   It is real, Lorentz invariant, supported in $\overline V_+$, locally
   integrable near the light cone because $\nu>-1$, and its Laplace
   transform is $(q^2+m^2)^{-\alpha}$. In particular, in this range it has
   no light-cone delta layer separate from the displayed function.

2. **All positive orders: explicit finite-derivative representation.**
   For every $\alpha>0$ and every integer $N$ with $\alpha+N>\alpha_0$,
   \[
     G_\alpha=P_m^N G_{\alpha+N},
   \tag{0.5}
   \]
   where $G_{\alpha+N}$ is the explicit function (0.4). The right side is
   independent of $N$ and defines a distribution supported in
   $\overline V_+$ with Laplace transform (0.1). Its restriction to the
   interior cone $V_+$ is
   \[
     G_\alpha\big|_{V_+}=g_\alpha(t,\mathbf x)\,dt\,d^dx,
   \tag{0.6}
   \]
   with $g_\alpha$ from (0.3), for every $\alpha>0$.

3. **No Huygens order for $m>0$.**
   For every $d\ge1$, $m>0$, and $\alpha>0$,
   \[
     \operatorname{supp}G_\alpha^{(d,m)}=\overline V_+.
   \tag{0.7}
   \]
   Thus no fractional order restores support on the light cone; the full
   interior tail is present at every order. In particular, sharp Huygens
   propagation in $3+1$ requires both $m=0$ and $\alpha=1$.

4. **No positivity order for $m>0$.**
   For every $d\ge1$, $m>0$, and $\alpha>0$, $G_\alpha^{(d,m)}$ is not a
   positive distribution. Hence there is no positivity threshold in
   $\alpha$; any nonzero mass destroys positivity at every fractional order.
   This is a sharp contrast with the massless Riesz family, which is positive
   exactly for $\alpha\ge\alpha_0$ (all $\alpha>0$ when $d=1$).

5. **Oscillatory large-time tail at every order.**
   For fixed $\mathbf x$ and $t\to+\infty$,
   \[
     G_\alpha^{(d,m)}(t,\mathbf x)
     =A_{d,\alpha,m}\,
       t^{\,\alpha-(d+2)/2}
       \cos\!\left(mt-\frac{\pi\nu}{2}-\frac{\pi}{4}\right)
       +O\!\left(t^{\,\alpha-(d+4)/2}\right),
   \tag{0.8}
   \]
   where $\nu=\alpha-(d+1)/2$ and
   \[
     A_{d,\alpha,m}
     :=\frac{\sqrt{2/(\pi m)}}
       {2^d\pi^{(d-1)/2}\Gamma(\alpha)\,(2m)^{\nu}}>0.
   \]
   The tail is oscillatory and changes sign at every positive order.

6. **Exact low-dimensional specializations.**
   - In $1+1$ ($d=1$) formula (0.4) is valid for all $\alpha>0$:
     \[
       G_\alpha^{(1,m)}(t,x)
       =\frac{\mathbf 1_{\{t>|x|\}}}{2\Gamma(\alpha)}
         \left(\frac{\sqrt{t^2-x^2}}{2m}\right)^{\alpha-1}
         J_{\alpha-1}\!\left(m\sqrt{t^2-x^2}\right).
     \tag{0.9}
     \]
     At $\alpha=1$ this recovers $\frac12\mathbf 1_{\{t>|x|\}}J_0(m\sqrt{t^2-x^2})$
     from volume I, (7.1); at $\alpha=2$ it gives
     $\mathbf 1_{\{t>|x|\}}\frac{\sqrt{t^2-x^2}}{4m}J_1(m\sqrt{t^2-x^2})$.
   - In $3+1$ ($d=3$) for $\alpha>1$:
     \[
       G_\alpha^{(3,m)}(t,\mathbf x)
       =\frac{\mathbf 1_{\{t>|\mathbf x|\}}}{8\pi\Gamma(\alpha)}
         \left(\frac{\sqrt{t^2-|\mathbf x|^2}}{2m}\right)^{\alpha-2}
         J_{\alpha-2}\!\left(m\sqrt{t^2-|\mathbf x|^2}\right).
     \tag{0.10}
     \]
     At $\alpha=2$ this is $\mathbf 1_{\{t>|\mathbf x|\}}J_0(m\sqrt{t^2-|\mathbf x|^2})/(8\pi)$.
     The interior part at $\alpha=1$ is
     $-mJ_1(m\sqrt{t^2-|\mathbf x|^2})/(4\pi\sqrt{t^2-|\mathbf x|^2})$,
     exactly the tail in volume I, (7.2); the full threshold kernel also has
     the light-cone term $\delta(t-|\mathbf x|)/(4\pi|\mathbf x|)$ and is
     recovered from (0.5) with $N=1$ and $\alpha=1$.

No literature-priority claim is made. The Bessel identities and Laplace
uniqueness used below are standard; the proofs are self-contained.

---

## 1. Preliminaries

### 1.1 Future tube and uniqueness of the Laplace transform

For a covector $q=(q^0,\mathbf q)$, write $q^2=(q^0)^2-|\mathbf q|^2$ and
$q\cdot x=q^0t-\mathbf q\cdot\mathbf x$. The future tube is
\[
  \mathcal T^+:=\{q\in\mathbb C^{d+1}:\ \Re q^0>|\Re\mathbf q|\}.
\]
A distribution supported in $\overline V_+$ has a Laplace transform
$\mathcal L T(q)=\langle T,e^{-q\cdot x}\rangle$, holomorphic in
$\mathcal T^+$ when $T$ has polynomial growth. We use the standard fact:

**Lemma 1.1 (Laplace injectivity).** If two tempered distributions supported
in $\overline V_+$ have the same Laplace transform on $\mathcal T^+$, they
are equal.

Indeed, fixing a real future timelike $\eta$, the function
$\xi\mapsto\mathcal L T(\eta+i\xi)$ is the Fourier transform of the
exponentially weighted distribution $e^{-\eta\cdot x}T$, so vanishing of
$\mathcal L T$ on the tube forces $T=0$; see e.g. the standard Paley–Wiener
argument for distributions supported in a proper cone. We use only
uniqueness and the elementary integration-by-parts identity
\[
  \mathcal L(P_m T)(q)=(q^2+m^2)\,\mathcal L T(q)
\tag{1.1}
\]
for tempered $T$ supported in $\overline V_+$. The multiplier $q^2+m^2$ is
zero-free on $\mathcal T^+$: if $q=a+ib$ with $a\in V_+$ and
$q^2+m^2=0$, then $b^2=a^2+m^2>0$ and $a\cdot b=0$, contradicting the fact
that the Minkowski orthogonal complement of a timelike vector is spacelike.
Thus $(q^2+m^2)^{-\alpha}$ is a holomorphic branch on the connected tube,
positive on real future timelike $q$.

### 1.2 Radial reduction and Bessel identity

For a smooth function $f(s)$ of $s=t^2-|\mathbf x|^2$ one has, on $V_+$,
\[
  \Box f(s)=4s\,f''(s)+2n\,f'(s),\qquad n=d+1.
\tag{1.2}
\]
Indeed, setting $r=|\mathbf x|$, $\partial_t^2f=2f'+4t^2f''$ and
$\Delta f=-2d\,f'+4r^2f''$, whence
$\Box f=2(d+1)f'+4(t^2-r^2)f''$.

Now set $u=\sqrt{s}\in(0,\infty)$ and $f(s)=g(u)$. Since
$d/ds=(2u)^{-1}d/du$, (1.2) becomes
\[
  \Box g(u)=g''(u)+\frac{n-1}{u}g'(u).
\tag{1.3}
\]
Hence
\[
  P_m g(u)=L_n g(u):=g''(u)+\frac{n-1}{u}g'(u)+m^2g(u).
\tag{1.4}
\]

For real $\alpha$ put $\nu=\alpha-n/2=\alpha-(d+1)/2$ and
$h_\nu(u):=u^\nu J_\nu(mu)$. The Bessel equation,
\[
  J_\nu''(z)+\frac1zJ_\nu'(z)+\left(1-\frac{\nu^2}{z^2}\right)J_\nu(z)=0,
\]
gives
\[
  h_\nu''(u)+m^2 h_\nu(u)=\frac{2\nu-1}{u}\,h_\nu'(u).
\]
Using $(d/du)(u^\nu J_\nu(mu))=m\,u^\nu J_{\nu-1}(mu)$, we obtain
\[
  L_n h_\nu(u)
  =(2\nu+n-2)\,\frac{h_\nu'(u)}{u}
  =2(\alpha-1)\,m\,u^{\nu-1}J_{\nu-1}(mu).
\tag{1.5}
\]
Let
\[
  g_\alpha(u):=C_\alpha h_{\alpha-n/2}(u)
  =C_\alpha\,u^\nu J_\nu(mu),
  \qquad C_\alpha=\frac{1}{2^d\pi^{(d-1)/2}\Gamma(\alpha)(2m)^\nu}.
\tag{1.6}
\]
The constants satisfy
\[
  2(\alpha-1)m\,C_\alpha=C_{\alpha-1}\qquad(\alpha>1),
\tag{1.7}
\]
as follows from $\Gamma(\alpha)=(\alpha-1)\Gamma(\alpha-1)$ and
$(2m)^\nu=2m\,(2m)^{\nu-1}$. Therefore (1.5) yields the exact pointwise
recursion on $V_+$:
\[
  P_m g_\alpha=g_{\alpha-1}\qquad(\alpha>1).
\tag{1.8}
\]
Equivalently, for every $\alpha>0$,
\[
  P_m g_{\alpha+1}=g_\alpha\qquad\text{on }V_+.
\tag{1.9}
\]

---

## 2. The explicit kernel for $\alpha>\alpha_0$

### 2.1 Local integrability and growth

Assume $\alpha>\alpha_0=(d-1)/2$, so $\nu=\alpha-(d+1)/2>-1$. For real
$u>0$,
\[
  g_\alpha(u)=C_\alpha u^\nu J_\nu(mu).
\]
As $u\downarrow0$, $J_\nu(z)\sim (z/2)^\nu/\Gamma(\nu+1)$, hence
\[
  g_\alpha(u)=O(u^{2\nu})=O(s^\nu).
\tag{2.1}
\]
Since $\nu>-1$, $g_\alpha$ is integrable across the smooth light cone in the
transverse $s$-variable. Near the apex $\rho=\sqrt{t^2+|\mathbf x|^2}\to0$,
$s\asymp\rho^2$, so $g_\alpha=O(\rho^{2\nu})$; the spacetime volume element
is $\rho^{d}d\rho$ and
\[
  d+2\nu=d+2\alpha-(d+1)=2\alpha-1>-1,
\tag{2.2}
\]
so the apex is integrable. At infinity, the standard Bessel bound
$|J_\nu(z)|\le C z^{-1/2}$ for $z\ge1$ gives polynomial growth
$|g_\alpha|\le C' u^{\nu-1/2}+C''$. Hence $g_\alpha$ defines a tempered
locally integrable function on $\overline V_+$ (extended by zero outside the
future cone and along the cone).

### 2.2 Laplace transform calculation

We prove:

**Lemma 2.1.** For every $d\ge1$, $m>0$, $\alpha>\alpha_0$, and real
$q$ in the future cone,
\[
  \int_{\overline V_+}g_\alpha(t,\mathbf x)\,e^{-q\cdot x}\,dt\,d^dx
  =(q^2+m^2)^{-\alpha}.
\tag{2.3}
\]

*Proof.* By Lorentz invariance of both sides (the function $g_\alpha$ depends
only on $t$ and $t^2-|\mathbf x|^2$, and $V_+$ is Lorentz invariant), it is
enough to take $q=(s_0,\mathbf 0)$ with $s_0>0$. Put
\[
  \rho:=\frac{d-1}{2},\qquad n=d+1=2\rho+2,
  \qquad S_{d-1}:=\frac{2\pi^{d/2}}{\Gamma(d/2)}.
\]
Use future-cone hyperbolic coordinates
\[
  t=u\cosh\psi,\qquad r=u\sinh\psi,\qquad u>0,\quad \psi\ge0,
\]
in which $s=u^2$ and
\[
  dt\,d^dx=S_{d-1}\,u^d\sinh^{d-1}\psi\,du\,d\psi.
\]
Then
\[
  \mathcal L g_\alpha(s_0,\mathbf 0)
  =S_{d-1}\int_0^\infty g_\alpha(u)u^d\,du
    \int_0^\infty e^{-s_0u\cosh\psi}\sinh^{2\rho}\psi\,d\psi .
\]
The inner integral is the standard Bessel-$K$ integral
\[
  \int_0^\infty e^{-z\cosh\psi}\sinh^{2\rho}\psi\,d\psi
  =\frac{\Gamma(\rho+\frac12)}{\sqrt\pi}
    \left(\frac{2}{z}\right)^\rho K_\rho(z),
\tag{2.4}
\]
valid for $\Re z>0$ and $\rho\ge0$ (it follows, for example, by expanding
$\sinh^{2\rho}\psi$ in exponentials or from the standard integral
representation of $K_\rho$). With $z=s_0u$ and
$g_\alpha(u)=C_\alpha u^\nu J_\nu(mu)$, where $\nu=\alpha-\rho-1$ and
$\rho+1+\nu=\alpha$, we get
\[
  \mathcal L g_\alpha(s_0,\mathbf 0)
  =S_{d-1}\frac{\Gamma(\rho+\frac12)}{\sqrt\pi}
    \left(\frac{2}{s_0}\right)^\rho C_\alpha\,
    I(m,s_0),
\tag{2.5}
\]
where
\[
  I(m,s_0):=\int_0^\infty u^\alpha J_\nu(mu)K_\rho(s_0u)\,du.
\tag{2.6}
\]

We evaluate $I$. First suppose $0<m<s_0$. Insert the convergent series
\[
  J_\nu(mu)=\sum_{k=0}^\infty
    \frac{(-1)^k(mu/2)^{2k+\nu}}{k!\,\Gamma(k+\nu+1)}
\]
and use, for $q>-1$,
\[
  \int_0^\infty u^q K_\rho(s_0u)\,du
  =s_0^{-(q+1)}2^{q-1}
    \Gamma\!\left(\frac{q+1+\rho}{2}\right)
    \Gamma\!\left(\frac{q+1-\rho}{2}\right).
\tag{2.7}
\]
(Formula (2.7) is the standard Mellin transform of $K_\rho$.) Absolute
convergence of the termwise integration for $0<m<s_0$ follows from
$K_\rho(s_0u)\sim \sqrt{\pi/(2s_0u)}e^{-s_0u}$ and from the bound
$\sum_k |(mu/2)^{2k+\nu}/k!\Gamma(k+\nu+1)|=O(e^{mu}u^{-1/2})$ together with
$\nu>-1$. Here $q=\alpha+\nu+2k$, hence
$q+1+\rho=2(\alpha+k)$ and $q+1-\rho=2\alpha-2\rho+2k$, so after division by
$2$ the two Gamma factors are $\Gamma(\alpha+k)$ and
$\Gamma(\alpha-\rho+k)=\Gamma(\nu+1+k)$. The second cancels the Bessel
denominator. Collecting powers gives, exactly,
\[
  I(m,s_0)
  =m^\nu 2^{\alpha-1}\Gamma(\alpha)\,
    s_0^\rho(s_0^2+m^2)^{-\alpha}
    \qquad(0<m<s_0),
\tag{2.8}
\]
because
\[
  \sum_{k=0}^\infty\frac{\Gamma(\alpha+k)}{k!}
    \left(\frac{m^2}{s_0^2}\right)^k
  =\Gamma(\alpha)\left(1+\frac{m^2}{s_0^2}\right)^{-\alpha}.
\]
For fixed $s_0>0$, both sides of (2.8) extend holomorphically in the strip
$|\operatorname{Im}m|<s_0$: the integral converges there since
$|J_\nu(mu)|\le C_\varepsilon e^{|\operatorname{Im}m|u}$ for $\Re m\ge0$,
and the right side has no singularity inside the strip. By the identity
theorem for holomorphic functions, (2.8) holds for all $m>0$.

Substituting (2.8) and $C_\alpha$ into (2.5), and using
$S_{d-1}=2\pi^{\rho+1/2}/\Gamma(\rho+\frac12)$ together with
$d=2\rho+1$ and $\nu=\alpha-\rho-1$, we find
\[
  \mathcal L g_\alpha(s_0,\mathbf 0)
  =2^{\rho+1}\pi^\rho\cdot
    \frac{1}{2^{2\rho+1}\pi^\rho\Gamma(\alpha)(2m)^\nu}\cdot
    2^{\alpha-1}\Gamma(\alpha)m^\nu\,
    (s_0^2+m^2)^{-\alpha}
  =(s_0^2+m^2)^{-\alpha},
\]
because the powers of $2$ combine as
$2^{\rho+1-(2\rho+1)+(\alpha-1)-\nu}=2^{\alpha-\rho-1-\nu}=1$ and
$m^\nu$ cancels against $(2m)^\nu$ up to the accounted factor $2^{-\nu}$.
This proves (2.3). $\square$

By Lemma 1.1, for $\alpha>\alpha_0$, the unique causal kernel $G_\alpha$ is
$g_\alpha\,dt\,d^dx$. This proves (0.4).

---

## 3. All positive orders, support, and positivity

### 3.1 Definition for arbitrary $\alpha>0$

Let $\alpha>0$ and choose $N\in\mathbb N$ with $\alpha+N>\alpha_0$. Define
\[
  G_\alpha:=P_m^N\bigl(g_{\alpha+N}\mathbf 1_{\overline V_+}\bigr),
\tag{3.1}
\]
where the right side is a distributional derivative of a tempered function.
It is supported in $\overline V_+$. By (1.1) and Lemma 2.1,
\[
  \mathcal L G_\alpha(q)
  =(q^2+m^2)^N(q^2+m^2)^{-(\alpha+N)}
  =(q^2+m^2)^{-\alpha}.
\tag{3.2}
\]
If $N$ is replaced by another $N'$ with $\alpha+N'>\alpha_0$, the two
expressions have the same Laplace transform and are supported in
$\overline V_+$; Lemma 1.1 shows that they coincide. Thus (3.1) is
independent of $N$, and (0.5) is established. In particular, (0.5) is an
explicit finite-derivative formula for every positive order.

### 3.2 Interior restriction

Let $\varphi\in C_c^\infty(V_+)$. Since $\operatorname{supp}\varphi$ is a
compact subset of the open cone, integration by parts has no boundary
terms. Using the symmetry of $P_m=\partial_t^2-\Delta+m^2$,
\[
  \langle G_\alpha,\varphi\rangle
  =\langle g_{\alpha+N},P_m^N\varphi\rangle
  =\int_{V_+}g_{\alpha+N}\,P_m^N\varphi\,dt\,d^dx
  =\int_{V_+}(P_m^N g_{\alpha+N})\,\varphi\,dt\,d^dx.
\]
The pointwise identity (1.9) applies successively to the exponents
$\alpha+N,\alpha+N-1,\dots,\alpha+1$ (all are $>1$), because every
exponent in the differentiated steps is of the form $\alpha+j$ with
$j\ge1$. Hence $P_m^N g_{\alpha+N}=g_\alpha$ on $V_+$, proving (0.6).

### 3.3 Support theorem

For every real $\nu$, the Bessel function $J_\nu$ is not identically zero on
$(0,\infty)$; this follows for example from the large-argument asymptotic
stated in (3.3) below. Hence $g_\alpha(t,\mathbf x)\ne0$ for some, and in
fact infinitely many, points of the connected open cone $V_+$. Since
$g_\alpha$ is real-analytic on $V_+$ (here $u>0$), its zero set has empty
interior. Therefore every neighborhood of every point of $V_+$ contains a
point where $G_\alpha$ is a nonzero smooth function; by definition of
distributional support,
\[
  V_+\subseteq \operatorname{supp}G_\alpha.
\]
On the other hand, $G_\alpha$ is supported in the closed cone
$\overline V_+$. Since $V_+$ is dense in $\overline V_+$ and the support is
closed,
\[
  \operatorname{supp}G_\alpha=\overline V_+.
\]
This proves (0.7) for all $\alpha>0$.

In particular, for $m>0$ there is no $\alpha>0$ for which
$\operatorname{supp}G_\alpha\subseteq\partial V_+$; no fractional order
restores sharp Huygens propagation.

### 3.4 Large-time asymptotics and failure of positivity

We use the standard large-argument asymptotic, valid for every fixed real
$\nu$:
\[
  J_\nu(z)=\sqrt{\frac{2}{\pi z}}\,
    \cos\!\left(z-\frac{\nu\pi}{2}-\frac{\pi}{4}\right)
    +O\!\left(z^{-3/2}\right),
  \qquad z\to+\infty.
\tag{3.3}
\]
Since $g_\alpha$ is the interior restriction (0.6) for every $\alpha>0$, even
when the full distribution is singular at the cone, strictly inside $V_+$ we
may insert $u=\sqrt{t^2-|\mathbf x|^2}$. For fixed $\mathbf x$, as
$t\to+\infty$,
\[
  u=t+O(t^{-1}),\qquad
  u^{\nu-1/2}=t^{\nu-1/2}(1+O(t^{-2})),
\]
and $mu=mt+O(t^{-1})$. Together with (3.3) this gives
\[
  g_\alpha(t,\mathbf x)
  =C_\alpha\sqrt{\frac{2}{\pi m}}\,
    t^{\nu-1/2}
    \cos\!\left(mt-\frac{\nu\pi}{2}-\frac{\pi}{4}\right)
    +O\!\left(t^{\nu-3/2}\right).
\]
Since $\nu-1/2=\alpha-(d+2)/2$ and $\nu-3/2=\alpha-(d+4)/2$, this is
(0.8), with $A_{d,\alpha,m}=C_\alpha\sqrt{2/(\pi m)}>0$.

Choose a sequence $t_j\to+\infty$ with
$mt_j-\nu\pi/2-\pi/4\equiv\pi\pmod{2\pi}$. Then the leading term in (0.8)
is strictly negative of order $-A_{d,\alpha,m}t_j^{\alpha-(d+2)/2}$, while
the error is $O(t_j^{\alpha-(d+4)/2})=o(t_j^{\alpha-(d+2)/2})$. Hence
$g_\alpha(t_j,\mathbf 0)<0$ for all sufficiently large $j$. In particular,
for any such $t_j$, choose a nonnegative test function
$0\le\varphi\in C_c^\infty(V_+)$ supported in a small ball around
$(t_j,\mathbf 0)$ on which $g_\alpha<0$; then
\[
  \langle G_\alpha,\varphi\rangle
  =\int_{V_+}g_\alpha\varphi\,dt\,d^dx<0.
\]
Thus $G_\alpha$ is not a positive distribution. This holds for every
$\alpha>0$, $m>0$, and $d\ge1$, proving item 4 of the summary.

For completeness, the tail (0.8) also shows that in $1+1$ and $3+1$ the
classical massive tails of volume I are recovered:

- $d=1$, $\alpha=1$: $\nu=0$, $C_1=1/2$,
  \[
    g_1(t,x)=\tfrac12 J_0(m\sqrt{t^2-x^2}),
  \]
  with tail $\frac{1}{\sqrt{2\pi m}}\,t^{-1/2}\cos(mt-\pi/4)+O(t^{-3/2})$,
  matching volume I, (7.4).
- $d=3$, $\alpha=1$ (outside the range $\alpha>\alpha_0=1$ of (0.4), but
  still given by the interior formula (3.2) and (0.5)): $\nu=-1$,
  $C_1=m/(4\pi)$,
  \[
    g_1(t,\mathbf x)=-\frac{m}{4\pi}
      \frac{J_1(m\sqrt{t^2-|\mathbf x|^2})}{\sqrt{t^2-|\mathbf x|^2}},
  \]
  whose tail is $-\sqrt{2m}/(4\pi^{3/2})t^{-3/2}
  \cos(mt-3\pi/4)+O(t^{-5/2})$, matching volume I, (7.3).

---

## 4. Relation to archived work, corollaries, scope

### 4.1 Massless limit and comparison with `smy587bzq/m6`

As $m\downarrow0$ with $\alpha>\alpha_0$, using
$J_\nu(z)\sim (z/2)^\nu/\Gamma(\nu+1)$ gives
\[
  g_\alpha(t,\mathbf x)\longrightarrow
  \frac{\mathbf 1_{\{t>|\mathbf x|\}}\,
        s(t,\mathbf x)^{\alpha-(d+1)/2}}
       {2^{2\alpha-1}\pi^{(d-1)/2}\Gamma(\alpha)\Gamma(\alpha-\alpha_0)}.
\tag{4.1}
\]
This coefficient simplifies from (0.2)–(0.3):
\[
  \frac{1}{2^d\pi^{(d-1)/2}\Gamma(\alpha)}
  \cdot\frac{1}{4^{\nu}\Gamma(\nu+1)}
  =\frac{1}{2^{2\alpha-1}\pi^{(d-1)/2}
    \Gamma(\alpha)\Gamma(\alpha-(d-1)/2)}.
\]
This is exactly the massless Riesz density $R_{2\alpha}^{(n)}$ from
`results/relativistic_mechanics_findings_ii/swarm_smy587bzq_m6/report.md`
for $\alpha>\alpha_0$. At the same time, for every $m>0$ formula (0.8)
forces oscillations and negative values at arbitrarily large times. Thus
positivity of the massless kernel for $\alpha>\alpha_0$ is unstable under
turning on any positive mass: the massless positivity threshold disappears
completely, not merely shifts.

### 4.2 Explicit low-dimensional formulas

The general formula (0.4) gives (0.9) for $d=1$ (valid all $\alpha>0$
because $\alpha_0=0$) and (0.10) for $d=3$ and $\alpha>1$. At the threshold
$d=3,\alpha=1$, the derivative representation (0.5) with $N=1$ reads
\[
  G_1^{(3,m)}=P_m\left[
    \mathbf 1_{\{t>|\mathbf x|\}}\frac{J_0(m\sqrt{t^2-|\mathbf x|^2})}{8\pi}
  \right],
\]
which is an exact distributional form; its interior part is the volume I
tail (7.2), and its light-cone part is the volume I delta term
$\delta(t-|\mathbf x|)/(4\pi|\mathbf x|)$.

For $d=1,\alpha=2$, (0.9) gives
\[
  g_2(t,x)=\frac{\sqrt{t^2-x^2}}{4m}J_1(m\sqrt{t^2-x^2}),
\]
which is also checked directly by $P_m g_2=g_1$.

### 4.3 Scope and limitations

- The result is for flat Minkowski space $\mathbb R^{1,d}$, $m>0$,
  $\alpha>0$, and the Lorentz-invariant future-tube branch
  $(q^2+m^2)^{-\alpha}$. Other boundary prescriptions, curved spacetimes,
  finite temperature, and Källén–Lehmann spectral decompositions are not
  treated.
- For $\alpha>\alpha_0$, $G_\alpha$ is an explicit locally integrable
  function without separate cone-supported terms. For $0<\alpha\le\alpha_0$
  the full kernel is given by the finite derivative formula (0.5); its
  restriction to $V_+$ is the Bessel function (0.6), while explicit
  separate cone-supported finite-part terms are not extracted here. The
  support and non-positivity theorems nevertheless hold for all
  $\alpha>0$ via (0.5)–(0.6).
- “Positive” means positive as a distribution (positive Radon measure), not
  Hilbert-space or reflection positivity.
- Huygens property means distributional support contained in
  $\partial V_+$.
- No literature-priority claim is made. Standard Bessel identities,
  asymptotic formulas, and Laplace-transform uniqueness are cited as
  standard tools, not re-proved as new results.

---

## 5. Deterministic verification

`verify.py` runs deterministic symbolic and numerical checks (SymPy,
mpmath, and SciPy quadrature) and prints `ALL CHECKS PASSED`. It checks:

1. symbolic coefficient identities: the recurrence
   $2(\alpha-1)mC_\alpha=C_{\alpha-1}$, the massless limit coefficient
   (4.1), and the archived $1+1$ / $3+1$ specializations;
2. numerical verification of the radial Bessel identity
   $P_m g_\beta=g_{\beta-1}$ for several $d$ and $\beta$;
3. numerical verification of the Bessel-$K$ identity (2.4) and of the
   reduced integral (2.8);
4. direct numerical evaluation of the spacetime Laplace integral (2.3)
   for $d=1,2,3$ and several $\alpha,m,s_0$, without using the Mellin
   evaluation (2.7);
5. explicit negative sampling points of $g_\alpha$ on $V_+$ for orders
   below, at, and above $\alpha_0$ in $d=1,2,3,4$;
6. the large-time asymptotic (0.8) and the exact volume I limits
   $d=1,\alpha=1$ and $d=3,\alpha=1,2$;
7. the small-$m$ massless coefficient (4.1).

The saved output is in `verify_output.txt` and ends with
`ALL CHECKS PASSED`.
