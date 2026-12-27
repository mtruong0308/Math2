# Exact heat-tensor identity, trace formula, and non-Ricci obstruction for the quadratic spectral fractional tensor $Q_s$

**Member:** `m2` — **swarm:** `smy53zv3c` — **direction:** `d5` (DG2, Part VII/VIII geometric tensors).

**Status.** Complete, self-contained theorem with proofs and explicit constants; deterministic verification in `verify.py` (saved output `verify_output.txt`, ending in `ALL CHECKS PASSED`). No claim of literature priority is made. Classical, archived and new inputs are separated in `sources.md`.

---

## 0. Result in one page

Let $(M,g)$ be a closed connected Riemannian manifold of dimension $n\ge1$, with
nonpositive Laplace–Beltrami operator $\Delta_g\le0$, nonnegative operator
$L:=-\Delta_g$, eigenvalues $0=\lambda_0<\lambda_1\le\lambda_2\le\cdots$ and
$L^2$-orthonormal real eigenfunctions $\{\varphi_j\}_{j\ge0}$,
$L\varphi_j=\lambda_j\varphi_j$. Put
\[
V:=\operatorname{Vol}_g(M),\qquad
G_s(x,y):=\sum_{j=1}^\infty \lambda_j^{-s}\varphi_j(x)\varphi_j(y),
\qquad
Q_s(x)(v,w):=\sum_{j=1}^\infty \lambda_j^{-s}\,
d\varphi_j(x)(v)\,d\varphi_j(x)(w),
\tag{0.1}
\]
the spectral Green kernel and the archived quadratic tensor of Part VII
(recalled in (1.1) below), defined for $s>n/2$ and $s>n/2+1$ respectively.

**Theorem (main theorem).**

1. **Heat-tensor representation and exact first local curvature expansion.**
   For $t>0$ define the tensor
   \[
   H_t(x)(v,w):=\sum_{j=1}^\infty e^{-t\lambda_j}\,
   d\varphi_j(x)(v)\,d\varphi_j(x)(w).
   \tag{0.2}
   \]
   Then for every $s>n/2+1$ and every $x\in M$,
   \[
   \boxed{\;
   Q_s(x)=\frac{1}{\Gamma(s)}\int_0^\infty t^{s-1}H_t(x)\,dt\;,
   }\tag{0.3}
   \]
   and, uniformly in $x\in M$ and in any compact set of tangent vectors $v$,
   \[
   \boxed{\;
   H_t(x)(v,v)
   =(4\pi t)^{-n/2}\left[
     \frac{|v|_g^2}{2t}
     +\frac{R(x)}{12}\,|v|_g^2
     -\frac16\,\operatorname{Ric}_x(v,v)
     +O(t)\,|v|_g^2
   \right]
   \qquad(t\downarrow0),
   }\tag{0.4}
   \]
   where $R=\operatorname{tr}_g\operatorname{Ric}$ is the scalar curvature.

2. **Exact trace decomposition.** For every $s>n/2+1$ and every $x\in M$,
   \[
   \boxed{\;
   \operatorname{tr}_g Q_s(x)
   =G_{s-1}(x,x)+\frac12\,\Delta_g\!\bigl(G_s(x,x)\bigr).
   }\tag{0.5}
   \]
   Equivalently, $\operatorname{tr}_g Q_s/n$ is an exact metric part and
   \[
   Q_s(x)=\frac1n\left(G_{s-1}(x,x)+\frac12\Delta_g G_s(x,x)\right)g_x
   \;+\;Q_s^0(x),\qquad \operatorname{tr}_g Q_s^0(x)=0.
   \tag{0.6}
   \]

3. **All round spheres.** Let $S^n$ be the unit round sphere with volume
   $\omega_n=2\pi^{(n+1)/2}/\Gamma((n+1)/2)$ and
   $N_l=\binom{n+l}{n}-\binom{n+l-2}{n}$ ($l\ge1$). For $s>n/2+1$,
   \[
   \boxed{\;
   Q_s^{S^n}=\frac{A_{s-1}(n)}{n}\,g_{S^n},
   \qquad
   A_\sigma(n):=\frac1{\omega_n}\sum_{l=1}^\infty
   \frac{N_l}{[l(l+n-1)]^\sigma}.
   }\tag{0.7}
   \]
   For $n=2$, (0.7) gives
   $Q_s^{S^2}=\frac{1}{8\pi}\sum_{l\ge1}\frac{2l+1}{[l(l+1)]^{s-1}}g_{S^2}$,
   which recovers Theorem B of the accepted report `swarm_smy52qsdd_m5`
   (not claimed as new).

4. **Sharp non-Ricci obstruction on an anisotropic flat torus.** Let
   $\mathbb T^2_{1,2}:=\mathbb R^2/(\mathbb Z\times 2\mathbb Z)$ with the flat
   metric $dx_1^2+dx_2^2$ and coordinate unit vectors $e_1,e_2$. Then
   $\operatorname{Ric}\equiv0$, while at every point
   \[
   \boxed{\;
   Q_3^{\mathbb T^2_{1,2}}
   =\frac{1}{32\pi^4}
   \begin{pmatrix} A_1 & 0\\ 0 & A_2\end{pmatrix},
   \quad
   A_1=\sum_{(m,n)\ne(0,0)}\frac{m^2}{(m^2+n^2/4)^3},\quad
   A_2=\sum_{(m,n)\ne(0,0)}\frac{n^2/4}{(m^2+n^2/4)^3},
   }\tag{0.8}
   \]
   with the certified bounds
   \[
   \boxed{\;5<A_1<6,\qquad 36<A_2<37.\;}\tag{0.9}
   \]
   Hence
   \[
   Q_3(e_1,e_1)<\frac{3}{16\pi^4}<\frac{9}{8\pi^4}<Q_3(e_2,e_2),
   \qquad Q_3(e_2,e_2)>6\,Q_3(e_1,e_1),
   \tag{0.10}
   \]
   so the traceless part $Q_3^0$ is nonzero. Consequently there do **not**
   exist smooth functions $\alpha,\beta$ on a general closed surface with
   \[
   Q_s=\alpha\,g+\beta\,\operatorname{Ric}
   \quad\text{for }s=3
   \]
   (and in particular no constants $\alpha(n,s),\beta(n,s)$ can give such an
   identity in general). More generally no pointwise natural tensor built
   polynomially from the metric and its curvature tensors can equal $Q_s$ on
   every closed manifold: all curvature tensors vanish on the flat torus,
   where $Q_3$ is the nonzero anisotropic tensor (0.8).

---

## 1. Archived inputs and conventions

We keep the conventions of Part VII of
`results/fractional_differential_geometry_findings.tex`:

* $L=-\Delta_g\ge0$ on a closed connected $n$-manifold;
* $\lambda_0=0$, $\varphi_0\equiv V^{-1/2}$, and $(\varphi_j)_{j\ge0}$ is
  $L^2(M,g)$-orthonormal;
* for $s>n/2$, $G_s$ is pointwise defined and continuous off the diagonal,
  and $G_s(x,x)$ is finite and uniformly bounded (Part VII, Theorem 1 and its
  proof);
* for $s>n/2+1$ the archived Part VII, Theorem 2, formulas (3.3)–(3.4), gives
  a smooth positive definite symmetric $2$-tensor $Q_s$ with
  \[
  R_s(x,\exp_x v)=Q_s(x)(v,v)+o(|v|_g^2),
  \qquad
  Q_s(x)(v,v)=\sum_{j=1}^\infty\lambda_j^{-s}
  \bigl(d\varphi_j(x)(v)\bigr)^2,
  \tag{1.1}
  \]
  the series converging absolutely and uniformly;
* for the flat torus the archived Part VII, Proposition 5, formula (6.2),
  identifies the spectral tensor as
  \[
  Q_s^{\mathbb T^n}(x)(v,v)
  =\frac{1}{(2\pi)^n}\sum_{\ell\in\mathbb Z^n\setminus\{0\}}
  |\ell|^{-2s}(\ell\cdot v)^2
  \qquad(s>n/2+1)
  \tag{1.2}
  \]
  on $\mathbb R^n/(2\pi\mathbb Z)^n$. Formula (0.8) below is the elementary
  rectangular-lattice rescaling of (1.2); it is recorded explicitly because
  the anisotropic aspect ratio is what produces the obstruction.

Classical inputs are the Minakshisundaram–Pleijel heat-kernel parametrix in
geodesic normal coordinates together with the first heat-kernel coefficients
recalled in Lemma 2.1. The new content is the tensor expansion (0.4), the
Mellin identity (0.3), the trace identity (0.5), the all-sphere formula
(0.7), and the flat-torus obstruction (0.8)–(0.10). All constants are
explicit.

---

## 2. The small-time heat tensor $H_t$

### Lemma 2.1 (classical two-term heat parametrix)

Let $p_t(x,y)=\sum_{j\ge0}e^{-t\lambda_j}\varphi_j(x)\varphi_j(y)$ be the
heat kernel of $\partial_t p_t=\Delta_g p_t$ on a closed manifold. In
geodesic normal coordinates $z=\exp_x^{-1}(y)$ at $x$,
\[
p_t(x,\exp_x z)
=(4\pi t)^{-n/2}e^{-|z|^2/(4t)}
\Bigl[a_0(x,z)+t\,a_1(x,z)+O(t^2)\Bigr],
\tag{2.1}
\]
with smooth coefficients satisfying
\[
a_0(x,z)=1+\frac1{12}\operatorname{Ric}_{ab}(x)z^az^b+O(|z|^3),
\qquad
a_0(x,0)=1,
\tag{2.2}
\]
\[
a_1(x,0)=\frac{R(x)}6,
\tag{2.3}
\]
uniformly in $x$ and in derivatives up to order two near $z=0$. In particular,
\[
p_t(x,x)=(4\pi t)^{-n/2}\left(1+\frac{t}{6}R(x)+O(t^2)\right).
\tag{2.4}
\]

**Proof.** This is the standard heat-kernel parametrix. For completeness, the
quadratic term in (2.2) comes from the Van Vleck factor: in geodesic normal
coordinates centered at $x$ the Van Vleck determinant is
$\Delta_{\mathrm{VM}}(x,\exp_x z)=\det(g(\exp_x z))^{-1/2}$, and the leading
heat-kernel coefficient is $a_0=\Delta_{\mathrm{VM}}^{1/2}$; hence
\[
a_0(x,z)=\bigl(\det g(\exp_x z)\bigr)^{-1/4},
\tag{2.5}
\]
and the Riemann-normal-coordinate expansion
$g_{ij}(z)=\delta_{ij}-\frac13 R_{ikjl}z^kz^l+O(|z|^3)$ gives
$\det g(z)=1-\frac13\operatorname{Ric}_{ab}(x)z^az^b+O(|z|^3)$; raising to
the power $-1/4$ yields (2.2). Formula (2.3) is the classical first heat
coefficient. Equivalently, (2.2)–(2.3) are confirmed directly from the radial
heat equation in the constant-curvature model; see Section 6 and `verify.py`.
∎

### Proposition 2.2 (exact tensor expansion of $H_t$)

For $t>0$ define the symmetric $2$-tensor $H_t$ by (0.2). Uniformly on $M$
and for every compact set of tangent vectors $v$,
\[
\boxed{\;
H_t(x)(v,w)=(4\pi t)^{-n/2}\left[
\frac{g_x(v,w)}{2t}
+\frac{R(x)}{12}g_x(v,w)
-\frac16\operatorname{Ric}_x(v,w)
+O(t)\,g_x(v,w)
\right].
}\tag{2.6}
\]
In particular
\[
\boxed{\;
\operatorname{tr}_g H_t(x)
=(4\pi t)^{-n/2}\left[
\frac n{2t}+\frac{n-2}{12}R(x)+O(t)
\right].
}\tag{2.7}
\]

**Proof.** Let
\[
D_t(x):=p_t(x,x)=\sum_{j\ge0}e^{-t\lambda_j}\varphi_j(x)^2.
\tag{2.8}
\]
Since $\varphi_0\equiv V^{-1/2}$ is constant, derivatives kill the $j=0$
term; hence, differentiating (2.8) twice,
\[
\nabla^2D_t(x)
=2\sum_{j\ge1}e^{-t\lambda_j}\Bigl[
d\varphi_j(x)\otimes d\varphi_j(x)
+\varphi_j(x)\nabla^2\varphi_j(x)\Bigr].
\tag{2.9}
\]
Thus, as symmetric $2$-tensors,
\[
H_t(x)=\frac12\nabla^2D_t(x)-B_t(x),
\qquad
B_t(x):=\sum_{j\ge1}e^{-t\lambda_j}
\varphi_j(x)\nabla^2\varphi_j(x).
\tag{2.10}
\]
On the other hand, for fixed $x$,
\[
B_t(x)=\nabla^2_y p_t(x,y)\big|_{y=x};
\tag{2.11}
\]
this is the Hessian of $y\mapsto p_t(x,y)$ at the diagonal in the $y$
variable (the $j=0$ term vanishes because $\varphi_0$ is constant).

Fix $x$ and evaluate $B_t(x)$ in normal coordinates $z$ centered at $x$. At
$z=0$ the Christoffel symbols vanish, so the covariant Hessian is the ordinary
Hessian in $z$. From (2.1)–(2.3) we have, to the needed order,
\[
p_t(x,\exp_x z)
=(4\pi t)^{-n/2}e^{-|z|^2/(4t)}
\left[
1+\frac1{12}R_{ab}z^az^b+\frac{t}{6}R+O(|z|^3+t|z|+t^2)
\right].
\tag{2.12}
\]
Differentiating twice at $z=0$ (all first derivatives of the bracket vanish
at $0$) gives
\[
\begin{aligned}
B_t(x)_{ij}
&=(4\pi t)^{-n/2}\left[
-\frac{\delta_{ij}}{2t}\left(1+\frac{t}{6}R\right)
+\frac{1}{12}\,\partial_i\partial_j(R_{ab}z^az^b)
+O(t)\right]\\
&=(4\pi t)^{-n/2}\left[
-\frac{\delta_{ij}}{2t}-\frac{R}{12}\delta_{ij}
+\frac16R_{ij}+O(t)\right].
\end{aligned}
\tag{2.13}
\]
On the other hand, from (2.4),
\[
\nabla^2 D_t(x)=\nabla^2\bigl[(4\pi t)^{-n/2}(1+tR/6+O(t^2))\bigr]
=(4\pi t)^{-n/2}\left[\frac t6\,\nabla^2R+O(t^2)\right]
=O(t)\,(4\pi t)^{-n/2}g.
\tag{2.14}
\]
Substituting (2.13)–(2.14) into (2.10) yields (2.6). Taking the trace and
using $\operatorname{tr}_g\operatorname{Ric}=R$ gives (2.7). ∎

As an independent check, the scalar identity
$\operatorname{tr}_g H_t
=-\partial_t D_t+\frac12\Delta_g D_t$
(obtained by summing
$|\nabla\varphi_j|^2=\lambda_j\varphi_j^2+\frac12\Delta(\varphi_j^2)$ with
weight $e^{-t\lambda_j}$) yields from (2.4) the same coefficient
$\frac{n-2}{12}R$ at order $t^0$; see Section 6.

---

## 3. Mellin identity and exact trace formula

### Proof of Theorem 1, part 1: (0.3)

For $s>n/2+1$, every term in the defining series (1.1) is nonnegative when
$v=w$. Using
\[
\lambda^{-s}=\frac{1}{\Gamma(s)}\int_0^\infty t^{s-1}e^{-t\lambda}\,dt
\qquad(\lambda>0,\ s>0)
\tag{3.1}
\]
and Tonelli's theorem for the nonnegative double series,
\[
\begin{aligned}
Q_s(x)(v,v)
&=\sum_{j\ge1}\lambda_j^{-s}(d\varphi_j(x)(v))^2\\
&=\frac{1}{\Gamma(s)}\int_0^\infty t^{s-1}
\sum_{j\ge1}e^{-t\lambda_j}(d\varphi_j(x)(v))^2\,dt
=\frac{1}{\Gamma(s)}\int_0^\infty t^{s-1}H_t(x)(v,v)\,dt.
\end{aligned}
\tag{3.2}
\]
Polarizing the symmetric bilinear forms gives the tensor identity (0.3). The
integral converges at $t\downarrow0$ because (2.6) gives
$t^{s-1}H_t=O(t^{s-n/2-2})$ and $s-n/2-2>-1$; at $t\to\infty$ it converges
exponentially since $\lambda_1>0$. ∎

### Proof of Theorem 1, part 2: (0.5)

Fix $s>n/2+1$ and $x_0\in M$. For $s>n/2+1$, the kernel $G_s$ is $C^2$ on
$M\times M$ (the local singular term has homogeneity $2s-n>2$; see also
(1.1)), and $G_{s-1}$ is finite and continuous at the diagonal because
$s-1>n/2$. Away from the diagonal the spectral eigenfunction expansion gives
$L_yG_s(x,y)=G_{s-1}(x,y)$, hence by continuity up to the diagonal,
\[
-\Delta_yG_s(x,y)\big|_{y=x}=G_{s-1}(x,x).
\tag{3.3}
\]
Let $D_s(x):=G_s(x,x)$. We evaluate $\Delta_gD_s(x_0)$ in geodesic normal
coordinates at $x_0$ (where first derivatives of the metric and the
Christoffel symbols vanish at $x_0$). Writing $x=x_0+z$, the chain rule gives
\[
\begin{aligned}
(\Delta_gD_s)(x_0)
&=\sum_{i=1}^n
\partial_{z_i}^2\big|_{z=0}G_s(x_0+z,x_0+z)\\
&=\Delta_xG_s(x_0,x_0)
+2\sum_{i=1}^n\partial_{x_i}\partial_{y_i}G_s(x,y)\big|_{x=y=x_0}
+\Delta_yG_s(x_0,x_0).
\end{aligned}
\tag{3.4}
\]
By symmetry $G_s(x,y)=G_s(y,x)$, the first and last terms are equal. The
mixed term is
\[
\sum_{i=1}^n\partial_{x_i}\partial_{y_i}G_s(x,y)\big|_{x=y}
=\sum_{j=1}^\infty\lambda_j^{-s}
\sum_{i=1}^n\partial_i\varphi_j(x)\,\partial_i\varphi_j(x)
=\operatorname{tr}_g Q_s(x).
\tag{3.5}
\]
Combining (3.3)–(3.5),
\[
\Delta_gD_s(x_0)=2\,\Delta_yG_s(x_0,x_0)+2\operatorname{tr}_g Q_s(x_0)
=-2G_{s-1}(x_0,x_0)+2\operatorname{tr}_g Q_s(x_0),
\tag{3.6}
\]
which is (0.5). The decomposition (0.6) is its trace-free rearrangement. ∎

**Remark 3.1 (nonlocality of the trace part).** On a flat torus
$D_s(x)=G_s(x,x)$ is constant, so (0.5) reduces to
$\operatorname{tr}_gQ_s(x)=G_{s-1}(x,x)$, a global spectral invariant of the
lattice (see (4.4) and (4.6) below). Thus even the scalar coefficient in (0.6) is not a
local curvature quantity in general.

### Proof of Theorem 1, part 3: (0.7)

On the unit round sphere $S^n$, rotational invariance gives
$G_s(x,x)=A_s(n)$ independent of $x$, with
\[
A_s(n)=\frac1{\omega_n}\sum_{l=1}^\infty
\frac{N_l}{[l(l+n-1)]^s},
\tag{3.7}
\]
where the addition theorem for spherical harmonics gives the multiplicity
$N_l$ and eigenvalue $l(l+n-1)$. Hence $\Delta_g G_s(x,x)=0$ and the trace
identity (0.5) gives
\[
\operatorname{tr}_gQ_s^{S^n}=A_{s-1}(n)
\qquad(s>n/2+1).
\tag{3.8}
\]
The isotropy representation of $SO(n+1)$ on $T_xS^n$ is irreducible, so every
$SO(n+1)$-invariant symmetric $2$-tensor is a scalar multiple of the round
metric. Since $Q_s$ is spectrally/rotationally invariant,
$Q_s^{S^n}=\alpha_s g$, and tracing gives $n\alpha_s=A_{s-1}(n)$. This proves
(0.7).

For $n=2$: $\omega_2=4\pi$, $N_l=2l+1$, $\lambda_l=l(l+1)$, so
\[
Q_s^{S^2}=\frac{1}{8\pi}\sum_{l=1}^\infty
\frac{2l+1}{[l(l+1)]^{s-1}}\,g_{S^2}.
\tag{3.9}
\]
This is precisely Theorem B of `swarm_smy52qsdd_m5` (with
$\Sigma(s-1)=\sum(2l+1)/[l(l+1)]^{s-1}$); we record it only as a consistency
check of (0.5), not as a new result. For $n=1$,
(0.7) gives $Q_s^{S^1}=\frac1\pi\zeta(2s-2)\,g_{S^1}$, also consistent with
the Fourier formulas.

---

## 4. Anisotropic flat torus: sharp obstruction to a Ricci decomposition

### 4.1 Rectangular flat tori

Let $L_1,L_2>0$ and
\[
\mathbb T^2_{L_1,L_2}:=\mathbb R^2/(L_1\mathbb Z\times L_2\mathbb Z),
\qquad g=dx_1^2+dx_2^2.
\tag{4.1}
\]
The functions
\[
\varphi_k(x)=\frac{1}{\sqrt{L_1L_2}}
\exp\!\left(2\pi i\left(\frac{k_1x_1}{L_1}
+\frac{k_2x_2}{L_2}\right)\right),\qquad k=(k_1,k_2)\in\mathbb Z^2,
\tag{4.2}
\]
form an orthonormal eigenbasis with
\[
\lambda_k=(2\pi)^2\left(\frac{k_1^2}{L_1^2}
+\frac{k_2^2}{L_2^2}\right).
\tag{4.3}
\]
For coordinate unit vectors $e_i$ and $s>2$ (the dimension is $n=2$, so
$s>n/2+1=2$), formula (1.1) gives
\[
Q_s(e_i,e_i)
=\frac{1}{L_1L_2}\sum_{k\ne0}\lambda_k^{-s}
\left(\frac{2\pi k_i}{L_i}\right)^2,
\tag{4.4}
\]
and $Q_s(e_1,e_2)=0$ by the oddness of $k_1k_2$ under $k_1\mapsto-k_1$.
Formula (4.4) is the rectangular rescaling of the archived (1.2).

### 4.2 The torus $\mathbb T^2_{1,2}$ at $s=3$

Take $L_1=1$, $L_2=2$, $s=3$. Then (4.4) becomes
\[
Q_3(e_1,e_1)=\frac{1}{32\pi^4}A_1,
\qquad
Q_3(e_2,e_2)=\frac{1}{32\pi^4}A_2,
\tag{4.5}
\]
with $A_1,A_2$ exactly as in (0.8):
\[
A_1=\sum_{k\ne0}\frac{k_1^2}{(k_1^2+k_2^2/4)^3},
\qquad
A_2=\sum_{k\ne0}\frac{k_2^2/4}{(k_1^2+k_2^2/4)^3}.
\tag{4.6}
\]
Indeed, the common factor is
\[
\frac1{L_1L_2}(2\pi)^{-6}(2\pi)^2\cdot\frac{1}{L_i^2}
=\frac1{2\cdot(2\pi)^4}\quad\text{for }i=1,2.
\tag{4.7}
\]
Notice also the termwise identity
$A_1+A_2=\sum_{k\ne0}(k_1^2+k_2^2/4)^{-2}$, in agreement with the trace
formula (0.5) on a flat torus; see Remark 3.1.

### 4.3 Rigorous bounds for $A_1$ and $A_2$

We prove (0.9).

**Tail estimate.** Consider the lattice
$\Lambda=\{(m,n/2):(m,n)\in\mathbb Z^2\}=
\mathbb Z\times\frac12\mathbb Z$ in the $(x,y)$-plane and put
$r(x,y)=(x^2+y^2)^{1/2}$. For $j\ge1$, let
\[
N_j:=\#\{(m,n)\in\mathbb Z^2: j\le (m^2+n^2/4)^{1/2}<j+1\}.
\tag{4.8}
\]
Associate to each lattice point $(m,n/2)$ the closed rectangle
$[m-\frac12,m+\frac12]\times[\frac n2-\frac14,\frac n2+\frac14]$ of area
$\frac12$. Every such rectangle lies within Euclidean distance
\[
c:=\left(\frac14+\frac1{16}\right)^{1/2}=\frac{\sqrt5}{4}<\frac35
\tag{4.9}
\]
of its center. Hence the rectangles belonging to the shell (4.8) are
contained in the annulus $j-c<r<j+1+c$, whose area is
$\pi[(j+1+c)^2-(j-c)^2]=\pi(1+2c)(2j+1)$. Therefore
\[
\frac12 N_j\le \pi(1+2c)(2j+1)
\quad\Longrightarrow\quad
N_j\le 2\pi(1+2c)(2j+1)<\frac{484}{35}(2j+1),
\tag{4.10}
\]
using $c<3/5$ and $\pi<22/7$.

For both sums in (4.6), every summand at a point with
$j\le r<j+1$ is bounded by $1/j^4$ because its numerator is at most $r^2$
and its denominator is $r^6$. Consequently, with $M\ge2$,
\[
\sum_{r>M}\left(\text{either summand in (4.6)}\right)
\le\sum_{j=M}^\infty N_j\,j^{-4}
<\frac{484}{35}\sum_{j=M}^\infty\frac{2j+1}{j^4}
\le\frac{1452}{35}\sum_{j=M}^\infty\frac1{j^3}
\le\frac{726}{35(M-1)^2}.
\tag{4.11}
\]
At $M=20$ this gives the rational tail bound
\[
T:=\frac{726}{35\cdot19^2}=\frac{726}{12635}\approx0.05746.
\tag{4.12}
\]

Let $S_1,S_2$ be the finite parts of $A_1,A_2$ summed over
$m^2+n^2/4\le400$ (equivalently $4m^2+n^2\le1600$). Exact rational
arithmetic gives
\[
S_1=5.658849263300525\ldots,\qquad
S_2=36.51309939276462\ldots
\tag{4.13}
\]
and the exact inequalities (all verified with Python `fractions.Fraction` in
`verify.py`)
\[
S_1+T<6,\qquad S_2-T>36,\qquad S_1>5,\qquad S_2+T<37.
\tag{4.14}
\]
By (4.11), (4.14) implies (0.9). (The exact rational values of $S_1,S_2$ are
not reproduced here; `verify.py` checks the inequalities with exact integer
arithmetic.)

From (4.5) and (0.9),
\[
Q_3(e_1,e_1)<\frac{6}{32\pi^4}=\frac{3}{16\pi^4},
\qquad
Q_3(e_2,e_2)>\frac{36}{32\pi^4}=\frac{9}{8\pi^4},
\tag{4.15}
\]
More directly,
$Q_3(e_2,e_2)>36/(32\pi^4)$ while $Q_3(e_1,e_1)<6/(32\pi^4)$, hence
$Q_3(e_2,e_2)>6Q_3(e_1,e_1)$. Therefore the traceless part
$Q_3^0=Q_3-\frac12(\operatorname{tr}Q_3)g$ has eigenvalues
$\pm\frac12(Q_3(e_2,e_2)-Q_3(e_1,e_1))\ne0$:
\[
Q_3(e_2,e_2)-Q_3(e_1,e_1)>\frac{30}{32\pi^4}=\frac{15}{16\pi^4}>0.
\tag{4.16}
\]

### 4.4 Consequence: no metric-plus-Ricci (or local curvature) decomposition

The flat metric on $\mathbb T^2_{1,2}$ satisfies $\operatorname{Ric}\equiv0$
identically and has no nonzero curvature tensor. If an identity
$Q_s=\alpha\,g+\beta\,\operatorname{Ric}$ held at $s=3$ on all closed
surfaces with smooth scalar functions $\alpha,\beta$, then on
$\mathbb T^2_{1,2}$ it would force
$Q_3=\alpha\,g$, i.e. $Q_3(e_1,e_1)=Q_3(e_2,e_2)=\alpha(x)$ at every point,
contradicting (4.15). Likewise any pointwise tensor polynomial in $g$ and
curvature tensors reduces on a flat manifold to a scalar multiple of $g$,
contradicting (0.8). Thus the traceless part of $Q_s$ is not proportional to
the traceless Ricci tensor on a general closed manifold; the exact trace
formula (0.5) gives a universal metric-component identity, while the
remaining traceless tensor $Q_s^0$ is genuinely nonlocal.

This answers the question in Part VII, Open point 2, in the negative for
general metrics.

---

## 5. Scope, limitations, and what is not claimed

* We do not claim that (0.5) determines $Q_s$ itself; it determines only its
  trace.
* We do not classify the traceless tensor $Q_s^0$ on general manifolds; the
  flat-torus computation proves it is not a local curvature tensor and is not
  proportional to $\operatorname{Ric}^0$.
* The small-time expansion (2.6) is the first two terms only; higher heat
  coefficients are not computed here.
* Formula (0.7) extends the accepted $S^2$ result to all round spheres $S^n$;
  it is included as a corollary of the trace identity and is not claimed as
  literature priority.
* The torus bounds prove nonvanishing of $Q_3^0$ at $s=3$; we do not prove an
  all-$s>2$ sign theorem for the anisotropic torus.

---

## 6. Deterministic verification

`verify.py` performs the following checks with SymPy and exact Python
rational arithmetic:

1. **Heat-kernel coefficients.** Using the radial Laplacian
   $\Delta f=f''+(n-1)\cot r\,f'$ on the constant-curvature model, it solves
   the two leading coefficients of the local heat equation for
   $p_t=(4\pi t)^{-n/2}e^{-r^2/4t}(1+c r^2+d t+\cdots)$ and verifies
   $c=(n-1)/12$ and $d=n(n-1)/6$, matching
   $\frac1{12}\operatorname{Ric}_{ab}z^az^b$ and $R/6$ in (2.2)–(2.3).
2. **Trace coefficient consistency.** It checks symbolically that the trace of
   (2.6), $n/(2t)+(n-2)R/12$, agrees with the scalar identity
   $-\partial_tD_t+\frac12\Delta_gD_t$ derived from (2.4).
3. **Trace identity algebra.** It verifies the pointwise algebra
   $\Delta(\varphi^2)=2\varphi\Delta\varphi+2|\nabla\varphi|^2$ that yields
   (3.5)–(3.6), and termwise equality of the flat-torus diagonal sums in
   (4.6) with $\sum\lambda_k^{-(s-1)}/V$ (the flat-torus case of (0.5)).
4. **Exact lattice bounds.** It computes $S_1,S_2$ of (4.13) as exact
   `Fraction` objects and verifies the rational inequalities (4.14) with the
   explicit tail $T=726/12635$, hence (0.9). It also checks the numerical
   values of the truncated lattice sums and the resulting inequalities
   (4.15)–(4.16).
5. **Round-sphere consistency.** It checks numerically that the spectral
   series $A_{s-1}(2)$ in (0.7) recovers the $S^2$ values used in
   `swarm_smy52qsdd_m5` at $s=3$ and $s=4$.

All output is deterministic and ends with `ALL CHECKS PASSED`.
