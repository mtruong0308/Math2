# Higher-dimensional Bessel-tempered heat kernels at $s=\frac12$: exact Bessel form, monotone likelihood ratio and unique crossing; and the general-order first diffusive correction

**Member:** `m4`, swarm `smy52eqrp`, direction `d6` (target P3, follow-up of Part III `m3`).
**Status.** Complete proofs of Theorems 1–3 below. All inputs are explicitly listed in §1 and separated into archived facts and classical facts in `sources.md`. The archived statements are **not** re-proved as new results; for $d=1$ our formulas reduce to the archived ones, as they must. `verify.py` is deterministic and reproduces `verify_output.txt`, which ends in `ALL CHECKS PASSED`. No claim of literature priority is made.

---

## 0. Setting and summary of new results

### 0.1 The operator and its kernel

Let $d\ge 1$. With the Fourier convention
$$
\hat f(\xi)=\int_{\mathbb R^d}e^{-ix\cdot \xi}f(x)\,dx,\qquad
f(x)=\frac1{(2\pi)^d}\int_{\mathbb R^d}e^{ix\cdot \xi}\hat f(\xi)\,d\xi,
$$
we have $-\Delta\leftrightarrow |\xi|^2$. For $\lambda\ge0$ and $0<s<1$ let
$$
L_{\lambda,s}:=(\lambda^2-\Delta)^s-\lambda^{2s},
\qquad
\widehat{L_{\lambda,s}u}(\xi)=\psi_{\lambda,s}(\xi)\hat u(\xi),
\qquad
\psi_{\lambda,s}(\xi):=(\lambda^2+|\xi|^2)^s-\lambda^{2s}.
$$
Let $p_{\lambda,s,t}$ denote the fundamental solution (heat kernel), characterized by
$$
\widehat{p_{\lambda,s,t}}(\xi)=e^{-t\psi_{\lambda,s}(\xi)},\qquad
p_{\lambda,s,t}\in L^1(\mathbb R^d),\qquad \int_{\mathbb R^d}p_{\lambda,s,t}=1.
$$
The existence, positivity, smoothness of $p_{\lambda,s,t}$ and the normalization are archived facts [ARCHIVE-A] (Theorem 2.3 of `smy3j7b6h/m2`). We also write
$$
p_{\lambda,t}^{(d)}:=p_{\lambda,1/2,t},\qquad p_{0,t}^{(d)}:=p_{0,1/2,t},
\qquad
\nu:=\frac{d+1}{2},\qquad r:=\sqrt{t^2+|x|^2}.
$$
Here $K_\nu$ is the modified Bessel function of the second kind.

### 0.2 New results

**Theorem 1 (exact kernel in every dimension at $s=\frac12$, and exact $L^2$ norm).**
For every $d\ge1$, $\lambda>0$, $t>0$, $x\in\mathbb R^d$,
$$
p_{\lambda,t}^{(d)}(x)
=
e^{\lambda t}\,
\frac{t}{\sqrt{\pi}\,(4\pi)^{d/2}}
\left(\frac{2\lambda}{r}\right)^{(d+1)/2}
K_{(d+1)/2}(\lambda r),
\qquad r=\sqrt{t^2+|x|^2}.
\tag{1.1}
$$
For $\lambda=0$,
$$
p_{0,t}^{(d)}(x)
=
\frac{\Gamma\!\left(\frac{d+1}{2}\right)}{\pi^{(d+1)/2}}\,
\frac{t}{(t^2+|x|^2)^{(d+1)/2}} .
\tag{1.2}
$$
Moreover, with $\nu=(d+1)/2$,
$$
\left\|p_{\lambda,t}^{(d)}\right\|_{L^2(\mathbb R^d)}^2
=
2^{1-d}\pi^{-\nu}\lambda^{\nu}t^{1-\nu}e^{2\lambda t}
K_\nu(2\lambda t).
\tag{1.3}
$$
For $d=1$ formulas (1.1) and (1.3) coincide with archived Theorem 6.1 and Theorem 5 of Part III; the new content is the uniform $d\ge2$ statement and the companion formula (1.2).

**Theorem 2 (monotone likelihood ratio and unique crossing in every dimension $d\ge1$).**
Let $d\ge1$, $\lambda>0$, $t>0$, and define the ratio
$$
\rho_{\lambda,t}^{(d)}(x):=\frac{p_{\lambda,t}^{(d)}(x)}{p_{0,t}^{(d)}(x)}.
$$
Then
$$
\rho_{\lambda,t}^{(d)}(x)
=
e^{\lambda t}\,c_d\,z^\nu K_\nu(z),
\qquad
z:=\lambda\sqrt{t^2+|x|^2},
\qquad
c_d:= \frac{2^{(1-d)/2}}{\Gamma(\nu)} ,
\quad \nu=\frac{d+1}{2}.
\tag{2.1}
$$
For every $d\ge1$ the function $|x|\mapsto \rho_{\lambda,t}^{(d)}(x)$ is strictly decreasing on $[0,\infty)$,
$$
\rho_{\lambda,t}^{(d)}(0)=A_d(\lambda t)>1,
\qquad
A_d(\tau):=e^\tau c_d \tau^\nu K_\nu(\tau),
\qquad
\lim_{|x|\to\infty}\rho_{\lambda,t}^{(d)}(x)=0,
\tag{2.2}
$$
and $A_d$ is strictly increasing on $(0,\infty)$ with $A_d(0^+)=1$.
Consequently there is a unique radius $x_*=x_*(\lambda,t)>0$ such that
$$
p_{\lambda,t}^{(d)}(x)>p_{0,t}^{(d)}(x)\quad (|x|<x_*),
\qquad
p_{\lambda,t}^{(d)}(x)<p_{0,t}^{(d)}(x)\quad (|x|>x_*),
\qquad
p_{\lambda,t}^{(d)}=p_{0,t}^{(d)}\ \text{on } |x|=x_* .
\tag{2.3}
$$
Equivalently, $x_*^2=(z_*^2-\lambda^2t^2)/\lambda^2$, where $z_*>\lambda t$ is the unique solution of
$$
c_d\,z_*^\nu K_\nu(z_*)=e^{-\lambda t}.
\tag{2.4}
$$
For $d=1$ this is exactly Theorem 1(a)–(c) of Part III.

**Theorem 3 (first diffusive correction at arbitrary order $s\in(0,1)$ and in every dimension).**
Let $d\ge1$, $0<s<1$, $t>0$. Set
$$
a_\lambda:=\frac{\lambda^{1-s}}{\sqrt{2s}},
\qquad
P_\lambda^{(s)}(y):=a_\lambda^{-d}\,p_{\lambda,s,t}\!\left(\frac{y}{a_\lambda}\right),
\qquad
\phi_t(y):=(2\pi t)^{-d/2}e^{-|y|^2/(2t)} .
$$
Then $P_\lambda^{(s)}$ is the density of $Y_\lambda=a_\lambda X_\lambda$ if $X_\lambda$ has density $p_{\lambda,s,t}$, and
$$
\widehat{P_\lambda^{(s)}}(\eta)
=
\exp\!\left\{-t\left[\left(\lambda^2+a_\lambda^2|\eta|^2\right)^s-\lambda^{2s}\right]\right\}.
\tag{3.1}
$$
There exist constants $\Lambda(d,s,t)\ge1$ and $C(d,s,t)<\infty$ (specified by the explicit sufficient conditions and bounds in the proof, §3) such that for all $\lambda\ge\Lambda(d,s,t)$,
$$
\sup_{y\in\mathbb R^d}\left|
P_\lambda^{(s)}(y)
-\phi_t(y)
-\frac{t(1-s)}{8s}\,\lambda^{-2s}\,\Delta^2\phi_t(y)
\right|
\le C(d,s,t)\,\lambda^{-4s}.
\tag{3.2}
$$
Here
$$
\Delta^2\phi_t(y)
=
\left(
\frac{|y|^4}{t^4}
-\frac{2(d+2)|y|^2}{t^3}
+\frac{d(d+2)}{t^2}
\right)\phi_t(y).
\tag{3.3}
$$
At $d=1$, $s=\frac12$ the coefficient is $\frac{t(1-s)}{8s}\lambda^{-2s}=\frac{t}{8\lambda}$ and (3.2) reduces to the sharp result of archived Theorem 3.1 (with the same order $O(\lambda^{-2})=\lambda^{-4s}$). For $s=1$ the statement is exact with zero correction: $a_\lambda=2^{-1/2}$ and $P_\lambda^{(1)}=\phi_t$ for every $\lambda>0$.

---

## 1. Inputs

### 1.1 Archived inputs (not re-proved)

* **[ARCHIVE-A]** (`smy3j7b6h/m2`, Theorem 2.3; also Theorem 6.1 and Corollary 6.2): For all $d\ge1$, $0<s<1$, $\lambda\ge0$, $t>0$, the function $p_{\lambda,s,t}$ with Fourier transform $e^{-t\psi_{\lambda,s}}$ is a smooth, strictly positive probability density, and as $\lambda\downarrow0$, $p_{\lambda,s,t}(x)\to p_{0,s,t}(x)$ for every $x\in\mathbb R^d$. In $d=1$, $s=\frac12$,
  $$
  p_{\lambda,t}^{(1)}(x)=\frac{e^{\lambda t}\lambda t}{\pi\sqrt{x^2+t^2}}K_1\big(\lambda\sqrt{x^2+t^2}\big),
  \qquad
  p_{0,t}^{(1)}(x)=\frac{t}{\pi(x^2+t^2)} .
  $$
* **[ARCHIVE-B]** (`smy4zvbn2/m3`, Part III, Theorems 1, 3.1, 5, and §9): the $d=1$, $s=\frac12$ comparison, unique crossing, two-sided bounds, $L^2$ norm $\|p_{\lambda,t}^{(1)}\|_2^2=\lambda e^{2\lambda t}\pi^{-1}K_1(2\lambda t)$, and the diffusive first correction with coefficient $t/(8\lambda)$ and $O(\lambda^{-2})$ error.
* **[ARCHIVE-C]** (`smy3j7b6h/m2`, Theorem 5.1): exact moments of $p_{\lambda,s,t}$ for $\lambda>0$ are derivatives of the characteristic function at $0$; in particular the covariance is $2ts\lambda^{2s-2}I_d$ (used only as a consistency remark, not in the proofs).

### 1.2 Classical facts imported

* **(C1) Gaussian Fourier transform.** For $u>0$ and
  $$
  g_u(x):=(4\pi u)^{-d/2}\exp\!\left(-\frac{|x|^2}{4u}\right),
  \qquad \hat g_u(\xi)=e^{-u|\xi|^2}.
  $$
* **(C2) Laplace identity.** For $a>0$ and $A\ge0$,
  $$
  e^{-a\sqrt{A}}
  =
  \frac{a}{2\sqrt{\pi}}\int_0^\infty u^{-3/2}
  e^{-a^2/(4u)}\,e^{-Au}\,du .
  $$
  (This follows by the substitution $s=a^2/(4u)$ and the definition of $\Gamma(\frac12)=\sqrt\pi$; it is the $1/2$-stable subordination formula.)
* **(C3) Bessel integral representation.** (DLMF 10.32.10) For $\nu\in\mathbb R$ and $z>0$,
  $$
  K_\nu(z)=\frac12\left(\frac z2\right)^\nu
  \int_0^\infty s^{-\nu-1}\exp\!\left(-s-\frac{z^2}{4s}\right)ds .
  $$
  In particular $K_\nu(z)>0$.
* **(C4) Bessel properties.** (DLMF 10.32.9, 10.29, 10.30) For $z>0$,
  $$
  K_\nu(z)=\int_0^\infty e^{-z\cosh w}\cosh(\nu w)\,dw ,
  $$
  hence $K_\nu(z)$ is strictly increasing in $\nu\ge0$ for fixed $z>0$. Moreover
  $$
  \frac{d}{dz}\big(z^\nu K_\nu(z)\big)=-z^\nu K_{\nu-1}(z)
  \qquad (\nu\in\mathbb R),
  $$
  and for $\nu>0$, as $z\downarrow0$,
  $$
  K_\nu(z)\sim \frac12\Gamma(\nu)\left(\frac z2\right)^{-\nu}.
  $$
  We also use $K_\nu(z)\to0$ exponentially as $z\to\infty$.
* **(C5) Fourier inversion and uniqueness.** If $F\in L^1(\mathbb R^d)$ and $\hat F\in L^1(\mathbb R^d)$, then $F(x)=(2\pi)^{-d}\int e^{ix\cdot\xi}\hat F(\xi)d\xi$ a.e. (and at every continuity point). A function in $L^1$ is determined by its Fourier transform.
* **(C6) Standard analysis.** Fubini's theorem for nonnegative integrands; dominated convergence; the gamma integral $\int_0^\infty r^{m+d-1}e^{-r^2/2}dr$; Plancherel's theorem; the elementary Taylor estimate with Lagrange remainder
  $$
  (1+u)^s=1+su+\frac{s(s-1)}2u^2+\rho_3(u),
  \qquad |\rho_3(u)|\le\frac{s(1-s)(2-s)}6u^3
  \quad (u\ge0,\ 0<s<1),
  $$
  and the elementary inequalities
  $$
  (1+u)^s-1\ge \frac{s}{3}u^s \quad (u\ge\tfrac12,\ 0<s<1),
  \qquad
  |e^B-1-B|\le \frac{B^2}{2}e^{|B|}\quad(B\in\mathbb R).
  $$

The inequality $(1+u)^s-1\ge\frac{s}{3}u^s$ for $u\ge\frac12$ follows from concavity of $h(u)=(1+u)^s$: $h(u)-h(0)\ge u h'(u)=su(1+u)^{s-1}=su^s\big(\frac{u}{1+u}\big)^{1-s}\ge su^s3^{-(1-s)}\ge \frac{s}{3}u^s$.

---

## 2. Proof of Theorems 1 and 2

### 2.1 An auxiliary kernel identity

Fix $d\ge1$, $\lambda>0$ and a time parameter $a>0$. Define
$$
F_{\lambda,a}^{(d)}(x)
:=
\frac{a}{\sqrt\pi\,(4\pi)^{d/2}}
\left(\frac{2\lambda}{\sqrt{a^2+|x|^2}}\right)^\nu
K_\nu\!\big(\lambda\sqrt{a^2+|x|^2}\big),
\qquad \nu=\frac{d+1}{2}.
\tag{2.5}
$$
We claim that
$$
\widehat{F_{\lambda,a}^{(d)}}(\xi)
=
e^{-a\sqrt{\lambda^2+|\xi|^2}},
\qquad \xi\in\mathbb R^d.
\tag{2.6}
$$

*Proof of (2.6).* Set
$$
w_a(u):=\frac{a}{2\sqrt\pi}u^{-3/2}e^{-a^2/(4u)}e^{-\lambda^2u},\qquad u>0.
$$
By (C2) with $A=\lambda^2+|\xi|^2$,
$$
\int_0^\infty w_a(u)e^{-u|\xi|^2}\,du
=e^{-a\sqrt{\lambda^2+|\xi|^2}},
\qquad
\int_0^\infty w_a(u)\,du=e^{-a\lambda}<\infty .
\tag{2.7}
$$
Define $F(x):=\int_0^\infty w_a(u)g_u(x)\,du$. Since $w_a\ge0$ and $\int g_u=1$, we have $\int F=\int w_a=e^{-a\lambda}<\infty$, so $F\in L^1$; by Fubini and (C1),
$\hat F(\xi)=\int w_a(u)e^{-u|\xi|^2}du=e^{-a\sqrt{\lambda^2+|\xi|^2}}$.
It remains to evaluate $F(x)$. Using $g_u(x)=(4\pi u)^{-d/2}e^{-|x|^2/(4u)}$ and putting $r_a^2:=a^2+|x|^2$,
$$
F(x)
=
\frac{a}{2\sqrt\pi\,(4\pi)^{d/2}}
\int_0^\infty u^{-(d+3)/2}
\exp\!\left(-\frac{r_a^2}{4u}-\lambda^2u\right)du .
$$
The substitution $u=s/\lambda^2$ gives
$$
F(x)
=
\frac{a\,\lambda^{d+1}}{2\sqrt\pi\,(4\pi)^{d/2}}
\int_0^\infty s^{-(d+3)/2}
\exp\!\left(-s-\frac{(\lambda r_a)^2}{4s}\right)ds .
$$
By (C3) with $\nu=(d+1)/2$ (so $\nu+1=(d+3)/2$ and $z=\lambda r_a$),
$$
\int_0^\infty s^{-\nu-1}e^{-s-z^2/(4s)}\,ds
=2\left(\frac{2}{z}\right)^\nu K_\nu(z).
$$
Hence
$$
F(x)
=
\frac{a\,\lambda^{d+1}}{\sqrt\pi\,(4\pi)^{d/2}}
\left(\frac{2}{\lambda r_a}\right)^\nu K_\nu(\lambda r_a)
=
\frac{a}{\sqrt\pi\,(4\pi)^{d/2}}
\left(\frac{2\lambda}{r_a}\right)^\nu K_\nu(\lambda r_a),
$$
because $d+1-\nu=\nu$. This is (2.5), and (2.6) is proved. $\square$

### 2.2 Proof of Theorem 1

Since $\widehat{p_{\lambda,t}^{(d)}}(\xi)=e^{-t(\sqrt{\lambda^2+|\xi|^2}-\lambda)}=e^{\lambda t}e^{-t\sqrt{\lambda^2+|\xi|^2}}$, formula (2.6) with $a=t$ gives
$$
p_{\lambda,t}^{(d)}(x)=e^{\lambda t}F_{\lambda,t}^{(d)}(x)
=
e^{\lambda t}\,
\frac{t}{\sqrt\pi\,(4\pi)^{d/2}}
\left(\frac{2\lambda}{\sqrt{t^2+|x|^2}}\right)^\nu
K_\nu\!\big(\lambda\sqrt{t^2+|x|^2}\big),
$$
which is (1.1).

For $\lambda=0$, by [ARCHIVE-A] we have $p_{\lambda,t}^{(d)}(x)\to p_{0,t}^{(d)}(x)$ for every fixed $x$ as $\lambda\downarrow0$. Put $z=\lambda r\to0$ in (1.1) and use (C4):
$$
K_\nu(z)\sim\frac12\Gamma(\nu)\left(\frac z2\right)^{-\nu}.
$$
Then
$$
p_{0,t}^{(d)}(x)
=
\frac{t\,\Gamma(\nu)}{2\sqrt\pi\,(4\pi)^{d/2}}
\left(\frac{2}{r}\right)^\nu
\left(\frac{2}{r}\right)^\nu
=
\frac{t\,\Gamma(\nu)}{2\sqrt\pi\,(4\pi)^{d/2}}
\frac{2^{2\nu}}{r^{2\nu}}
=
\frac{\Gamma(\nu)}{\pi^{\nu}}\frac{t}{(t^2+|x|^2)^\nu},
$$
since $2\nu=d+1$ and $\sqrt\pi\,(4\pi)^{d/2}=2^d\pi^\nu$. This is (1.2).

Finally, by the Plancherel formula and $\widehat{p_{\lambda,t}^{(d)}}=e^{-t(\sqrt{\lambda^2+|\xi|^2}-\lambda)}$,
$$
\left\|p_{\lambda,t}^{(d)}\right\|_2^2
=
\frac{e^{2\lambda t}}{(2\pi)^d}
\int_{\mathbb R^d}e^{-2t\sqrt{\lambda^2+|\xi|^2}}\,d\xi .
$$
By (2.6) with $a=2t$ and $x=0$,
$$
\frac1{(2\pi)^d}\int_{\mathbb R^d}e^{-2t\sqrt{\lambda^2+|\xi|^2}}\,d\xi
=
F_{\lambda,2t}^{(d)}(0)
=
\frac{2t}{\sqrt\pi\,(4\pi)^{d/2}}
\left(\frac{2\lambda}{2t}\right)^\nu K_\nu(2\lambda t)
=
\frac{2^{1-d}}{\pi^\nu}\lambda^\nu t^{1-\nu}K_\nu(2\lambda t).
$$
Multiplying by $e^{2\lambda t}$ gives (1.3). $\square$

### 2.3 Proof of Theorem 2

Since $p_{0,t}^{(d)}>0$ by (1.2), the ratio $\rho$ is well defined. From (1.1) and (1.2), with $z=\lambda r$ and $\nu=(d+1)/2$,
$$
\rho_{\lambda,t}^{(d)}(x)
=
e^{\lambda t}
\frac{t}{\sqrt\pi(4\pi)^{d/2}}
\left(\frac{2\lambda}{r}\right)^\nu K_\nu(z)
\cdot
\frac{\pi^\nu}{\Gamma(\nu)}\frac{r^{d+1}}{t}.
$$
Using $d+1=2\nu$ and $\sqrt\pi(4\pi)^{d/2}=2^d\pi^\nu$, the powers of $r$ give $r^{d+1-\nu}=r^\nu$, and
$$
\rho_{\lambda,t}^{(d)}(x)
=
e^{\lambda t}\frac{2^\nu\lambda^\nu r^\nu}{2^d\Gamma(\nu)}K_\nu(z)
=
e^{\lambda t}\frac{2^{(d+1)/2-d}}{\Gamma(\nu)}z^\nu K_\nu(z)
=
e^{\lambda t}c_d z^\nu K_\nu(z),
\qquad c_d=\frac{2^{(1-d)/2}}{\Gamma(\nu)} ,
$$
which is (2.1).

Set $f(z):=z^\nu K_\nu(z)$ for $z>0$. By (C4),
$$
f'(z)=-z^\nu K_{\nu-1}(z)<0,
$$
so $f$ is strictly decreasing. Also, by (C4),
$$
\lim_{z\downarrow0}f(z)=\frac12\Gamma(\nu)2^\nu=2^{\nu-1}\Gamma(\nu),
\qquad
\lim_{z\to\infty}f(z)=0
$$
(the latter exponential). Since $z=\lambda\sqrt{t^2+|x|^2}$ is strictly increasing in $|x|\ge0$, it follows that $|x|\mapsto \rho_{\lambda,t}^{(d)}(x)$ is strictly decreasing on $[0,\infty)$ and tends to $0$ at infinity.

Put $\tau:=\lambda t$ and
$$
A_d(\tau):=e^\tau c_d \tau^\nu K_\nu(\tau)
=e^\tau c_d f(\tau).
$$
Then $\rho(0)=A_d(\tau)$ and, by $c_d 2^{\nu-1}\Gamma(\nu)=2^{(1-d)/2}2^{(d+1)/2-1}\Gamma(\nu)/\Gamma(\nu)=1$, we have $A_d(0^+)=1$. Moreover,
$$
A_d'(\tau)
=
e^\tau c_d\big(f(\tau)+f'(\tau)\big)
=
e^\tau c_d\tau^\nu\big(K_\nu(\tau)-K_{\nu-1}(\tau)\big).
$$
Since $\nu=(d+1)/2\ge1$ and $\nu>\nu-1\ge0$, the integral representation in (C4) gives $K_\nu(\tau)>K_{\nu-1}(\tau)>0$ for every $\tau>0$. Hence $A_d'(\tau)>0$ on $(0,\infty)$; as $A_d(0^+)=1$, we get $A_d(\tau)>1$ for all $\tau>0$.

Therefore $\rho_{\lambda,t}^{(d)}$ is continuous and even, strictly decreasing in $|x|$, with $\rho(0)>1$ and $\lim_{|x|\to\infty}\rho=0$. By the intermediate value theorem and strict monotonicity there is exactly one $x_*>0$ with $\rho(x_*)=1$, and the sign pattern (2.3) follows. Since $\rho(x_*)=1$ reads $c_d z_*^\nu K_\nu(z_*)=e^{-\tau}$ with $z_*=\lambda\sqrt{t^2+x_*^2}$, and $z\mapsto c_d f(z)$ is strictly decreasing from $1$ to $0$, there is exactly one solution $z_*>0$. Because $c_d f(\tau)>e^{-\tau}$ (this is $\rho(0)>1$), we have $z_*>\tau$, and hence $x_*^2=(z_*^2-\tau^2)/\lambda^2>0$. This proves (2.4) and completes the proof of Theorem 2. $\square$

---

## 3. Proof of Theorem 3

Fix $d\ge1$, $0<s<1$, $t>0$, and let $\lambda>0$. Put $a_\lambda=\lambda^{1-s}/\sqrt{2s}$ and define $P_\lambda^{(s)}(y)=a_\lambda^{-d}p_{\lambda,s,t}(y/a_\lambda)$. By the Fourier scaling rule,
$$
\widehat{P_\lambda^{(s)}}(\eta)
=
\widehat{p_{\lambda,s,t}}(a_\lambda\eta)
=
\exp\!\left\{-t\left[\left(\lambda^2+a_\lambda^2|\eta|^2\right)^s-\lambda^{2s}\right]\right\}.
$$
With $u:=u_\lambda(\eta):=\lambda^{-2s}|\eta|^2/(2s)\ge0$, we have $\lambda^2+a_\lambda^2|\eta|^2=\lambda^2(1+u)$, so
$$
t\left[\left(\lambda^2+a_\lambda^2|\eta|^2\right)^s-\lambda^{2s}\right]
=
t\lambda^{2s}\big[(1+u)^s-1\big].
$$
By the Taylor estimate (C6),
$$
(1+u)^s-1
=
su+\frac{s(s-1)}2u^2+\rho_3(u),
\qquad
|\rho_3(u)|\le\frac{s(1-s)(2-s)}6u^3 .
$$
Substituting $u=\lambda^{-2s}|\eta|^2/(2s)$ gives
$$
t\lambda^{2s}\big[(1+u)^s-1\big]
=
\frac t2|\eta|^2
-
t c_s\lambda^{-2s}|\eta|^4
+R_\lambda(\eta),
\tag{3.4}
$$
where
$$
c_s:=\frac{1-s}{8s}>0,
\qquad
|R_\lambda(\eta)|\le K\lambda^{-4s}|\eta|^6,
\qquad
K:=\frac{t(1-s)(2-s)}{48s^2} .
\tag{3.5}
$$
Let
$$
A_\lambda(\eta):=t c_s\lambda^{-2s}|\eta|^4,
\qquad
B_\lambda(\eta):=A_\lambda(\eta)-R_\lambda(\eta).
$$
Then
$$
\widehat{P_\lambda^{(s)}}(\eta)=e^{-t|\eta|^2/2}e^{B_\lambda(\eta)},
\tag{3.6}
$$
and the exact algebraic identity
$$
\widehat{P_\lambda^{(s)}}(\eta)
-e^{-t|\eta|^2/2}\big(1+A_\lambda(\eta)\big)
=
e^{-t|\eta|^2/2}\Big[\big(e^{B_\lambda(\eta)}-1-B_\lambda(\eta)\big)-R_\lambda(\eta)\Big]
\tag{3.7}
$$
holds. Note also that, in the sense of Fourier transforms of Schwartz functions,
$$
\mathcal F^{-1}\!\left(e^{-t|\eta|^2/2}\right)=\phi_t,
\qquad
\mathcal F^{-1}\!\left(|\eta|^4e^{-t|\eta|^2/2}\right)=\Delta^2\phi_t .
\tag{3.8}
$$
Formula (3.3) follows by direct differentiation of the Gaussian:
$\Delta\phi_t=(|y|^2/t^2-d/t)\phi_t$, and hence
$\Delta^2\phi_t=(|y|^4/t^4-2(d+2)|y|^2/t^3+d(d+2)/t^2)\phi_t$.

We now choose $\Lambda(d,s,t)\ge1$ so large that, for every $\lambda\ge\Lambda$,
$$
\lambda^{-4s/3}\le s,
\qquad
t c_s\lambda^{-2s/3}+K\lambda^{-2s}\le1,
\qquad
\lambda^{s/3}\le \sqrt{s}\,\lambda^s,
\tag{3.9}
$$
and all exponential tail bounds used below (in (3.15), (3.17), and after (3.17)) are $\le\lambda^{-4s}$. Such a finite $\Lambda$ exists because $s>0$ and exponentials dominate powers.

### 3.1 The region $D_1=\{|\eta|\le \lambda^{s/3}\}$

On $D_1$, $\lambda^{-2s}|\eta|^2\le\lambda^{-4s/3}\le s$, so
$$
A_\lambda(\eta)=t c_s\lambda^{-2s}|\eta|^4\le t c_s\lambda^{-2s/3},
\qquad
|R_\lambda(\eta)|\le K\lambda^{-4s}|\eta|^6\le K\lambda^{-2s}.
$$
Thus $|B_\lambda(\eta)|\le|A_\lambda|+|R_\lambda|\le1$ by the second inequality in (3.9). Therefore
$$
\big|e^{B_\lambda}-1-B_\lambda\big|
\le \frac{B_\lambda^2}{2}e^{|B_\lambda|}
\le e\big(A_\lambda^2+R_\lambda^2\big),
$$
since $B_\lambda^2\le2(A_\lambda^2+R_\lambda^2)$ and $e^{|B_\lambda|}\le e$. Consequently, on $D_1$,
$$
\left|\widehat{P_\lambda^{(s)}}-e^{-t|\eta|^2/2}(1+A_\lambda)\right|
\le
e^{-t|\eta|^2/2}\Big[e\big(A_\lambda^2+R_\lambda^2\big)+|R_\lambda|\Big].
\tag{3.10}
$$
Using (3.5), the bounds on $D_1$, and $\lambda^{-8s}\le\lambda^{-4s}$ (as $\lambda\ge1$), we get
$$
\int_{D_1}\left|\widehat{P_\lambda^{(s)}}-e^{-t|\eta|^2/2}(1+A_\lambda)\right|d\eta
\le
\lambda^{-4s}C_0(t,s,d),
\tag{3.11}
$$
where, with
$$
M_k:=\int_{\mathbb R^d}|\eta|^k e^{-t|\eta|^2/2}\,d\eta
=
\frac{\pi^{d/2}}{\Gamma(d/2)}
\left(\frac2t\right)^{(d+k)/2}\Gamma\!\left(\frac{d+k}{2}\right),
\tag{3.12a}
$$
we may take
$$
C_0:=e\big(t^2c_s^2M_8+K^2M_{12}\big)+K M_6 .
\tag{3.12b}
$$

### 3.2 The region $D_2=\{|\eta|>\lambda^{s/3}\}$

We split $D_2=D_{2a}\cup D_{2b}$ with
$$
D_{2a}:=\{\lambda^{s/3}<|\eta|\le\sqrt{s}\,\lambda^s\},
\qquad
D_{2b}:=\{|\eta|>\sqrt{s}\,\lambda^s\}.
$$
On $D_{2a}$, we have $\lambda^{-2s}|\eta|^2\le s$. Hence
$$
A_\lambda(\eta)\le t c_s s|\eta|^2=\frac t8(1-s)|\eta|^2\le\frac t8|\eta|^2,
\qquad
|R_\lambda(\eta)|\le K s^2|\eta|^2=\frac{t(1-s)(2-s)}{48}|\eta|^2\le\frac t{24}|\eta|^2,
$$
and so $B_\lambda\le|A_\lambda|+|R_\lambda|\le\frac t6|\eta|^2$. Therefore, by (3.6),
$$
\left|\widehat{P_\lambda^{(s)}}(\eta)\right|
\le e^{-t|\eta|^2/2+t|\eta|^2/6}
=e^{-t|\eta|^2/3}.
\tag{3.13}
$$
Moreover,
$$
e^{-t|\eta|^2/2}\big(1+A_\lambda(\eta)\big)
\le e^{-t|\eta|^2/2}\left(1+\frac t8|\eta|^2\right)
\le e^{-t|\eta|^2/4},
\tag{3.14}
$$
because $1+\frac t8|\eta|^2\le e^{t|\eta|^2/8}$ and hence the left side is $\le e^{-3t|\eta|^2/8}\le e^{-t|\eta|^2/4}$. Thus on $D_{2a}$ the sum of the three relevant absolute values is at most $2e^{-t|\eta|^2/4}$, and the Gaussian-tail bound (obtained from $e^{-a|\eta|^2}\le e^{-aR^2/2}e^{-a|\eta|^2/2}$ for $|\eta|\ge R$, $a=t/4$) yields
$$
\int_{D_{2a}}\Big(\left|\widehat{P_\lambda^{(s)}}\right|
+e^{-t|\eta|^2/2}\big(1+|A_\lambda|\big)\Big)d\eta
\le
2e^{-t\lambda^{2s/3}/8}\left(\frac{8\pi}{t}\right)^{d/2}
\le \lambda^{-4s}
\tag{3.15}
$$
for $\lambda\ge\Lambda$ by the choice of $\Lambda$.

On $D_{2b}$, we have $u=\lambda^{-2s}|\eta|^2/(2s)>\frac12$. By the elementary inequality $(1+u)^s-1\ge\frac{s}{3}u^s$ from §1.2,
$$
t\lambda^{2s}\big[(1+u)^s-1\big]
\ge
t\lambda^{2s}\frac s3\left(\frac{\lambda^{-2s}|\eta|^2}{2s}\right)^s
=
a_0\,\lambda^{2s(1-s)}|\eta|^{2s},
\qquad
a_0:=\frac{ts}{3(2s)^s}>0 .
$$
Hence
$$
\left|\widehat{P_\lambda^{(s)}}(\eta)\right|
\le
\exp\!\left(-a_0\lambda^{2s(1-s)}|\eta|^{2s}\right).
\tag{3.16}
$$
At $|\eta|=\sqrt{s}\,\lambda^s$ the exponent equals $a_0 s^s\lambda^{2s}$. Splitting the exponent in half on $|\eta|\ge\sqrt{s}\,\lambda^s$ and changing variables in the full-space integral,
$$
\int_{D_{2b}}\left|\widehat{P_\lambda^{(s)}}(\eta)\right|d\eta
\le
e^{-a_0 s^s\lambda^{2s}/2}
\int_{\mathbb R^d}
e^{-(a_0/2)\lambda^{2s(1-s)}|\eta|^{2s}}\,d\eta
=
C_{d,s}\,\lambda^{-d(1-s)}
e^{-a_0s^s\lambda^{2s}/2},
\tag{3.17}
$$
where
$$
C_{d,s}:=
\frac{2\pi^{d/2}}{\Gamma(d/2)}
\frac{\Gamma(d/(2s))}{2s}
\left(\frac{a_0}{2}\right)^{-d/(2s)} .
$$
(The second integral was evaluated with $r=|\eta|$ and the substitution $\rho=(a_0/2)\lambda^{2s(1-s)}r^{2s}$.) By the choice of $\Lambda$, the right-hand side of (3.17) is at most $\lambda^{-4s}$.

For the remaining two terms on $D_{2b}$, simply note that, by the elementary inequality
$|\eta|^4e^{-t|\eta|^2/4}\le 64/(e^2t^2)$ (its maximum is attained at $t|\eta|^2=8$),
$$
e^{-t|\eta|^2/2}\big(1+A_\lambda(\eta)\big)
=
e^{-t|\eta|^2/2}\big(1+t c_s\lambda^{-2s}|\eta|^4\big)
\le
\left(1+\frac{64c_s}{e^2t}\right)e^{-t|\eta|^2/4}
\quad(\lambda\ge1).
$$
Integrating over $|\eta|>\sqrt{s}\,\lambda^s$ and using the same Gaussian tail bound as in (3.15) gives a bound
$C_{d,t,s}e^{-t s\lambda^{2s}/8}\le\lambda^{-4s}$ for $\lambda\ge\Lambda$.
Combining with (3.17), we obtain
$$
\int_{D_2}\Big(\left|\widehat{P_\lambda^{(s)}}\right|
+e^{-t|\eta|^2/2}\big(1+|A_\lambda|\big)\Big)d\eta
\le C_1(d,s,t)\,\lambda^{-4s}.
\tag{3.18}
$$

### 3.3 Inversion

All three functions in (3.7) belong to $L^1(\mathbb R^d)$ and their Fourier transforms are integrable (for $\widehat{P_\lambda^{(s)}}$, $\psi_{\lambda,s}(a_\lambda\eta)\sim a_\lambda^{2s}|\eta|^{2s}$ at infinity); hence $L^1$ Fourier inversion applies. By (3.7), (3.8), and Fourier inversion,
$$
P_\lambda^{(s)}(y)-\phi_t(y)-t c_s\lambda^{-2s}\Delta^2\phi_t(y)
=
\frac1{(2\pi)^d}\int_{\mathbb R^d}e^{iy\cdot\eta}
\left[\widehat{P_\lambda^{(s)}}(\eta)
-e^{-t|\eta|^2/2}\big(1+A_\lambda(\eta)\big)\right]d\eta .
$$
Taking absolute values and using (3.11) and (3.18) yields, for all $y\in\mathbb R^d$ and $\lambda\ge\Lambda(d,s,t)$,
$$
\left|P_\lambda^{(s)}(y)-\phi_t(y)-t c_s\lambda^{-2s}\Delta^2\phi_t(y)\right|
\le
\frac{C_0+C_1(d,s,t)}{(2\pi)^d}\,\lambda^{-4s}.
$$
Since $t c_s=t(1-s)/(8s)$, this is (3.2). $\square$

**Remark 3.1 (moment consistency).** Because $\Delta$ is symmetric on Schwartz functions, $\int_{\mathbb R^d}\Delta^2\phi_t=0$ and $\int_{\mathbb R^d}y_jy_k\,\Delta^2\phi_t(y)\,dy=0$ for all $j,k$ (indeed $\Delta^2(y_jy_k)=0$). Thus the correction in (3.2) preserves total mass and the covariance matrix $tI_d$, as it must: the exact characteristic function has covariance $2ts\lambda^{2s-2}I_d$ in $x$, so rescaling by $a_\lambda=\lambda^{1-s}/\sqrt{2s}$ gives covariance $tI_d$. The first correction therefore appears at fourth moments, of order $\lambda^{-2s}$. The error $O(\lambda^{-4s})$ in (3.2) is one full power of the small parameter below the displayed term.

**Remark 3.2 (the case $s=1$).** For $s=1$, $L_{\lambda,1}=-\Delta$ and $p_{\lambda,1,t}$ is the Gaussian heat kernel $(4\pi t)^{-d/2}e^{-|x|^2/(4t)}$. With $a_\lambda=\lambda^{0}/\sqrt2=2^{-1/2}$, the density of $Y_\lambda=X_\lambda/\sqrt2$ is $(2\pi t)^{-d/2}e^{-|y|^2/(2t)}=\phi_t(y)$ for every $\lambda>0$; hence (3.2) holds with coefficient $t(1-s)/(8s)=0$ and zero remainder.

---

## 4. Numerical verification

`verify.py` (Python 3, `mpmath`, deterministic grids and quadrature, no randomness) reproduces `verify_output.txt`, whose last line is `ALL CHECKS PASSED`. It checks:

1. **(1.1) against Fourier inversion** at $x=0$ for $d=1,2,3,4$: radial integral
   $(2\pi)^{-d}|S^{d-1}|e^{\lambda t}\int_0^\infty r^{d-1}e^{-t\sqrt{\lambda^2+r^2}}dr$
   against the Bessel formula, with relative error $<10^{-30}$.
2. **normalization** of (1.1) for $d=2,3,4$ against $1$, and the limit $\lambda\downarrow0$ against (1.2).
3. **ratio identity (2.1)** at several $x$ for $d=1,2,3,4$, relative error $<10^{-30}$.
4. **strict monotonicity** of $\rho_{\lambda,t}^{(d)}(|x|)$ on fixed grids for $d=1,2,3,4$ and $\rho(0)>1$.
5. **unique crossing** for $d=1,2,3,4$: bisection on $\rho-1$, residual of (2.4) below $10^{-35}$, and the sign pattern (2.3).
6. **$L^2$ identity (1.3)** against the radial Plancherel integral for $d=2,3$, relative error $<10^{-30}$.
7. **symbol expansion and Taylor bounds** used in Theorem 3: (3.4)–(3.5) on a deterministic grid, the inequality $(1+u)^s-1\ge \frac{s}{3}u^s$ on $u\in[0.5,100]$ for several $s\in(0,1)$, and the coefficient reduction at $d=1,s=\frac12$.
8. **sharp diffusive correction (3.2)** in $d=2$ at two pairs $(s,\lambda)$ (namely $s=0.3,\lambda=10,100$ and $s=0.7,\lambda=10,100$) at $y=0$ and $y=1$, computed from the radial Fourier integral; the scaled residuals $\lambda^{4s}(P_\lambda^{(s)}-\phi_t-t\frac{1-s}{8s}\lambda^{-2s}\Delta^2\phi_t)$ remain bounded (and the observed decay is consistent with $\lambda^{-4s}$).

---

## 5. Scope, limitations, and what is not claimed

* The existence/positivity of $p_{\lambda,s,t}$, the $\lambda\downarrow0$ pointwise convergence, and the $d=1$ closed form and comparison results are archived inputs, not new claims.
* New here are: the uniform all-dimensional $s=\frac12$ kernel formula (1.1), the untempered Poisson kernel (1.2), the $L^2$ identity (1.3) in all $d\ge1$, the all-dimensional monotone ratio and unique crossing (Theorem 2), and the general-$d$, general-$s\in(0,1)$ first diffusive correction with $O(\lambda^{-4s})$ proof (Theorem 3).
* No assertion is made about a unique crossing for general $s\ne\frac12$ or about $d\ge2$ tempered kernels for $s\ne\frac12$; those remain outside this report. No literature-priority claim is made.
